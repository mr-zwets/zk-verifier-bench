import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.Types
import CashVM.Opcodes
import CashVM.Eval
import CashVM.Groth16Calibration

/-!
# CashVM.WhirLayer2

Machine-checked Layer-2 symbolic bytecode certification for the WHIR-M1 CashVM verifier
kernels (`onchain/lib/kernels.mjs`, `onchain-v3/lib/kernels.mjs`, `onchain-v3/tx.mjs`,
and `D13-d7` 5-input covenant) directly over `CashVM.evalOps`, `CashVM.evalInput`,
and `CashVM.AcceptsTx` — **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.

## Certified Theorems
1. **Goldilocks Base & Cubic-Extension (`Goldilocks³`) Unpack & Arithmetic:**
   - `unp_f_iff`: `UNP_F` (`0x00 CAT BIN2NUM DUP P LESSTHAN VERIFY`) on any `ByteArray`
     accepts **iff** its unsigned LE value `< pGoldilocks` (rejecting all `≥ P`).
   - `unp_ef_iff`: Zero-altstack `UNP_EF` (`8 SPLIT 8 SPLIT ... 2DUP MAX 3 PICK MAX P LESSTHAN VERIFY`)
     on any 24-byte item accepts **iff** ALL THREE 64-bit lanes are strictly `< pGoldilocks`.
   - `goldilocks_add_correct`, `goldilocks_sub_correct`, `goldilocks_mul_correct`:
     exact base-field `ADD` / `SUB` / `MUL mod P` for all canonical `a, b ∈ [0, P)`.
   - `goldilocks_adde_correct`, `goldilocks_sube_correct`, `goldilocks_mule_correct`:
     exact cubic-extension `ADDE` / `SUBE` / Kronecker `SL=17` `MULE` (`X³ - 7`) for ALL
     canonical `a, b ∈ [0, P)³`!
   - `goldilocks_signed_shift_rot_correct` & `rot5_signed_shifts_exact`:
     certifies `2^96 ≡ -1 (mod P)` and `OP_LSHIFTNUM P OP_MOD` for every `shift ∈ [0, 191]`
     and all 16 `ROTS[5]` roots of unity.

2. **Checked Constant-Size Zero-Pad (`0 B` Malleability Proof):**
   - `checked_zero_pad_unique` & `checked_zero_pad_zero_malleability`:
     proves `0 <TARGET> 3 PICK SIZE NIP SUB NUM2BIN EQUALVERIFY` accepts `(pad, sibs)` with
     `sibs.size ≤ target` **iff** `pad.size = target - sibs.size` AND every byte `pad[i] = 0x00`,
     uniquely determining `pad` (`0 B` malleability!).

3. **Generalized `N`-Input `R` Covenant Pinning + `blob1` SHA-256 Code Authentication:**
   - `whir_N_input_covenant_pin_and_code_auth`: for ANY `N ≥ 2` and ANY adversarial `tx : Tx`,
     `AcceptsTx tx` implies `tx.inputs.size = N`, EVERY input `0..N-1` runs locking script `R`,
     AND Input 1's code blob has `Sha256.sha256 blob1 = codeHash`!
   - Instantiated explicitly for **`N = 6` (`whir-m1-v2`)** and **`N = 5` (`whir-m1-d13`)**.

4. **Merkle Path Soundness & `SQZ_F` / `SQZ_EF` Canonicality:**
   - `merkle_step_sound` & `merkle_chain_sound`: proves the CashVM Merkle parent step and
     inductive `h`-step `OP_BEGIN .. OP_UNTIL` Merkle path verifier imply a valid SHA-256
     Merkle authentication path from `leafHash` to `root`.
   - `sqz_f_step_canonical` & `sqz_ef_step_canonical`: proves `SQZ_F` and `SQZ_EF`'s
     rejection-sampling check guarantee canonical `< P` Goldilocks outputs.
-/

namespace CashVM.WhirLayer2

open CashVM
open CashVM.Groth16Calibration

/-- Goldilocks prime `P = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
def pGoldilocks : Int := 18446744069414584321

/-- `2 * P` (used in `SUBE`). -/
def p2Goldilocks : Int := 2 * pGoldilocks

theorem pGoldilocks_pos : (0 : Int) < pGoldilocks := by decide
theorem pGoldilocks_ne_zero : pGoldilocks ≠ 0 := by decide

/-- Single zero byte `[0x00]` used to force unsigned positive `OP_BIN2NUM`. -/
def zeroByte : ByteArray := ByteArray.mk #[0x00]

/-- Single `0x01` byte used as the `SQZ_F` / `SQZ_EF` domain separator tag. -/
def oneByte : ByteArray := ByteArray.mk #[0x01]

/-! ## Section 0: ByteArray, Unsigned LE, Fixed-Width Padding & Fast Symbolic Step Helpers -/

theorem ba_ext {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

theorem ba_data_append (a b : ByteArray) : (a ++ b).data = a.data ++ b.data := by
  change (b.copySlice 0 a a.size b.size false).data = a.data ++ b.data
  unfold ByteArray.copySlice ByteArray.size
  simp only [Nat.zero_add]
  have h1 : a.data.extract 0 a.data.size = a.data := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
  have h2 : b.data.extract 0 b.data.size = b.data := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
  have h3 : a.data.extract (a.data.size + min b.data.size (b.data.size - 0)) a.data.size = #[] := by
    apply Array.extract_eq_empty_iff.mpr; omega
  rw [h1, h2, h3, Array.append_empty]

theorem ba_data_extract (a : ByteArray) (b e : Nat) (hbe : b ≤ e) :
    (a.extract b e).data = a.data.extract b e := by
  change (a.copySlice b ByteArray.empty 0 (e - b) true).data = a.data.extract b e
  unfold ByteArray.copySlice ByteArray.empty ByteArray.emptyWithCapacity
  have h1 : (#[] : Array UInt8).extract 0 0 = #[] := rfl
  have h2 : (#[] : Array UInt8).extract (0 + min (e - b) (a.data.size - b)) (#[] : Array UInt8).size = #[] := by
    apply Array.extract_eq_empty_iff.mpr; simp
  have hbe' : b + (e - b) = e := by omega
  rw [h1, h2, hbe', Array.empty_append, Array.append_empty]

theorem ba_size_extract (a : ByteArray) (b e : Nat) (hbe : b ≤ e) :
    (a.extract b e).size = min e a.size - b := by
  change (a.extract b e).data.size = min e a.data.size - b
  rw [ba_data_extract a b e hbe, Array.size_extract]

theorem ba_extract_extract (bs : ByteArray) (a b c d : Nat)
    (hba : a ≤ b) (hd : c + d ≤ b - a) :
    (bs.extract a b).extract c (c + d) = bs.extract (a + c) (a + c + d) := by
  apply ba_ext
  rw [ba_data_extract _ c (c + d) (by omega), ba_data_extract bs a b hba, ba_data_extract bs (a + c) (a + c + d) (by omega)]
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract, Array.getElem_extract, Array.getElem_extract]
    congr 1; omega

theorem sha256_size (msg : ByteArray) : (Sha256.sha256 msg).size = 32 := by
  unfold Sha256.sha256 Sha256.sha256Arr ByteArray.size
  simp [List.range, List.range.loop, Sha256.uint32ToBytesBE]

theorem splitSign_append_zero (bs : List UInt8) :
    let r := splitSign (bs ++ [0x00])
    r.1 = false ∧ decodeNatLE r.2 = decodeNatLE bs := by
  induction bs with
  | nil => simp [splitSign, decodeNatLE]
  | cons b tail ih =>
    cases tail with
    | nil => simp [splitSign, decodeNatLE]
    | cons b' bs' =>
      simp only [List.cons_append, splitSign, decodeNatLE] at ih ⊢
      refine ⟨ih.1, ?_⟩
      omega

/-- Appending `0x00` to ANY `ByteArray` makes `decodeScriptNum` return its exact unsigned LE value! -/
theorem decodeScriptNum_append_zero (bs : ByteArray) :
    decodeScriptNum (bs ++ zeroByte) = Int.ofNat (decodeNatLE bs.data.toList) := by
  unfold decodeScriptNum decodeScriptNumBytes zeroByte
  rw [ba_data_append, Array.toList_append]
  have hsp := splitSign_append_zero bs.data.toList
  have h1 : (let r := splitSign (bs.data.toList ++ [0x00]);
     if r.1 then -(decodeNatLE r.2 : Int) else (decodeNatLE r.2 : Int)) =
    Int.ofNat (decodeNatLE bs.data.toList) := by
    simp only [hsp.1, hsp.2, Bool.false_eq_true, ↓reduceIte]; rfl
  exact h1

theorem decodeNum_unbounded_nonminimal (bs : ByteArray) :
    decodeNum VmConfig.unbounded bs false 0 = .ok (decodeScriptNum bs) := by
  unfold decodeNum VmConfig.unbounded
  simp

/-- Little-endian fixed-width unsigned encoding of `n` in exactly `len` bytes. -/
def encodeNatFixed : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, n => UInt8.ofNat (n % 256) :: encodeNatFixed len (n / 256)

theorem encodeNatFixed_length (len n : Nat) : (encodeNatFixed len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeNatFixed, ih]

theorem encodeNatFixed_zero (len : Nat) : encodeNatFixed len 0 = List.replicate len (0x00 : UInt8) := by
  induction len with
  | zero => rfl
  | succ k ih => simp [encodeNatFixed, List.replicate_succ, ih]

theorem splitSign_encodeNatFixed (len n : Nat) (h : n < 128 * 256 ^ len) :
    let r := splitSign (encodeNatFixed (len + 1) n)
    r.1 = false ∧ decodeNatLE r.2 = n := by
  induction len generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at h
    simp only [encodeNatFixed, splitSign, decodeNatLE, uint8_ofNat_toNat_mod]
    constructor
    · exact decide_eq_false (by omega)
    · omega
  | succ k ih =>
    have hdiv : n / 256 < 128 * 256 ^ k := by
      have hp : 128 * 256 ^ (k + 1) = 256 * (128 * 256 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, ← Nat.mul_assoc, Nat.mul_comm 128 256, Nat.mul_assoc]
      rw [hp] at h
      exact Nat.div_lt_of_lt_mul h
    have hsub := ih (n / 256) hdiv
    simp only [encodeNatFixed, splitSign, decodeNatLE, uint8_ofNat_toNat_mod] at hsub ⊢
    refine ⟨hsub.1, ?_⟩
    omega

theorem decodeScriptNumBytes_encodeNatFixed (len n : Nat) (h : n < 128 * 256 ^ len) :
    decodeScriptNumBytes (encodeNatFixed (len + 1) n) = Int.ofNat n := by
  unfold decodeScriptNumBytes
  have hsp := splitSign_encodeNatFixed len n h
  simp only [hsp.1, hsp.2, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Splitting a packed base-`256^a` number `(lo + 256^a * hi)` into `a`-byte + `b`-byte fixed-width blocks! -/
theorem encodeNatFixed_add (a b lo hi : Nat) (hlo : lo < 256 ^ a) :
    encodeNatFixed (a + b) (lo + 256 ^ a * hi) = encodeNatFixed a lo ++ encodeNatFixed b hi := by
  induction a generalizing lo with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hlo ⊢
    have h0 : lo = 0 := by omega
    subst h0
    simp [encodeNatFixed]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [encodeNatFixed, List.cons_append]
    have hp : 256 ^ (k + 1) * hi = 256 * (256 ^ k * hi) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mul_assoc]
    have hmod : (lo + 256 ^ (k + 1) * hi) % 256 = lo % 256 := by
      rw [hp, Nat.add_mul_mod_self_left]
    have hdiv : (lo + 256 ^ (k + 1) * hi) / 256 = lo / 256 + 256 ^ k * hi := by
      rw [hp, Nat.add_mul_div_left _ _ (by decide : 0 < 256)]
    have hlo' : lo / 256 < 256 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hlo
      exact Nat.div_lt_of_lt_mul hlo
    rw [hmod, hdiv, ih (lo / 256) hlo']

theorem encodeNatLE_pad_eq_encodeNatFixed (len n : Nat) (h : n < 256 ^ len) :
    (encodeNatLE n).length ≤ len ∧
    encodeNatLE n ++ List.replicate (len - (encodeNatLE n).length) (0x00 : UInt8) = encodeNatFixed len n := by
  induction len generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at h
    have h0 : n = 0 := by omega
    subst h0
    unfold encodeNatLE
    simp [encodeNatFixed]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn
      unfold encodeNatLE
      simp [encodeNatFixed_zero]
    · unfold encodeNatLE
      simp only [hn, ↓reduceDIte, List.length_cons, List.cons_append, encodeNatFixed]
      have hdiv : n / 256 < 256 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at h
        exact Nat.div_lt_of_lt_mul h
      obtain ⟨hlen, heq⟩ := ih (n / 256) hdiv
      refine ⟨Nat.succ_le_succ hlen, ?_⟩
      have hsub : k + 1 - ((encodeNatLE (n / 256)).length + 1) = k - (encodeNatLE (n / 256)).length := by omega
      rw [hsub, heq]

theorem splitSign_attachSign_false_exact (bs : List UInt8) (hne : bs ≠ []) :
    let r := splitSign (attachSign false bs)
    r.1 = false ∧ (r.2 = bs ∨ r.2 = bs ++ [0x00]) ∧ (attachSign false bs).length = r.2.length := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [attachSign]
      split
      · simp [splitSign]
      · next hlt =>
        have hlt' : b.toNat < 128 := Nat.lt_of_not_le hlt
        simp only [Bool.false_eq_true, ↓reduceIte, splitSign, decide_eq_false_iff_not, hlt,
          not_false_eq_true, List.length_singleton, and_true, true_and]
        left
        have hbmod : UInt8.ofNat (b.toNat % 128) = b := by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change (b.toNat % 128) % 256 = b.toNat; omega
        simp [hbmod]
    | cons b' bs' =>
      have hsub := ih (List.cons_ne_nil b' bs')
      have hneA : attachSign false (b' :: bs') ≠ [] := by
        cases bs' with
        | nil => simp only [attachSign]; split <;> simp
        | cons _ _ => simp [attachSign]
      cases heq : attachSign false (b' :: bs') with
      | nil => exact absurd heq hneA
      | cons c cs =>
        rw [heq] at hsub
        simp only [attachSign, heq, splitSign, List.length_cons] at hsub ⊢
        refine ⟨hsub.1, ?_, by omega⟩
        rcases hsub.2.1 with h1 | h2
        · left; simp [h1]
        · right; simp [h2]

theorem padScriptNumBytes_ofNat_lt (len n : Nat) (h : n < 128 * 256 ^ len) :
    padScriptNumBytes (encodeScriptNumBytes (Int.ofNat n)) (len + 1) = some (encodeNatFixed (len + 1) n) := by
  cases n with
  | zero =>
    unfold encodeScriptNumBytes padScriptNumBytes
    simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.zero_ne_add_one, beq_iff_eq,
      splitSign, Bool.false_eq_true, Nat.sub_zero, Nat.add_sub_cancel, List.nil_append]
    rw [encodeNatFixed_zero (len + 1)]
    congr 1
    clear h
    induction len with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.cons_append, ih, ← List.replicate_succ]
  | succ k =>
    have hlt256 : k + 1 < 256 ^ (len + 1) := by
      have hp : 256 ^ (len + 1) = 2 * (128 * 256 ^ len) := by
        rw [Nat.pow_succ]; omega
      omega
    obtain ⟨hlenLE, hpadLE⟩ := encodeNatLE_pad_eq_encodeNatFixed (len + 1) (k + 1) hlt256
    have hne : encodeNatLE (k + 1) ≠ [] := encodeNatLE_ne_nil (Nat.succ_ne_zero k)
    have hsp := splitSign_attachSign_false_exact (encodeNatLE (k + 1)) hne
    have hlenAttach : (attachSign false (encodeNatLE (k + 1))).length ≤ len + 1 := by
      rcases hsp.2.1 with h1 | h2
      · rw [hsp.2.2, h1]; exact hlenLE
      · have hstrict : (encodeNatLE (k + 1)).length < len + 1 := by
          by_cases hge : (encodeNatLE (k + 1)).length ≥ len + 1
          · exfalso
            have heqLen : (encodeNatLE (k + 1)).length = len + 1 := by omega
            have heqFix : encodeNatLE (k + 1) = encodeNatFixed (len + 1) (k + 1) := by
              rw [heqLen, Nat.sub_self, List.replicate_zero, List.append_nil] at hpadLE
              exact hpadLE
            have hspF := splitSign_encodeNatFixed len (k + 1) h
            have hlastGe : ∀ bs : List UInt8, bs ≠ [] →
                (splitSign (attachSign false bs)).2 = bs ++ [0x00] → (splitSign bs).1 = true := by
              intro bs
              induction bs with
              | nil => intro h0; exact absurd rfl h0
              | cons b t iht =>
                intro _ h2'
                cases t with
                | nil =>
                  simp only [attachSign] at h2'
                  split at h2'
                  · next hge128 => simp [splitSign, hge128]
                  · simp only [Bool.false_eq_true, ↓reduceIte, splitSign] at h2'
                    have hlen1 := congrArg List.length h2'; simp at hlen1
                | cons b' t' =>
                  have hneT : attachSign false (b' :: t') ≠ [] := by
                    cases t' with
                    | nil => simp only [attachSign]; split <;> simp
                    | cons _ _ => simp [attachSign]
                  cases hA : attachSign false (b' :: t') with
                  | nil => exact absurd hA hneT
                  | cons c cs =>
                    simp only [attachSign, hA, splitSign] at h2'
                    have h2'' : (splitSign (attachSign false (b' :: t'))).2 = (b' :: t') ++ [0x00] := by
                      rw [hA]; exact (List.cons.inj h2').2
                    simp only [splitSign]
                    exact iht (List.cons_ne_nil b' t') h2''
            have htrue := hlastGe (encodeNatLE (k + 1)) hne h2
            rw [heqFix] at htrue
            rw [hspF.1] at htrue
            cases htrue
          · omega
        rw [hsp.2.2, h2, List.length_append, List.length_singleton]
        omega
    unfold encodeScriptNumBytes padScriptNumBytes
    have hnotgt : ¬ ((attachSign false (encodeNatLE (k + 1))).length > len + 1) := Nat.not_lt.mpr hlenAttach
    simp only [hnotgt, ↓reduceIte]
    by_cases heqL : (attachSign false (encodeNatLE (k + 1))).length = len + 1
    · simp only [heqL, beq_self_eq_true, ↓reduceIte]
      congr 1
      rcases hsp.2.1 with h1 | h2
      · have hAttEq : ∀ bs : List UInt8, bs ≠ [] → (splitSign (attachSign false bs)).2 = bs → attachSign false bs = bs := by
          intro bs
          induction bs with
          | nil => intro h0; exact absurd rfl h0
          | cons b t iht =>
            intro _ h1'
            cases t with
            | nil =>
              simp only [attachSign] at h1' ⊢
              split at h1'
              · simp only [splitSign] at h1'
                have hlen1 := congrArg List.length h1'; simp at hlen1
              · next hlt128 => simp [hlt128]
            | cons b' t' =>
              have hneT : attachSign false (b' :: t') ≠ [] := by
                cases t' with
                | nil => simp only [attachSign]; split <;> simp
                | cons _ _ => simp [attachSign]
              cases hA : attachSign false (b' :: t') with
              | nil => exact absurd hA hneT
              | cons c cs =>
                simp only [attachSign, hA, splitSign] at h1'
                have h1'' : (splitSign (attachSign false (b' :: t'))).2 = b' :: t' := by
                  rw [hA]; exact (List.cons.inj h1').2
                simp only [attachSign]
                rw [iht (List.cons_ne_nil b' t') h1'']
        have heqA := hAttEq (encodeNatLE (k + 1)) hne h1
        rw [heqA] at heqL ⊢
        rw [heqL, Nat.sub_self, List.replicate_zero, List.append_nil] at hpadLE
        exact hpadLE
      · have hAttEq : ∀ bs : List UInt8, bs ≠ [] → (splitSign (attachSign false bs)).2 = bs ++ [0x00] → attachSign false bs = bs ++ [0x00] := by
          intro bs
          induction bs with
          | nil => intro h0; exact absurd rfl h0
          | cons b t iht =>
            intro _ h2'
            cases t with
            | nil =>
              simp only [attachSign] at h2' ⊢
              split at h2'
              · next hge128 => simp [hge128]
              · simp only [Bool.false_eq_true, ↓reduceIte, splitSign] at h2'
                have hlen1 := congrArg List.length h2'; simp at hlen1
            | cons b' t' =>
              have hneT : attachSign false (b' :: t') ≠ [] := by
                cases t' with
                | nil => simp only [attachSign]; split <;> simp
                | cons _ _ => simp [attachSign]
              cases hA : attachSign false (b' :: t') with
              | nil => exact absurd hA hneT
              | cons c cs =>
                simp only [attachSign, hA, splitSign] at h2'
                have h2'' : (splitSign (attachSign false (b' :: t'))).2 = (b' :: t') ++ [0x00] := by
                  rw [hA]; exact (List.cons.inj h2').2
                simp only [attachSign]
                rw [iht (List.cons_ne_nil b' t') h2'']
                rfl
        have heqA := hAttEq (encodeNatLE (k + 1)) hne h2
        rw [heqA] at heqL ⊢
        rw [List.length_append, List.length_singleton] at heqL
        have hsub1 : len + 1 - (encodeNatLE (k + 1)).length = 1 := by omega
        rw [hsub1] at hpadLE
        simpa using hpadLE
    · have hneB : ((attachSign false (encodeNatLE (k + 1))).length == len + 1) = false := beq_false_of_ne heqL
      simp only [hneB, Bool.false_eq_true, ↓reduceIte, hsp.1]
      congr 1
      have hrepApp : ∀ m : Nat, List.replicate m (0x00 : UInt8) ++ [0x00] = List.replicate (m + 1) (0x00 : UInt8) := by
        intro m; induction m with | zero => rfl | succ j ihj => simp [List.replicate_succ, ihj]
      rcases hsp.2.1 with h1 | h2
      · rw [h1, List.append_assoc, hrepApp]
        have hlenLt : (encodeNatLE (k + 1)).length < len + 1 := by rw [← h1, ← hsp.2.2]; omega
        have hsubEq : len + 1 - (encodeNatLE (k + 1)).length - 1 + 1 = len + 1 - (encodeNatLE (k + 1)).length := by omega
        rw [hsubEq]
        exact hpadLE
      · rw [h2, List.append_assoc, List.append_assoc]
        have h0rep : [0x00] ++ (List.replicate (len + 1 - (encodeNatLE (k + 1) ++ [0x00]).length - 1) (0x00 : UInt8) ++ [0x00]) =
            List.replicate (len + 1 - (encodeNatLE (k + 1)).length) (0x00 : UInt8) := by
          rw [hrepApp]
          have hlenLt : (encodeNatLE (k + 1)).length + 1 < len + 1 := by
            have := hsp.2.2; rw [h2, List.length_append, List.length_singleton] at this; omega
          have hsubEq : len + 1 - (encodeNatLE (k + 1) ++ [0x00]).length - 1 + 1 + 1 = len + 1 - (encodeNatLE (k + 1)).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hsubEq]
          rfl
        rw [h0rep]
        exact hpadLE

theorem padScriptNum_zero (len : Nat) :
    padScriptNum (encodeScriptNum 0) len = some (ByteArray.mk (List.replicate len (0x00 : UInt8)).toArray) := by
  unfold padScriptNum encodeScriptNum encodeScriptNumBytes padScriptNumBytes
  cases len with
  | zero => simp
  | succ m =>
    simp only [List.toList_toArray, List.length_nil, Nat.not_lt_zero, ↓reduceIte,
      Nat.zero_ne_add_one, beq_iff_eq, splitSign, Bool.false_eq_true, Nat.sub_zero,
      Nat.add_sub_cancel, List.nil_append, Option.map_some]
    congr 3
    induction m with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, List.cons_append, ih, ← List.replicate_succ]

-- --- Fast per-opcode `stepOne` lemmas (eliminates `whnf` blowup on long straight-line kernels!) ---

private theorem step_smallInt (st : VmState) (n : Nat) (hc : executionIsActive st.controlStack = true) :
    stepOne st (.opSmallInt n) = { st with stack := encodeScriptNum (Int.ofNat n) :: st.stack, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc]

private theorem step_dup (st : VmState) (a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = a :: r) :
    stepOne st .opDup = { st with stack := a :: a :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_2dup (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .op2Dup = { st with stack := b :: a :: b :: a :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_drop (st : VmState) (a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = a :: r) :
    stepOne st .opDrop = { st with stack := r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_nip (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .opNip = { st with stack := b :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_swap (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .opSwap = { st with stack := a :: b :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_over (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .opOver = { st with stack := a :: b :: a :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_tuck (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .opTuck = { st with stack := b :: a :: b :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_rot (st : VmState) (c b a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = c :: b :: a :: r) :
    stepOne st .opRot = { st with stack := a :: c :: b :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_toAlt (st : VmState) (a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = a :: r) :
    stepOne st .opToAltStack = { st with stack := r, altStack := a :: st.altStack, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_fromAlt (st : VmState) (a : ByteArray) (ar : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (ha : st.altStack = a :: ar) :
    stepOne st .opFromAltStack = { st with stack := a :: st.stack, altStack := ar, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, ha]

private theorem step_size (st : VmState) (a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = a :: r) :
    stepOne st .opSize = { st with stack := encodeScriptNum (Int.ofNat a.size) :: a :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_sha256 (st : VmState) (a : ByteArray) (r : List ByteArray)
    (hc : executionIsActive st.controlStack = true) (hs : st.stack = a :: r) :
    stepOne st .opSha256 = { st with stack := Sha256.sha256 a :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp [hc, hs]

private theorem step_cat (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true) (hs : st.stack = b :: a :: r) :
    stepOne st .opCat = { st with stack := (a ++ b) :: r, ip := st.ip + 1 } := by
  unfold stepOne stepActive; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
  exact pushChecked_unbounded st hcfg (a ++ b) r

private theorem step_split (st : VmState) (k : Nat) (item : ByteArray) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum (Int.ofNat k) :: item :: r) (hk : k ≤ item.size) :
    stepOne st .opSplit = { st with stack := item.extract k item.size :: item.extract 0 k :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have h1 : decide (Int.ofNat k < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.ofNat_nonneg k))
  have h2 : decide (k > item.size) = false := decide_eq_false (Nat.not_lt.mpr hk)
  have hto : (Int.ofNat k).toNat = k := rfl
  simp only [h1, hto, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem step_bin2num (st : VmState) (item : ByteArray) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = item :: r) :
    stepOne st .opBin2Num = { st with stack := encodeScriptNum (decodeScriptNum item) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum, encodeNumChecked, VmConfig.unbounded]
  simp

private theorem step_pick (st : VmState) (n : Nat) (r : List ByteArray) (item : ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum (Int.ofNat n) :: r) (hget : r[n]? = some item) :
    stepOne st .opPick = { st with stack := item :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [h1, ↓reduceIte, hto, hget]

private theorem step_roll (st : VmState) (n : Nat) (r r' : List ByteArray) (item : ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum (Int.ofNat n) :: r) (hrem : removeAt n r = some (item, r')) :
    stepOne st .opRoll = { st with stack := item :: r', ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [h1, ↓reduceIte, hto, hrem]

private theorem step_add (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    stepOne st .opAdd = { st with stack := encodeScriptNum (a + b) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive binaryNumOp
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

private theorem step_sub (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    stepOne st .opSub = { st with stack := encodeScriptNum (a - b) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive binaryNumOp
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

private theorem step_mul (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    stepOne st .opMul = { st with stack := encodeScriptNum (a * b) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive binaryNumOp
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

private theorem step_mod (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) (hb : b ≠ 0) :
    stepOne st .opMod = { st with stack := encodeScriptNum (Int.tmod a b) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  have hne : (b == 0) = false := beq_false_of_ne hb
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]

private theorem step_max (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    stepOne st .opMax = { st with stack := encodeScriptNum (if a > b then a else b) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive binaryNumOp
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded]

private theorem step_lt (st : VmState) (a b : Int) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    stepOne st .opLessThan = { st with stack := encodeBool (decide (a < b)) :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive binaryCmpOp
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]

private theorem step_num2bin_ok (st : VmState) (len : Nat) (z : Int) (out : ByteArray) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum (Int.ofNat len) :: encodeScriptNum z :: r)
    (hpad : padScriptNum (encodeScriptNum z) len = some out) :
    stepOne st .opNum2Bin = { st with stack := out :: r, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hs; subst hcfg hs
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have h1 : ¬ (Int.ofNat len < 0) := Int.not_lt.mpr (Int.ofNat_nonneg len)
  have hto : (Int.ofNat len).toNat = len := rfl
  have hmax : (VmConfig.unbounded.maxStackItemLength != 0 && len > VmConfig.unbounded.maxStackItemLength) = false := rfl
  simp only [h1, ↓reduceIte, hto, hmax, Bool.false_eq_true]
  have hd : decodeNum VmConfig.unbounded (encodeScriptNum z) false VmConfig.unbounded.maxStackItemLength = .ok z := by
    unfold decodeNum VmConfig.unbounded; simp [decode_encode_id]
  rw [hd]; dsimp only; rw [hpad]

private theorem step_num2bin_zero (st : VmState) (len : Nat) (r : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hs : st.stack = encodeScriptNum (Int.ofNat len) :: ByteArray.empty :: r) :
    stepOne st .opNum2Bin =
      { st with stack := ByteArray.mk (List.replicate len (0x00 : UInt8)).toArray :: r, ip := st.ip + 1 } :=
  step_num2bin_ok st len 0 _ r hcfg hc hs (padScriptNum_zero len)

theorem stepOne_lshiftnum_unbounded (st : VmState) (x : Int) (s : Nat) (rest : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hst : st.stack = encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: rest) :
    stepOne st .opLShiftNum =
      { st with stack := encodeScriptNum (x * Int.ofNat (2 ^ s)) :: rest, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hst; subst hcfg hst
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have hs : ¬ (Int.ofNat s < 0) := Int.not_lt.mpr (Int.ofNat_nonneg s)
  have hto : (Int.ofNat s).toNat = s := rfl
  simp only [hs, ↓reduceIte, hto]
  by_cases hx : x = 0
  · subst hx
    simp only [beq_self_eq_true, ↓reduceIte, Int.zero_mul]; rfl
  · have hx' : (x == 0) = false := beq_false_of_ne hx
    simp only [hx', Bool.false_eq_true, ↓reduceIte]
    have h0 : (VmConfig.unbounded.maxStackItemLength != 0 && s > VmConfig.unbounded.maxStackItemLength * 8) = false := rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have henc : encodeNumChecked VmConfig.unbounded (x * Int.ofNat (2 ^ s)) VmConfig.unbounded.maxStackItemLength =
        .ok (encodeScriptNum (x * Int.ofNat (2 ^ s))) := encodeNumChecked_unbounded _
    rw [henc]

/-! ## Section 1: Goldilocks Base & Cubic-Extension (`Goldilocks³`) Unpack & Arithmetic -/

/-- Exact production `UNP_F` bytecode (`onchain-v3/lib/kernels.mjs` line 166):
    `0x00 OP_CAT OP_BIN2NUM OP_DUP <P> OP_LESSTHAN OP_VERIFY`. -/
def unpFOps : Array Opcode :=
  #[ pushBytesOp zeroByte, .opCat, .opBin2Num, .opDup, pushIntOp pGoldilocks, .opLessThan, .opVerify ]

/-- **Theorem 1a (`unp_f_iff`):**
    Executing `UNP_F` on ANY `ByteArray` `bs` (in particular any 8-byte little-endian item)
    terminates cleanly with `encodeScriptNum (decodeNatLE bs) :: rest` **if and only if**
    `decodeNatLE bs.data.toList < pGoldilocks.toNat` (rejecting every non-canonical `≥ P`!). -/
theorem unp_f_iff (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (fuel : Nat) (hfuel : fuel ≥ 7) :
    let st := evalOps unpFOps (bs :: rest) tx idx VmConfig.unbounded fuel
    let v := decodeNatLE bs.data.toList
    (st.error = none ∧ st.stack = encodeScriptNum (Int.ofNat v) :: rest) ↔ (Int.ofNat v < pGoldilocks) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 7 := ⟨fuel - 7, by omega⟩
  unfold evalOps unpFOps
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_dup _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_lt _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
  by_cases hlt : Int.ofNat (decodeNatLE bs.data.toList) < pGoldilocks
  · simp only [decide_eq_true hlt, ↓reduceIte]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    exact ⟨fun _ => hlt, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error k _ .failedVerify rfl]
    exact ⟨fun h => absurd h.1 (by simp), fun h => absurd h hlt⟩

/-- Exact zero-altstack `UNP_EF` bytecode (`onchain-v3/lib/kernels.mjs` lines 169–175):
    `8 SPLIT 8 SPLIT 0x00 CAT BIN2NUM ROT 0x00 CAT BIN2NUM ROT 0x00 CAT BIN2NUM ROT 2DUP MAX 3 PICK MAX <P> LESSTHAN VERIFY`. -/
def unpEfOps : Array Opcode :=
  #[ .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opRot,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opRot,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opRot,
     .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax,
     pushIntOp pGoldilocks, .opLessThan, .opVerify ]

/-- **Theorem 1b (`unp_ef_iff`):**
    Executing the zero-altstack `UNP_EF` kernel on ANY 24-byte item `bs` (`bs.size = 24`)
    terminates cleanly (with empty altstack and stack `[v2, v1, v0] :: rest`) **if and only if**
    ALL THREE 64-bit unsigned little-endian lanes `v0, v1, v2` are strictly `< pGoldilocks`! -/
theorem unp_ef_iff (bs : ByteArray) (hbs : bs.size = 24) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (fuel : Nat) (hfuel : fuel ≥ 24) :
    let st := evalOps unpEfOps (bs :: rest) tx idx VmConfig.unbounded fuel
    let v0 := decodeNatLE (bs.extract 0 8).data.toList
    let v1 := decodeNatLE (bs.extract 8 16).data.toList
    let v2 := decodeNatLE (bs.extract 16 24).data.toList
    (st.error = none ∧ st.altStack = [] ∧
      st.stack = encodeScriptNum (Int.ofNat v2) :: encodeScriptNum (Int.ofNat v1) :: encodeScriptNum (Int.ofNat v0) :: rest)
      ↔ (Int.ofNat v0 < pGoldilocks ∧ Int.ofNat v1 < pGoldilocks ∧ Int.ofNat v2 < pGoldilocks) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 24 := ⟨fuel - 24, by omega⟩
  have hb12sz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  have hb1eq : (bs.extract 8 24).extract 0 8 = bs.extract 8 16 := by
    simpa using ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2eq : (bs.extract 8 24).extract 8 16 = bs.extract 16 24 := by
    simpa using ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  unfold evalOps unpEfOps
  -- 0..3: 8 SPLIT 8 SPLIT
  rw [runLoop_step_empty (k + 23) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 22) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 8 bs _ rfl rfl rfl (by omega), hbs]
  rw [runLoop_step_empty (k + 21) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 20) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 8 (bs.extract 8 24) _ rfl rfl rfl (by omega), hb12sz, hb1eq, hb2eq]
  -- 4..7: 0x00 CAT BIN2NUM ROT
  rw [runLoop_step_empty (k + 19) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 18) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  -- 8..11: 0x00 CAT BIN2NUM ROT
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  -- 12..15: 0x00 CAT BIN2NUM ROT
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  -- 16..20: 2DUP MAX 3 PICK MAX
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_2dup _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_max _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_pick _ 3 _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_max _ _ _ _ rfl rfl rfl]
  -- 21..23: <P> LESSTHAN VERIFY
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_lt _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
  let v0 : Int := Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)
  let v1 : Int := Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList)
  let v2 : Int := Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)
  let m12 : Int := if v1 > v2 then v1 else v2
  let mAll : Int := if m12 > v0 then m12 else v0
  have hmaxIff : mAll < pGoldilocks ↔ (v0 < pGoldilocks ∧ v1 < pGoldilocks ∧ v2 < pGoldilocks) := by
    dsimp only [mAll, m12]
    split <;> split <;> omega
  by_cases hlt : mAll < pGoldilocks
  · have hbt : decide ((if (if Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)
        then Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)) >
        Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)
      then (if Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)
        then Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList))
      else Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)) < pGoldilocks) = true := decide_eq_true hlt
    rw [hbt]; simp only [↓reduceIte]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    exact ⟨fun _ => hmaxIff.mp hlt, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have hbf : decide ((if (if Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)
        then Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)) >
        Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)
      then (if Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) > Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList)
        then Int.ofNat (decodeNatLE (bs.extract 8 16).data.toList) else Int.ofNat (decodeNatLE (bs.extract 16 24).data.toList))
      else Int.ofNat (decodeNatLE (bs.extract 0 8).data.toList)) < pGoldilocks) = false := decide_eq_false hlt
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error k _ .failedVerify rfl]
    simp only [reduceCtorEq, false_and, false_iff]
    intro hall; exact hlt (hmaxIff.mpr hall)

-- --- Goldilocks Base Arithmetic (`ADD`, `SUB`, `MUL`) ---

def glAddOps : Array Opcode := #[.opAdd, pushIntOp pGoldilocks, .opMod]
def glSubOps : Array Opcode := #[.opSub, pushIntOp p2Goldilocks, .opAdd, pushIntOp pGoldilocks, .opMod]
def glMulOps : Array Opcode := #[.opMul, pushIntOp pGoldilocks, .opMod]

theorem goldilocks_add_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 3) :
    let st := evalOps glAddOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a + b) % pGoldilocks) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  unfold evalOps glAddOps
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  rw [Int.tmod_eq_emod_of_nonneg (Int.add_nonneg ha hb)]
  exact ⟨rfl, rfl⟩

theorem goldilocks_sub_correct (a b : Int) (ha : 0 ≤ a) (hb : b < pGoldilocks)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 5) :
    let st := evalOps glSubOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a - b + p2Goldilocks) % pGoldilocks) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by omega⟩
  unfold evalOps glSubOps
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_sub _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hnn : 0 ≤ a - b + p2Goldilocks := by unfold p2Goldilocks pGoldilocks at *; omega
  rw [Int.tmod_eq_emod_of_nonneg hnn]
  exact ⟨rfl, rfl⟩

theorem goldilocks_mul_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 3) :
    let st := evalOps glMulOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a * b) % pGoldilocks) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  unfold evalOps glMulOps
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha hb)]
  exact ⟨rfl, rfl⟩

-- --- Cubic Extension `Goldilocks³` (`ADDE`, `SUBE`, Kronecker `SL=17` `MULE` mod `X^3 - 7`) ---

/-- Exact production `ADDE` bytecode (`onchain-v3/lib/kernels.mjs` lines 142–147). -/
def addeOps : Array Opcode :=
  #[ .opSmallInt 3, .opRoll, .opAdd, pushIntOp pGoldilocks, .opMod, .opToAltStack,
     .opRot, .opAdd, pushIntOp pGoldilocks, .opMod, .opToAltStack,
     .opAdd, pushIntOp pGoldilocks, .opMod,
     .opFromAltStack, .opFromAltStack ]

/-- Exact production `SUBE` bytecode (`onchain-v3/lib/kernels.mjs` lines 150–155). -/
def subeOps : Array Opcode :=
  #[ .opSmallInt 3, .opRoll, .opSwap, .opSub, pushIntOp p2Goldilocks, .opAdd, pushIntOp pGoldilocks, .opMod, .opToAltStack,
     .opRot, .opSwap, .opSub, pushIntOp p2Goldilocks, .opAdd, pushIntOp pGoldilocks, .opMod, .opToAltStack,
     .opSub, pushIntOp p2Goldilocks, .opAdd, pushIntOp pGoldilocks, .opMod,
     .opFromAltStack, .opFromAltStack ]

/-- Exact production Kronecker `SL = 17` (`SHL = 136`) `MULE` bytecode (`onchain-v3/lib/kernels.mjs` lines 128–136). -/
def muleOps : Array Opcode :=
  #[ .opSmallInt 3, .opRoll, pushIntOp 136, .opLShiftNum, .opSmallInt 4, .opRoll, .opAdd, pushIntOp 136, .opLShiftNum, .opSmallInt 4, .opRoll, .opAdd,
     .opTuck, .opMul, pushIntOp 136, .opLShiftNum, .opOver, .opSmallInt 3, .opRoll, .opMul, .opAdd, pushIntOp 136, .opLShiftNum, .opRot, .opRot, .opMul, .opAdd,
     pushIntOp 85, .opNum2Bin, pushIntOp 17, .opSplit, pushIntOp 17, .opSplit, pushIntOp 17, .opSplit, pushIntOp 17, .opSplit,
     .opBin2Num, .opSmallInt 7, .opMul, .opSmallInt 3, .opRoll, .opBin2Num, .opAdd, pushIntOp pGoldilocks, .opMod, .opToAltStack,
     .opBin2Num, .opSmallInt 7, .opMul, .opRot, .opBin2Num, .opAdd, pushIntOp pGoldilocks, .opMod,
     .opSwap, .opBin2Num, pushIntOp pGoldilocks, .opMod,
     .opFromAltStack, .opSwap ]

theorem goldilocks_adde_correct (a0 a1 a2 b0 b1 b2 : Int)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 16) :
    let st := evalOps addeOps
      (encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 ::
       encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest)
      tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum ((a2 + b2) % pGoldilocks) ::
               encodeScriptNum ((a1 + b1) % pGoldilocks) ::
               encodeScriptNum ((a0 + b0) % pGoldilocks) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 16 := ⟨fuel - 16, by omega⟩
  unfold evalOps addeOps
  -- 0..5: 3 ROLL ADD P MOD TOALTSTACK
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 3 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 6..10: ROT ADD P MOD TOALTSTACK
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 11..15: ADD P MOD FROMALTSTACK FROMALTSTACK
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  rw [Int.add_comm b2 a2, Int.add_comm b1 a1,
      Int.tmod_eq_emod_of_nonneg (Int.add_nonneg ha2 hb2),
      Int.tmod_eq_emod_of_nonneg (Int.add_nonneg ha1 hb1),
      Int.tmod_eq_emod_of_nonneg (Int.add_nonneg ha0 hb0)]
  exact ⟨rfl, rfl, rfl⟩

theorem goldilocks_sube_correct (a0 a1 a2 b0 b1 b2 : Int)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : b0 < pGoldilocks) (hb1 : b1 < pGoldilocks) (hb2 : b2 < pGoldilocks)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let st := evalOps subeOps
      (encodeScriptNum b2 :: encodeScriptNum b1 :: encodeScriptNum b0 ::
       encodeScriptNum a2 :: encodeScriptNum a1 :: encodeScriptNum a0 :: rest)
      tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum ((a2 - b2 + p2Goldilocks) % pGoldilocks) ::
               encodeScriptNum ((a1 - b1 + p2Goldilocks) % pGoldilocks) ::
               encodeScriptNum ((a0 - b0 + p2Goldilocks) % pGoldilocks) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 24 := ⟨fuel - 24, by omega⟩
  unfold evalOps subeOps
  -- 0..8: 3 ROLL SWAP SUB P2 ADD P MOD TOALTSTACK
  rw [runLoop_step_empty (k + 23) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 22) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 3 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 21) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_swap _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 20) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sub _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 19) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 18) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 9..16: ROT SWAP SUB P2 ADD P MOD TOALTSTACK
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_swap _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sub _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 17..23: SUB P2 ADD P MOD FROMALTSTACK FROMALTSTACK
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sub _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hnn2 : 0 ≤ a2 - b2 + p2Goldilocks := by unfold p2Goldilocks pGoldilocks at *; omega
  have hnn1 : 0 ≤ a1 - b1 + p2Goldilocks := by unfold p2Goldilocks pGoldilocks at *; omega
  have hnn0 : 0 ≤ a0 - b0 + p2Goldilocks := by unfold p2Goldilocks pGoldilocks at *; omega
  rw [Int.tmod_eq_emod_of_nonneg hnn2, Int.tmod_eq_emod_of_nonneg hnn1, Int.tmod_eq_emod_of_nonneg hnn0]
  exact ⟨rfl, rfl, rfl⟩

private theorem ba_extract_append_left (a b : List UInt8) :
    (ByteArray.mk (a ++ b).toArray).extract 0 a.length = ByteArray.mk a.toArray := by
  apply ba_ext
  rw [ba_data_extract _ 0 a.length (Nat.zero_le _)]
  apply Array.ext
  · simp [Array.size_extract]
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add, List.getElem_toArray]
    simp only [List.size_toArray] at hi2
    exact List.getElem_append_left hi2

private theorem ba_extract_append_right (a b : List UInt8) :
    (ByteArray.mk (a ++ b).toArray).extract a.length (a ++ b).length = ByteArray.mk b.toArray := by
  apply ba_ext
  rw [ba_data_extract _ a.length (a ++ b).length (by simp)]
  apply Array.ext
  · simp [Array.size_extract]
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [List.getElem_toArray]
    simp only [List.size_toArray] at hi2
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem kronecker5_pack_pad (c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 < 2 ^ 135) (h1 : c1 < 2 ^ 135) (h2 : c2 < 2 ^ 135)
    (h3 : c3 < 2 ^ 135) (h4 : c4 < 2 ^ 135) :
    let B : Nat := 2 ^ 136
    let Pkr : Nat := c0 + B * (c1 + B * (c2 + B * (c3 + B * c4)))
    padScriptNum (encodeScriptNum (Int.ofNat Pkr)) 85 =
      some (ByteArray.mk (encodeNatFixed 17 c0 ++ encodeNatFixed 17 c1 ++
                          encodeNatFixed 17 c2 ++ encodeNatFixed 17 c3 ++ encodeNatFixed 17 c4).toArray) := by
  intro B Pkr
  have hB : B = 256 ^ 17 := by decide
  have h136 : 2 ^ 135 < 256 ^ 17 := by decide
  have hlt85 : Pkr < 128 * 256 ^ 84 := by
    have hpow : 128 * 256 ^ 84 = 2 ^ 135 * B * B * B * B := by decide
    have hlt0 : c0 < B := by omega
    have hlt1 : c1 < B := by omega
    have hlt2 : c2 < B := by omega
    have hlt3 : c3 < B := by omega
    have h4' : c4 + 1 ≤ 2 ^ 135 := h4
    have h3' : c3 + B * c4 < B * 2 ^ 135 := by
      have hle : B * (c4 + 1) ≤ B * 2 ^ 135 := Nat.mul_le_mul_left B h4'
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have h2' : c2 + B * (c3 + B * c4) < B * (B * 2 ^ 135) := by
      have hle : B * (c3 + B * c4 + 1) ≤ B * (B * 2 ^ 135) := Nat.mul_le_mul_left B h3'
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have h1' : c1 + B * (c2 + B * (c3 + B * c4)) < B * (B * (B * 2 ^ 135)) := by
      have hle : B * (c2 + B * (c3 + B * c4) + 1) ≤ B * (B * (B * 2 ^ 135)) := Nat.mul_le_mul_left B h2'
      rw [Nat.mul_add, Nat.mul_one] at hle; omega
    have h0' : Pkr < B * (B * (B * (B * 2 ^ 135))) := by
      have hle : B * (c1 + B * (c2 + B * (c3 + B * c4)) + 1) ≤ B * (B * (B * (B * 2 ^ 135))) :=
        Nat.mul_le_mul_left B h1'
      rw [Nat.mul_add, Nat.mul_one] at hle; dsimp only [Pkr]; omega
    have hcomm : B * (B * (B * (B * 2 ^ 135))) = 2 ^ 135 * B * B * B * B := by
      ac_rfl
    omega
  unfold padScriptNum
  rw [show (encodeScriptNum (Int.ofNat Pkr)).data.toList = encodeScriptNumBytes (Int.ofNat Pkr) from rfl]
  rw [padScriptNumBytes_ofNat_lt 84 Pkr hlt85]
  simp only [Option.map_some]
  congr 3
  dsimp only [Pkr]
  rw [hB]
  have s1 := encodeNatFixed_add 17 68 c0 (c1 + 256 ^ 17 * (c2 + 256 ^ 17 * (c3 + 256 ^ 17 * c4))) (by omega)
  have s2 := encodeNatFixed_add 17 51 c1 (c2 + 256 ^ 17 * (c3 + 256 ^ 17 * c4)) (by omega)
  have s3 := encodeNatFixed_add 17 34 c2 (c3 + 256 ^ 17 * c4) (by omega)
  have s4 := encodeNatFixed_add 17 17 c3 c4 (by omega)
  calc encodeNatFixed 85 (c0 + 256 ^ 17 * (c1 + 256 ^ 17 * (c2 + 256 ^ 17 * (c3 + 256 ^ 17 * c4))))
      = encodeNatFixed 17 c0 ++ encodeNatFixed 68 (c1 + 256 ^ 17 * (c2 + 256 ^ 17 * (c3 + 256 ^ 17 * c4))) := s1
    _ = encodeNatFixed 17 c0 ++ (encodeNatFixed 17 c1 ++ encodeNatFixed 51 (c2 + 256 ^ 17 * (c3 + 256 ^ 17 * c4))) := by rw [s2]
    _ = encodeNatFixed 17 c0 ++ (encodeNatFixed 17 c1 ++ (encodeNatFixed 17 c2 ++ encodeNatFixed 34 (c3 + 256 ^ 17 * c4))) := by rw [s3]
    _ = encodeNatFixed 17 c0 ++ (encodeNatFixed 17 c1 ++ (encodeNatFixed 17 c2 ++ (encodeNatFixed 17 c3 ++ encodeNatFixed 17 c4))) := by rw [s4]
    _ = encodeNatFixed 17 c0 ++ encodeNatFixed 17 c1 ++ encodeNatFixed 17 c2 ++ encodeNatFixed 17 c3 ++ encodeNatFixed 17 c4 := by simp [List.append_assoc]

/-- **Theorem 1c (`goldilocks_mule_correct` — REAL Production Kronecker `SL=17` `MULE` mod `X³ - 7`!):**
    For **ALL** canonical cubic-extension elements `a = (a0, a1, a2), b = (b0, b1, b2) ∈ [0, P)³`,
    executing the exact production `onchain-v3/lib/kernels.mjs` Kronecker `MULE` bytecode (`62` ops)
    terminates cleanly with empty altstack and exact `F_p[X]/(X^3 - 7)` product! -/
theorem goldilocks_mule_correct (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : Int.ofNat a0 < pGoldilocks) (ha1 : Int.ofNat a1 < pGoldilocks) (ha2 : Int.ofNat a2 < pGoldilocks)
    (hb0 : Int.ofNat b0 < pGoldilocks) (hb1 : Int.ofNat b1 < pGoldilocks) (hb2 : Int.ofNat b2 < pGoldilocks)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 62) :
    let st := evalOps muleOps
      (encodeScriptNum (Int.ofNat b2) :: encodeScriptNum (Int.ofNat b1) :: encodeScriptNum (Int.ofNat b0) ::
       encodeScriptNum (Int.ofNat a2) :: encodeScriptNum (Int.ofNat a1) :: encodeScriptNum (Int.ofNat a0) :: rest)
      tx idx VmConfig.unbounded fuel
    let r0 : Int := (Int.ofNat (a0 * b0) + 7 * Int.ofNat (a1 * b2 + a2 * b1)) % pGoldilocks
    let r1 : Int := (Int.ofNat (a0 * b1 + a1 * b0) + 7 * Int.ofNat (a2 * b2)) % pGoldilocks
    let r2 : Int := Int.ofNat (a0 * b2 + a1 * b1 + a2 * b0) % pGoldilocks
    st.error = none ∧ st.altStack = [] ∧
    st.stack = encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 62 := ⟨fuel - 62, by omega⟩
  have hP64 : pGoldilocks < Int.ofNat (2 ^ 64) := by decide
  have ha0' : a0 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans ha0 hP64)
  have ha1' : a1 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans ha1 hP64)
  have ha2' : a2 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans ha2 hP64)
  have hb0' : b0 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans hb0 hP64)
  have hb1' : b1 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans hb1 hP64)
  have hb2' : b2 < 2 ^ 64 := Int.ofNat_lt.mp (Int.lt_trans hb2 hP64)
  have mulLt128 : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → x * y < 2 ^ 128 := by
    intro x y hx hy
    have h2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have hlt : x * y < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
    omega
  let c0 : Nat := a0 * b0
  let c1 : Nat := a0 * b1 + a1 * b0
  let c2 : Nat := a0 * b2 + a1 * b1 + a2 * b0
  let c3 : Nat := a1 * b2 + a2 * b1
  let c4 : Nat := a2 * b2
  have hc0 : c0 < 2 ^ 135 := by have := mulLt128 a0 b0 ha0' hb0'; dsimp only [c0]; omega
  have hc1 : c1 < 2 ^ 135 := by have := mulLt128 a0 b1 ha0' hb1'; have := mulLt128 a1 b0 ha1' hb0'; dsimp only [c1]; omega
  have hc2 : c2 < 2 ^ 135 := by have := mulLt128 a0 b2 ha0' hb2'; have := mulLt128 a1 b1 ha1' hb1'; have := mulLt128 a2 b0 ha2' hb0'; dsimp only [c2]; omega
  have hc3 : c3 < 2 ^ 135 := by have := mulLt128 a1 b2 ha1' hb2'; have := mulLt128 a2 b1 ha2' hb1'; dsimp only [c3]; omega
  have hc4 : c4 < 2 ^ 135 := by have := mulLt128 a2 b2 ha2' hb2'; dsimp only [c4]; omega
  let B : Nat := 2 ^ 136
  let Pkr : Nat := c0 + B * (c1 + B * (c2 + B * (c3 + B * c4)))
  have hKrEq :
      ((Int.ofNat b2 * ((Int.ofNat a2 * Int.ofNat B + Int.ofNat a1) * Int.ofNat B + Int.ofNat a0) * Int.ofNat B +
        ((Int.ofNat a2 * Int.ofNat B + Int.ofNat a1) * Int.ofNat B + Int.ofNat a0) * Int.ofNat b1) * Int.ofNat B +
       Int.ofNat b0 * ((Int.ofNat a2 * Int.ofNat B + Int.ofNat a1) * Int.ofNat B + Int.ofNat a0)) =
      Int.ofNat Pkr := by
    have hNat :
        ((b2 * ((a2 * B + a1) * B + a0) * B + ((a2 * B + a1) * B + a0) * b1) * B +
         b0 * ((a2 * B + a1) * B + a0)) = Pkr := by
      dsimp only [Pkr, c0, c1, c2, c3, c4]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have m1 : b2 * (a2 * (B * (B * (B * B)))) = B * (B * (B * (B * (a2 * b2)))) := by ac_rfl
      have m2 : b2 * (a1 * (B * (B * B))) = B * (B * (B * (a1 * b2))) := by ac_rfl
      have m3 : b2 * (a0 * (B * B)) = B * (B * (a0 * b2)) := by ac_rfl
      have m4 : a2 * (B * (B * (b1 * B))) = B * (B * (B * (a2 * b1))) := by ac_rfl
      have m5 : a1 * (B * (b1 * B)) = B * (B * (a1 * b1)) := by ac_rfl
      have m6 : a0 * (b1 * B) = B * (a0 * b1) := by ac_rfl
      have m7 : b0 * (a2 * (B * B)) = B * (B * (a2 * b0)) := by ac_rfl
      have m8 : b0 * (a1 * B) = B * (a1 * b0) := by ac_rfl
      have m9 : b0 * a0 = a0 * b0 := Nat.mul_comm b0 a0
      rw [m1, m2, m3, m4, m5, m6, m7, m8, m9]
      ac_rfl
    simpa [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] using congrArg Int.ofNat hNat
  have hPad := kronecker5_pack_pad c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4
  let e0 := encodeNatFixed 17 c0
  let e1 := encodeNatFixed 17 c1
  let e2 := encodeNatFixed 17 c2
  let e3 := encodeNatFixed 17 c3
  let e4 := encodeNatFixed 17 c4
  have hl0 : e0.length = 17 := encodeNatFixed_length 17 c0
  have hl1 : e1.length = 17 := encodeNatFixed_length 17 c1
  have hl2 : e2.length = 17 := encodeNatFixed_length 17 c2
  have hl3 : e3.length = 17 := encodeNatFixed_length 17 c3
  have hl4 : e4.length = 17 := encodeNatFixed_length 17 c4
  have h135_16 : 2 ^ 135 = 128 * 256 ^ 16 := by decide
  have hd0 : decodeScriptNum (ByteArray.mk e0.toArray) = Int.ofNat c0 := by
    unfold decodeScriptNum; simpa using decodeScriptNumBytes_encodeNatFixed 16 c0 (by omega)
  have hd1 : decodeScriptNum (ByteArray.mk e1.toArray) = Int.ofNat c1 := by
    unfold decodeScriptNum; simpa using decodeScriptNumBytes_encodeNatFixed 16 c1 (by omega)
  have hd2 : decodeScriptNum (ByteArray.mk e2.toArray) = Int.ofNat c2 := by
    unfold decodeScriptNum; simpa using decodeScriptNumBytes_encodeNatFixed 16 c2 (by omega)
  have hd3 : decodeScriptNum (ByteArray.mk e3.toArray) = Int.ofNat c3 := by
    unfold decodeScriptNum; simpa using decodeScriptNumBytes_encodeNatFixed 16 c3 (by omega)
  have hd4 : decodeScriptNum (ByteArray.mk e4.toArray) = Int.ofNat c4 := by
    unfold decodeScriptNum; simpa using decodeScriptNumBytes_encodeNatFixed 16 c4 (by omega)
  unfold evalOps muleOps
  -- 0..11: pack A = (a2 * B + a1) * B + a0
  rw [runLoop_step_empty (k + 61) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 60) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 3 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 59) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 58) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_lshiftnum_unbounded _ (Int.ofNat a2) 136 _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 57) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 4 rfl]
  rw [runLoop_step_empty (k + 56) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 4 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 55) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 54) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 53) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_lshiftnum_unbounded _ _ 136 _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 52) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 4 rfl]
  rw [runLoop_step_empty (k + 51) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 4 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 50) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  -- 12..26: TUCK MUL 136 LSHIFTNUM OVER 3 ROLL MUL ADD 136 LSHIFTNUM ROT ROT MUL ADD
  rw [runLoop_step_empty (k + 49) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_tuck _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 48) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 47) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 46) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_lshiftnum_unbounded _ _ 136 _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 45) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_over _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 44) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 43) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 3 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 42) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 41) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 40) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 39) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_lshiftnum_unbounded _ _ 136 _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 38) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 37) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 36) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 35) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [hKrEq]
  -- 27..28: 85 NUM2BIN
  rw [runLoop_step_empty (k + 34) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 33) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_num2bin_ok _ 85 (Int.ofNat Pkr) _ _ rfl rfl rfl hPad]
  -- 29..36: 17 SPLIT × 4
  have hassoc : e0 ++ e1 ++ e2 ++ e3 ++ e4 = e0 ++ (e1 ++ (e2 ++ (e3 ++ e4))) := by simp [List.append_assoc]
  rw [hassoc]
  have hs0 : (ByteArray.mk (e0 ++ (e1 ++ (e2 ++ (e3 ++ e4)))).toArray).size = 85 := by simp [ByteArray.size, hl0, hl1, hl2, hl3, hl4]
  have hs1 : (ByteArray.mk (e1 ++ (e2 ++ (e3 ++ e4))).toArray).size = 68 := by simp [ByteArray.size, hl1, hl2, hl3, hl4]
  have hs2 : (ByteArray.mk (e2 ++ (e3 ++ e4)).toArray).size = 51 := by simp [ByteArray.size, hl2, hl3, hl4]
  have hs3 : (ByteArray.mk (e3 ++ e4).toArray).size = 34 := by simp [ByteArray.size, hl3, hl4]
  rw [runLoop_step_empty (k + 32) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 31) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 17 _ _ rfl rfl rfl (by omega), hs0,
      show (17 : Nat) = e0.length from hl0.symm, ba_extract_append_left,
      show (85 : Nat) = (e0 ++ (e1 ++ (e2 ++ (e3 ++ e4)))).length by simp [hl0, hl1, hl2, hl3, hl4], ba_extract_append_right]
  rw [runLoop_step_empty (k + 30) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 29) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 17 _ _ rfl rfl rfl (by omega), hs1,
      show (17 : Nat) = e1.length from hl1.symm, ba_extract_append_left,
      show (68 : Nat) = (e1 ++ (e2 ++ (e3 ++ e4))).length by simp [hl1, hl2, hl3, hl4], ba_extract_append_right]
  rw [runLoop_step_empty (k + 28) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 27) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 17 _ _ rfl rfl rfl (by omega), hs2,
      show (17 : Nat) = e2.length from hl2.symm, ba_extract_append_left,
      show (51 : Nat) = (e2 ++ (e3 ++ e4)).length by simp [hl2, hl3, hl4], ba_extract_append_right]
  rw [runLoop_step_empty (k + 26) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 25) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 17 _ _ rfl rfl rfl (by omega), hs3,
      show (17 : Nat) = e3.length from hl3.symm, ba_extract_append_left,
      show (34 : Nat) = (e3 ++ e4).length by simp [hl3, hl4], ba_extract_append_right]
  -- 37..46: BIN2NUM 7 MUL 3 ROLL BIN2NUM ADD P MOD TOALTSTACK
  rw [runLoop_step_empty (k + 24) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, hd4]
  rw [runLoop_step_empty (k + 23) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 7 rfl]
  rw [runLoop_step_empty (k + 22) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 21) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 20) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_roll _ 3 _ _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 19) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, hd1]
  rw [runLoop_step_empty (k + 18) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 47..54: BIN2NUM 7 MUL ROT BIN2NUM ADD P MOD
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, hd3]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 7 rfl]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mul _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_rot _ _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, hd0]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_add _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  -- 55..61: SWAP BIN2NUM P MOD FROMALTSTACK SWAP
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_swap _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, hd2]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_swap _ _ _ _ rfl rfl]
  rw [runLoop_done_empty (k + 1) _ rfl rfl (by simp)]
  have hnn1 : 0 ≤ Int.ofNat c4 * Int.ofNat 7 + Int.ofNat c1 :=
    Int.add_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)
  have hnn0 : 0 ≤ Int.ofNat c3 * Int.ofNat 7 + Int.ofNat c0 :=
    Int.add_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)) (Int.ofNat_nonneg _)
  have hnn2 : 0 ≤ Int.ofNat c2 := Int.ofNat_nonneg c2
  rw [Int.tmod_eq_emod_of_nonneg hnn1, Int.tmod_eq_emod_of_nonneg hnn0, Int.tmod_eq_emod_of_nonneg hnn2]
  have eq1 : Int.ofNat c4 * Int.ofNat 7 + Int.ofNat c1 = Int.ofNat c1 + 7 * Int.ofNat c4 := by
    rw [Int.add_comm, Int.mul_comm]; rfl
  have eq0 : Int.ofNat c3 * Int.ofNat 7 + Int.ofNat c0 = Int.ofNat c0 + 7 * Int.ofNat c3 := by
    rw [Int.add_comm, Int.mul_comm]; rfl
  rw [eq1, eq0]
  exact ⟨rfl, rfl, rfl⟩

-- --- Track 1: Goldilocks `rotToSignedShift` Identity (`2^96 ≡ -1 mod P` & `OP_LSHIFTNUM P OP_MOD`) ---

/-- Fundamental Goldilocks 192nd root of unity identity: `2^96 ≡ -1 (mod P)` and `2^192 ≡ 1 (mod P)`. -/
theorem goldilocks_two_pow_96_neg_one :
    Int.ofNat (2 ^ 96) % pGoldilocks = pGoldilocks - 1 ∧
    Int.ofNat (2 ^ 192) % pGoldilocks = 1 := by
  decide

/-- Exact CashVM signed-shift rotation kernel (`onchain-v3/lib/kernels.mjs` lines 498 & 538):
    `<shift> OP_LSHIFTNUM <P> OP_MOD`. -/
def glShiftRotOps (shift : Nat) : Array Opcode :=
  #[ pushIntOp (Int.ofNat shift), .opLShiftNum, pushIntOp pGoldilocks, .opMod ]

/-- **Theorem 1d (`goldilocks_signed_shift_rot_correct`):**
    For **ALL** non-negative `x : Int` and **ALL** `shift : Nat`:
    1. Executing `<shift> OP_LSHIFTNUM <P> OP_MOD` cleanly computes `(x * 2^shift) % P`.
    2. For `shift = s + 96`, this equals `(x * (P - (2^s) % P)) % P` (`x * (-2^s) mod P`)! -/
theorem goldilocks_signed_shift_rot_correct (x : Int) (hx : 0 ≤ x) (shift : Nat)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 4) :
    let st := evalOps (glShiftRotOps shift) (encodeScriptNum x :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧
    st.stack = encodeScriptNum ((x * Int.ofNat (2 ^ shift)) % pGoldilocks) :: rest ∧
    (∀ s : Nat, shift = s + 96 →
      (x * Int.ofNat (2 ^ shift)) % pGoldilocks =
      (x * (pGoldilocks - (Int.ofNat (2 ^ s) % pGoldilocks))) % pGoldilocks) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 4 := ⟨fuel - 4, by omega⟩
  unfold evalOps glShiftRotOps
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_lshiftnum_unbounded _ x shift rest rfl rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl pGoldilocks_ne_zero]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hnn : 0 ≤ x * Int.ofNat (2 ^ shift) := Int.mul_nonneg hx (Int.ofNat_nonneg _)
  rw [Int.tmod_eq_emod_of_nonneg hnn]
  refine ⟨rfl, rfl, ?_⟩
  intro s hs
  subst hs
  have h2pow : Int.ofNat (2 ^ (s + 96)) = Int.ofNat (2 ^ s) * Int.ofNat (2 ^ 96) := by
    rw [Nat.pow_add]; rfl
  rw [h2pow, ← Int.mul_assoc]
  have hPm1 : (pGoldilocks - 1) % pGoldilocks = pGoldilocks - 1 := by decide
  have hstep1 : (x * Int.ofNat (2 ^ s) * Int.ofNat (2 ^ 96)) % pGoldilocks =
      ((x * Int.ofNat (2 ^ s)) * (pGoldilocks - 1)) % pGoldilocks := by
    rw [Int.mul_emod, goldilocks_two_pow_96_neg_one.1]
    rw [Int.mul_emod (x * Int.ofNat (2 ^ s)) (pGoldilocks - 1), hPm1]
  rw [hstep1]
  have hmod96 : (Int.ofNat (2 ^ s) * (pGoldilocks - 1)) % pGoldilocks =
      (pGoldilocks - Int.ofNat (2 ^ s) % pGoldilocks) % pGoldilocks := by
    have h1 : (Int.ofNat (2 ^ s) * (pGoldilocks - 1)) % pGoldilocks =
        ((Int.ofNat (2 ^ s) % pGoldilocks) * (pGoldilocks - 1)) % pGoldilocks := by
      calc (Int.ofNat (2 ^ s) * (pGoldilocks - 1)) % pGoldilocks
        _ = ((Int.ofNat (2 ^ s) % pGoldilocks) * ((pGoldilocks - 1) % pGoldilocks)) % pGoldilocks :=
            Int.mul_emod _ _ _
        _ = ((Int.ofNat (2 ^ s) % pGoldilocks % pGoldilocks) * ((pGoldilocks - 1) % pGoldilocks)) % pGoldilocks := by
            rw [Int.emod_emod]
        _ = ((Int.ofNat (2 ^ s) % pGoldilocks) * (pGoldilocks - 1)) % pGoldilocks :=
            (Int.mul_emod _ _ _).symm
    rw [h1]
    let m := Int.ofNat (2 ^ s) % pGoldilocks
    have hdiff : m * (pGoldilocks - 1) = (pGoldilocks - m) + (m - 1) * pGoldilocks := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]; omega
    change (m * (pGoldilocks - 1)) % pGoldilocks = (pGoldilocks - m) % pGoldilocks
    rw [hdiff, Int.add_mul_emod_self_right]
  rw [Int.mul_assoc, Int.mul_emod, hmod96, ← Int.mul_emod]

/-- Exact 16-entry `ROTS[5]` (and prefix `ROTS[4]..ROTS[1]`) shift table from `onchain-v3/lib/kernels.mjs`. -/
def rot5ShiftTable : List (Nat × Int) :=
  [ (0, 1),
    (144, 18446462594437873665),
    (72, 1099511627520),
    (24, 16777216),
    (36, 68719476736),
    (180, 18442240469788262401),
    (108, 18446744069414580225),
    (60, 1152921504606846976),
    (114, 18446744069414322177),
    (66, 17179869180),
    (186, 18158513693329981441),
    (138, 18446739671368073217),
    (150, 18428729670905102337),
    (102, 18446744069414584257),
    (30, 1073741824),
    (174, 18446673700670423041) ]

/-- Every single root in `ROTS[5]` (and therefore `ROTS[4]..ROTS[1]`) equals `2^sh mod P` with `sh < 192`! -/
theorem rot5_signed_shifts_exact :
    rot5ShiftTable.all (fun p => p.1 < 192 && (Int.ofNat (2 ^ p.1) % pGoldilocks == p.2)) = true := by
  decide

/-! ## Section 2: Checked Constant-Size Zero-Pad (`0 B` Malleability Proof) -/

/-- Exact constant-size checked zero-pad bytecode from `onchain-v3/tx.mjs` lines 330–331:
    `OP_0 <TARGET> OP_3 OP_PICK OP_SIZE OP_NIP OP_SUB OP_NUM2BIN OP_EQUALVERIFY`
    executed on stack `[pad, sibs, ...]` (top = `pad`, index 1 = `sibs`). -/
def checkedZeroPadOps (target : Nat) : Array Opcode :=
  #[ .push .op0 ByteArray.empty, pushIntOp (Int.ofNat target),
     .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify ]

theorem byteArray_eq_zeros_iff (bs : ByteArray) (n : Nat) :
    bs = ByteArray.mk (List.replicate n (0x00 : UInt8)).toArray ↔
      (bs.size = n ∧ ∀ i (hi : i < bs.size), bs.data[i]'hi = (0x00 : UInt8)) := by
  constructor
  · intro h
    subst h
    refine ⟨by simp [ByteArray.size], ?_⟩
    intro i hi
    simp only [List.getElem_toArray, List.getElem_replicate]
  · rintro ⟨hsz, hall⟩
    apply ba_ext
    apply Array.ext
    · simpa [ByteArray.size] using hsz
    · intro i hi1 hi2
      simp only [List.getElem_toArray, List.getElem_replicate]
      exact hall i hi1

/-- **Theorem 2a (`checked_zero_pad_unique`):**
    For **ALL** `target : Nat`, **ALL** `sibs pad : ByteArray` with `sibs.size ≤ target`,
    executing `checkedZeroPadOps target` on `pad :: sibs :: rest` accepts cleanly
    **if and only if** `pad.size = target - sibs.size` AND every single byte `pad[i] = 0x00`! -/
theorem checked_zero_pad_unique (target : Nat) (sibs pad : ByteArray) (hle : sibs.size ≤ target)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 9) :
    let st := evalOps (checkedZeroPadOps target) (pad :: sibs :: rest) tx idx VmConfig.unbounded fuel
    (st.error = none ↔
      (pad.size = target - sibs.size ∧ ∀ i (hi : i < pad.size), pad.data[i]'hi = (0x00 : UInt8))) ∧
    (st.error = none → st.stack = sibs :: rest) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 9 := ⟨fuel - 9, by omega⟩
  unfold evalOps checkedZeroPadOps
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [stepOne_op0_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_pick _ 3 _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_size _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_nip _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sub _ _ _ _ rfl rfl rfl]
  have hsubEq : Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size) := by
    exact (Int.ofNat_sub hle).symm
  rw [hsubEq]
  -- 7: OP_NUM2BIN
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_num2bin_zero _ (target - sibs.size) _ rfl rfl rfl]
  -- 8: OP_EQUALVERIFY
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases heqB : (pad == ByteArray.mk (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray) with
  | true =>
    simp only [↓reduceIte]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    have hpeq : pad = ByteArray.mk (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray := eq_of_beq heqB
    simp [(byteArray_eq_zeros_iff pad (target - sibs.size)).mp hpeq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error k _ .failedVerify rfl]
    refine ⟨?_, ?_⟩
    · simp only [reduceCtorEq, false_iff]
      intro hspec
      have hpeq : pad = ByteArray.mk (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray :=
        (byteArray_eq_zeros_iff pad (target - sibs.size)).mpr hspec
      rw [hpeq, beq_self_eq_true] at heqB
      cases heqB
    · intro h; cases h

/-- **Corollary 2b (`checked_zero_pad_zero_malleability` — `0 B` Witness Malleability):**
    If two witness pads `pad1, pad2` both satisfy `checkedZeroPadOps target` for the same `sibs`,
    then **`pad1 = pad2`** (zero malleable bytes!). -/
theorem checked_zero_pad_zero_malleability (target : Nat) (sibs pad1 pad2 : ByteArray)
    (hle : sibs.size ≤ target) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (fuel : Nat) (hfuel : fuel ≥ 9)
    (h1 : (evalOps (checkedZeroPadOps target) (pad1 :: sibs :: rest) tx idx VmConfig.unbounded fuel).error = none)
    (h2 : (evalOps (checkedZeroPadOps target) (pad2 :: sibs :: rest) tx idx VmConfig.unbounded fuel).error = none) :
    pad1 = pad2 := by
  have hp1 := (byteArray_eq_zeros_iff pad1 _).mpr ((checked_zero_pad_unique target sibs pad1 hle rest tx idx fuel hfuel).1.mp h1)
  have hp2 := (byteArray_eq_zeros_iff pad2 _).mpr ((checked_zero_pad_unique target sibs pad2 hle rest tx idx fuel hfuel).1.mp h2)
  exact hp1.trans hp2.symm

/-! ## Section 3: Generalized `N`-Input `R` Covenant Pinning + `blob1` SHA-256 Code Auth -/

/-- Exact 29-opcode `N`-input covenant-pinning + `blob1` SHA-256 code-authentication prefix
    from `onchain-v3/tx.mjs` lines 606–615. -/
def whirRAuthPrefix (N : Nat) (p0 : ByteArray) (codeLen : Nat) (codeHash : ByteArray) : Array Opcode :=
  #[ .opTxInputCount, pushIntOp (Int.ofNat N), .opNumEqualVerify,
     .push .op0 ByteArray.empty,
     .opBegin,
       .opDup, .opUtxoBytecode, .opActiveBytecode, .opEqualVerify,
       .op1Add, .opDup, pushIntOp (Int.ofNat N), .opNumEqual,
     .opUntil,
     .opDrop,
     .opSmallInt 1, .opInputBytecode,
     pushIntOp (Int.ofNat p0.size), .opSplit, .opSwap, pushBytesOp p0, .opEqualVerify,
     pushIntOp (Int.ofNat codeLen), .opSplit, .opDrop,
     .opDup, .opSha256, pushBytesOp codeHash, .opEqualVerify ]

/-- Helper: `stepOne` on `pushBytesOp data` works in ANY active `controlStack` (including inside `OP_BEGIN..OP_UNTIL`)! -/
private theorem stepOne_pushBytesOp_active (st : VmState)
    (hcfg : st.cfg = VmConfig.unbounded) (hact : executionIsActive st.controlStack = true)
    (data : ByteArray) :
    stepOne st (pushBytesOp data) = { st with stack := data :: st.stack, ip := st.ip + 1 } := by
  have hEq := stepOne_pushBytesOp_unbounded { st with controlStack := [] } hcfg rfl data
  have hpush : (pushBytesOp data).isPush = true := by
    unfold pushBytesOp
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl
  have hLift : ∀ op : Opcode, op.isPush = true →
      stepOne st op = { (stepOne { st with controlStack := [] } op) with controlStack := st.controlStack } := by
    intro op hop
    cases op with
    | push kind bs =>
      unfold stepOne stepActive
      simp only [hact, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : (st.cfg.requireMinimalEncoding && !isMinimalPush kind bs) = true
      · simp [hm, fail]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [pushChecked_unbounded st hcfg, pushChecked_unbounded { st with controlStack := [] } hcfg]
    | op1Negate => unfold stepOne stepActive; simp [hact, executionIsActive]
    | opSmallInt n => unfold stepOne stepActive; simp [hact, executionIsActive]
    | _ => simp [Opcode.isPush] at hop
  rw [hLift (pushBytesOp data) hpush, hEq]

/-- Inductive loop invariant for `whirRAuthPrefix`'s `OP_BEGIN .. OP_UNTIL` self-pinning loop
    for ANY `N ≥ 1` and ANY counter `i < N`. -/
theorem whirR_loop_general (N : Nat) (p0 : ByteArray) (codeLen : Nat) (codeHash : ByteArray)
    (ops : Array Opcode) (i : Nat) (hi : i < N)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat)
    (hpre : ∀ j (hj : j < 29), ∃ hlt : j < ops.size, ops[j]'hlt = (whirRAuthPrefix N p0 codeLen codeHash)[j]'hj)
    (hok : (runLoop fuel {
        ops := ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: rest,
        altStack := [], controlStack := [.loop 4 false],
        fnTable := [], tx := tx, inputIndex := idx,
        cfg := VmConfig.unbounded, error := none }).error = none) :
    (∀ k, i ≤ k → k < N →
      ∃ hlt : k < tx.sourceOutputs.size,
        (tx.sourceOutputs[k]'hlt).lockingBytecode = encodeBytecode ops) ∧
    (∃ f_after,
      (runLoop f_after {
        ops := ops, ip := 14, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat N) :: rest,
        altStack := [], controlStack := [],
        fnTable := [], tx := tx, inputIndex := idx,
        cfg := VmConfig.unbounded, error := none }).error = none) := by
  have hact : executionIsActive [.loop 4 false] = true := rfl
  have hunw : ∀ st : VmState, st.controlStack = [.loop 4 false] →
      unwindFrames st (st.controlStack.length + 1) = st := by
    intro st hc; rw [hc]; unfold unwindFrames; simp [hc]
  have stepL : ∀ (f : Nat) (st : VmState) (he : st.error = none) (hc : st.controlStack = [.loop 4 false])
      (hip : st.ip < st.ops.size),
      runLoop (f + 1) st = runLoop f (stepOne st (st.ops[st.ip]'hip)) := by
    intro f st he hc hip
    rw [runLoop.eq_def, he, hunw st hc]; simp [hip]
  have needFuel : ∀ (st : VmState) (he : st.error = none) (hc : st.controlStack = [.loop 4 false])
      (hip : st.ip < st.ops.size), (runLoop 0 st).error = none → False := by
    intro st he hc hip h
    rw [runLoop.eq_def, he, hunw st hc] at h; simp [hip, fail] at h
  obtain ⟨h5, ho5⟩ := hpre 5 (by decide)
  obtain ⟨h6, ho6⟩ := hpre 6 (by decide)
  obtain ⟨h7, ho7⟩ := hpre 7 (by decide)
  obtain ⟨h8, ho8⟩ := hpre 8 (by decide)
  obtain ⟨h9, ho9⟩ := hpre 9 (by decide)
  obtain ⟨h10, ho10⟩ := hpre 10 (by decide)
  obtain ⟨h11, ho11⟩ := hpre 11 (by decide)
  obtain ⟨h12, ho12⟩ := hpre 12 (by decide)
  obtain ⟨h13, ho13⟩ := hpre 13 (by decide)
  cases fuel with | zero => exact absurd hok (needFuel _ rfl rfl h5) | succ f1 =>
  rw [stepL f1 _ rfl rfl h5, ho5] at hok
  simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_dup _ _ _ hact rfl] at hok
  cases f1 with | zero => exact absurd hok (needFuel _ rfl rfl h6) | succ f2 =>
  rw [stepL f2 _ rfl rfl h6, ho6] at hok
  simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hok
  have hinneg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg i)
  have htoNat : (Int.ofNat i).toNat = i := rfl
  simp only [hinneg, ↓reduceIte, htoNat] at hok
  cases hutxo : tx.sourceOutputs[i]? with
  | none =>
    simp only [hutxo, fail] at hok
    rw [runLoop_error f2 _ .invalidUtxoIndex rfl] at hok; simp at hok
  | some u =>
    simp only [hutxo] at hok
    rw [pushChecked_unbounded _ rfl] at hok
    cases f2 with | zero => exact absurd hok (needFuel _ rfl rfl h7) | succ f3 =>
    rw [stepL f3 _ rfl rfl h7, ho7] at hok
    simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
      stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rw [pushChecked_unbounded _ rfl] at hok
    have hextr : ops.extract 0 ops.size = ops := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    rw [hextr] at hok
    cases f3 with | zero => exact absurd hok (needFuel _ rfl rfl h8) | succ f4 =>
    rw [stepL f4 _ rfl rfl h8, ho8] at hok
    simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
      stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases heqB : (u.lockingBytecode == encodeBytecode ops) with
    | false =>
      simp only [heqB, Bool.false_eq_true, ↓reduceIte, fail] at hok
      rw [runLoop_error f4 _ .failedVerify rfl] at hok; simp at hok
    | true =>
      simp only [heqB, ↓reduceIte] at hok
      have hLockEq : u.lockingBytecode = encodeBytecode ops := eq_of_beq heqB
      have hil : i < tx.sourceOutputs.size := by
        cases hdec : decide (i < tx.sourceOutputs.size) with
        | true => exact of_decide_eq_true hdec
        | false =>
          have hge := Nat.le_of_not_lt (of_decide_eq_false hdec)
          rw [Array.getElem?_eq_none hge] at hutxo; cases hutxo
      have huEq : tx.sourceOutputs[i]'hil = u := by
        rw [Array.getElem?_eq_getElem hil] at hutxo; exact Option.some.inj hutxo
      have hThis : ∃ hlt : i < tx.sourceOutputs.size, (tx.sourceOutputs[i]'hlt).lockingBytecode = encodeBytecode ops :=
        ⟨hil, by rw [huEq]; exact hLockEq⟩
      cases f4 with | zero => exact absurd hok (needFuel _ rfl rfl h9) | succ f5 =>
      rw [stepL f5 _ rfl rfl h9, ho9] at hok
      simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, unaryNumOp,
        decodeNum_unbounded_encode, encodeNumChecked_unbounded] at hok
      cases f5 with | zero => exact absurd hok (needFuel _ rfl rfl h10) | succ f6 =>
      rw [stepL f6 _ rfl rfl h10, ho10] at hok
      simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_dup _ _ _ hact rfl] at hok
      cases f6 with | zero => exact absurd hok (needFuel _ rfl rfl h11) | succ f7 =>
      rw [stepL f7 _ rfl rfl h11, ho11] at hok
      simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp] at hok
      rw [stepOne_pushBytesOp_active _ rfl hact] at hok
      cases f7 with | zero => exact absurd hok (needFuel _ rfl rfl h12) | succ f8 =>
      rw [stepL f8 _ rfl rfl h12, ho12] at hok
      simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp,
        decodeNum_unbounded_encode] at hok
      cases f8 with | zero => exact absurd hok (needFuel _ rfl rfl h13) | succ f9 =>
      rw [stepL f9 _ rfl rfl h13, ho13] at hok
      simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool] at hok
      have haddEq : Int.ofNat i + 1 = Int.ofNat (i + 1) := by simp [Int.ofNat_eq_coe]
      rw [haddEq] at hok
      by_cases hlast : i + 1 = N
      · rw [hlast] at hok
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        refine ⟨?_, ⟨f9, hok⟩⟩
        intro k hge hlt
        have hki : k = i := by omega
        subst hki; exact hThis
      · have hneN : (Int.ofNat (i + 1) == Int.ofNat N) = false := by
          apply beq_false_of_ne
          intro h; exact hlast (Int.ofNat.inj h)
        simp only [hneN, Bool.false_eq_true, ↓reduceIte] at hok
        have hi' : i + 1 < N := by omega
        obtain ⟨hRest, hAfter⟩ := whirR_loop_general N p0 codeLen codeHash ops (i + 1) hi' rest tx idx f9 hpre hok
        refine ⟨?_, hAfter⟩
        intro k hge hlt
        by_cases hki : k = i
        · subst hki; exact hThis
        · exact hRest k (by omega) hlt
termination_by N - i
decreasing_by omega

/-- **Theorem 3a (`whir_N_input_covenant_pin_and_code_auth`):**
    Generalized to **ANY `N ≥ 2`** and **ALL** adversarial transactions `tx : Tx`!
    If Input 0 is a P2S input running `ops = whirRAuthPrefix N p0 codeLen codeHash ++ suffix`
    (with `L = encodeBytecode ops`), and `AcceptsTx tx VmConfig.unbounded fuel` holds, then:
    1. `tx.inputs.size = N ∧ tx.sourceOutputs.size = N`,
    2. For ALL `k < N`: `(tx.sourceOutputs[k]!).lockingBytecode = L` (every input runs `R`),
    3. For ALL `k < N`: `InputAccepts tx k VmConfig.unbounded fuel`,
    4. Input 1's unlocking bytecode starts with `p0` followed by a `codeLen`-byte `blob1`
       whose SHA-256 hash equals **`codeHash`** (`Sha256.sha256 blob1 = codeHash`)! -/
theorem whir_N_input_covenant_pin_and_code_auth (N : Nat) (hN : 2 ≤ N)
    (p0 : ByteArray) (codeLen : Nat) (codeHash : ByteArray)
    (suffix : Array Opcode) (tx : Tx) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hNotP2SH : ∀ u, tx.sourceOutputs[0]? = some u → isP2SH32 u.lockingBytecode = none)
    (hInput0Lock : ∀ u, tx.sourceOutputs[0]? = some u →
      decodeBytecode u.lockingBytecode = some (whirRAuthPrefix N p0 codeLen codeHash ++ suffix))
    (hAcc : AcceptsTx tx VmConfig.unbounded fuel) :
    let L := encodeBytecode (whirRAuthPrefix N p0 codeLen codeHash ++ suffix)
    tx.inputs.size = N ∧
    tx.sourceOutputs.size = N ∧
    (∀ k, k < N → ∃ hlt : k < tx.sourceOutputs.size, (tx.sourceOutputs[k]'hlt).lockingBytecode = L) ∧
    (∀ k, k < N → InputAccepts tx k VmConfig.unbounded fuel) ∧
    (∃ (h1 : 1 < tx.inputs.size),
      let u1 := (tx.inputs[1]'h1).unlockingBytecode
      let blob1 := (u1.extract p0.size u1.size).extract 0 codeLen
      p0.size + codeLen ≤ u1.size ∧
      u1.extract 0 p0.size = p0 ∧
      blob1.size = codeLen ∧
      Sha256.sha256 blob1 = codeHash) := by
  obtain ⟨hSizeEq, hAllAcc⟩ := hAcc
  have hAcc0 := hAllAcc 0 h0pos
  unfold InputAccepts evalInput at hAcc0
  have hOut0Pos : 0 < tx.sourceOutputs.size := by omega
  have hInp : tx.inputs[0]? = some (tx.inputs[0]'h0pos) := Array.getElem?_eq_getElem h0pos
  have hU : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hOut0Pos) := Array.getElem?_eq_getElem hOut0Pos
  rw [hInp, hU] at hAcc0
  simp only at hAcc0
  cases hdecU : decodeBytecode (tx.inputs[0]'h0pos).unlockingBytecode with
  | none => rw [hdecU] at hAcc0; simp at hAcc0
  | some uOps =>
    rw [hdecU] at hAcc0
    have hreq : VmConfig.unbounded.requirePushOnlyUnlocking = true := rfl
    rw [hreq] at hAcc0
    simp only [Bool.true_and] at hAcc0
    cases hpush : (!allPushOnly uOps) with
    | true => rw [hpush] at hAcc0; simp at hAcc0
    | false =>
      rw [hpush] at hAcc0
      simp only [Bool.false_eq_true, ↓reduceIte] at hAcc0
      cases hErrU : (evalOps uOps [] tx 0 VmConfig.unbounded fuel).error with
      | some e => simp [hErrU] at hAcc0
      | none =>
        simp only [hErrU] at hAcc0
        rw [hNotP2SH _ hU] at hAcc0
        simp only [evalScript, hInput0Lock _ hU] at hAcc0
        let ops := whirRAuthPrefix N p0 codeLen codeHash ++ suffix
        let initSt := (evalOps uOps [] tx 0 VmConfig.unbounded fuel).stack
        have hok : (evalOps ops initSt tx 0 VmConfig.unbounded fuel).error = none := by
          cases hle : (evalOps ops initSt tx 0 VmConfig.unbounded fuel).error with
          | none => rfl
          | some e => dsimp only [ops, initSt] at hle; simp [hle] at hAcc0
        have hpre : ∀ j (hj : j < 29), ∃ hlt : j < ops.size, ops[j]'hlt = (whirRAuthPrefix N p0 codeLen codeHash)[j]'hj := by
          intro j hj
          have hltW : j < (whirRAuthPrefix N p0 codeLen codeHash).size := hj
          refine ⟨by simp [ops, Array.size_append]; omega, ?_⟩
          exact Array.getElem_append_left hltW
        have needF0 : ∀ (s : VmState), s.error = none → s.controlStack = [] → s.ip < s.ops.size →
            (runLoop 0 s).error = none → False := by
          intro s he hc hip h; rw [runLoop.eq_def, he, unwindFrames_empty s hc] at h; simp [hip, fail] at h
        obtain ⟨h0, ho0⟩ := hpre 0 (by decide)
        obtain ⟨h1, ho1⟩ := hpre 1 (by decide)
        obtain ⟨h2, ho2⟩ := hpre 2 (by decide)
        obtain ⟨h3, ho3⟩ := hpre 3 (by decide)
        obtain ⟨h4, ho4⟩ := hpre 4 (by decide)
        unfold evalOps at hok
        cases fuel with | zero => exact absurd hok (needF0 _ rfl rfl h0) | succ f1 =>
        rw [runLoop_step_empty f1 _ rfl rfl h0, ho0] at hok
        simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases f1 with | zero => exact absurd hok (needF0 _ rfl rfl h1) | succ f2 =>
        rw [runLoop_step_empty f2 _ rfl rfl h1, ho1] at hok
        simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp] at hok
        rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hok
        cases f2 with | zero => exact absurd hok (needF0 _ rfl rfl h2) | succ f3 =>
        rw [runLoop_step_empty f3 _ rfl rfl h2, ho2] at hok
        simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hok
        cases heqN : ((Int.ofNat tx.inputs.size) == Int.ofNat N) with
        | false =>
          exfalso; simp only [heqN, Bool.false_eq_true, ↓reduceIte, fail] at hok
          rw [runLoop_error f3 _ .failedVerify rfl] at hok; simp at hok
        | true =>
          simp only [heqN, ↓reduceIte] at hok
          have hLenN : tx.inputs.size = N := Int.ofNat.inj (eq_of_beq heqN)
          cases f3 with | zero => exact absurd hok (needF0 _ rfl rfl h3) | succ f4 =>
          rw [runLoop_step_empty f4 _ rfl rfl h3, ho3] at hok
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
          rw [stepOne_op0_unbounded _ rfl rfl] at hok
          cases f4 with | zero => exact absurd hok (needF0 _ rfl rfl h4) | succ f5 =>
          rw [runLoop_step_empty f5 _ rfl rfl h4, ho4] at hok
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, ↓reduceIte] at hok
          have hEmpty0 : ByteArray.empty = encodeScriptNum (Int.ofNat 0) := rfl
          rw [hEmpty0] at hok
          obtain ⟨hAllPin, ⟨fa, hokA⟩⟩ := whirR_loop_general N p0 codeLen codeHash ops 0 (by omega) initSt tx 0 f5 hpre hok
          obtain ⟨h14, ho14⟩ := hpre 14 (by decide)
          obtain ⟨h15, ho15⟩ := hpre 15 (by decide)
          obtain ⟨h16, ho16⟩ := hpre 16 (by decide)
          obtain ⟨h17, ho17⟩ := hpre 17 (by decide)
          obtain ⟨h18, ho18⟩ := hpre 18 (by decide)
          obtain ⟨h19, ho19⟩ := hpre 19 (by decide)
          obtain ⟨h20, ho20⟩ := hpre 20 (by decide)
          obtain ⟨h21, ho21⟩ := hpre 21 (by decide)
          obtain ⟨h22, ho22⟩ := hpre 22 (by decide)
          obtain ⟨h23, ho23⟩ := hpre 23 (by decide)
          obtain ⟨h24, ho24⟩ := hpre 24 (by decide)
          obtain ⟨h25, ho25⟩ := hpre 25 (by decide)
          obtain ⟨h26, ho26⟩ := hpre 26 (by decide)
          obtain ⟨h27, ho27⟩ := hpre 27 (by decide)
          obtain ⟨h28, ho28⟩ := hpre 28 (by decide)
          cases fa with | zero => exact absurd hokA (needF0 _ rfl rfl h14) | succ g1 =>
          rw [runLoop_step_empty g1 _ rfl rfl h14, ho14] at hokA
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
          rw [step_drop _ _ _ rfl rfl] at hokA
          cases g1 with | zero => exact absurd hokA (needF0 _ rfl rfl h15) | succ g2 =>
          rw [runLoop_step_empty g2 _ rfl rfl h15, ho15] at hokA
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
          rw [step_smallInt _ 1 rfl] at hokA
          cases g2 with | zero => exact absurd hokA (needF0 _ rfl rfl h16) | succ g3 =>
          rw [runLoop_step_empty g3 _ rfl rfl h16, ho16] at hokA
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hokA
          have h1lt : 1 < tx.inputs.size := by omega
          have h1n : ¬ (Int.ofNat 1 < 0) := by decide
          have h1t : (Int.ofNat 1).toNat = 1 := rfl
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'h1lt) := Array.getElem?_eq_getElem h1lt
          simp only [h1n, ↓reduceIte, h1t, hIn1] at hokA
          rw [pushChecked_unbounded _ rfl] at hokA
          let u1 := (tx.inputs[1]'h1lt).unlockingBytecode
          cases g3 with | zero => exact absurd hokA (needF0 _ rfl rfl h17) | succ g4 =>
          rw [runLoop_step_empty g4 _ rfl rfl h17, ho17] at hokA
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp] at hokA
          rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hokA
          cases g4 with | zero => exact absurd hokA (needF0 _ rfl rfl h18) | succ g5 =>
          rw [runLoop_step_empty g5 _ rfl rfl h18, ho18] at hokA
          simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hokA
          have hp0neg : ¬ (Int.ofNat p0.size < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
          have hp0toNat : (Int.ofNat p0.size).toNat = p0.size := rfl
          simp only [hp0neg, hp0toNat, decide_false, Bool.false_or] at hokA
          by_cases hp0gt : p0.size > (tx.inputs[1]'h1lt).unlockingBytecode.size
          · have hdt : decide (p0.size > (tx.inputs[1]'h1lt).unlockingBytecode.size) = true := decide_eq_true hp0gt
            simp only [hdt, ↓reduceIte, fail] at hokA
            rw [runLoop_error g5 _ .invalidSplitIndex rfl] at hokA; simp at hokA
          · have hp0le : p0.size ≤ (tx.inputs[1]'h1lt).unlockingBytecode.size := Nat.le_of_not_lt hp0gt
            have hdf : decide (p0.size > (tx.inputs[1]'h1lt).unlockingBytecode.size) = false := decide_eq_false hp0gt
            simp only [hdf, Bool.false_eq_true, ↓reduceIte] at hokA
            cases g5 with | zero => exact absurd hokA (needF0 _ rfl rfl h19) | succ g6 =>
            rw [runLoop_step_empty g6 _ rfl rfl h19, ho19] at hokA
            simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
            rw [step_swap _ _ _ _ rfl rfl] at hokA
            cases g6 with | zero => exact absurd hokA (needF0 _ rfl rfl h20) | succ g7 =>
            rw [runLoop_step_empty g7 _ rfl rfl h20, ho20] at hokA
            simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
            rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hokA
            cases g7 with | zero => exact absurd hokA (needF0 _ rfl rfl h21) | succ g8 =>
            rw [runLoop_step_empty g8 _ rfl rfl h21, ho21] at hokA
            simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokA
            cases heqp0 : (tx.inputs[1].unlockingBytecode.extract 0 p0.size == p0) with
            | false =>
              simp only [heqp0, Bool.false_eq_true, ↓reduceIte, fail] at hokA
              rw [runLoop_error g8 _ .failedVerify rfl] at hokA; simp at hokA
            | true =>
              simp only [heqp0, ↓reduceIte] at hokA
              have hp0Eq : u1.extract 0 p0.size = p0 := eq_of_beq heqp0
              cases g8 with | zero => exact absurd hokA (needF0 _ rfl rfl h22) | succ g9 =>
              rw [runLoop_step_empty g9 _ rfl rfl h22, ho22] at hokA
              simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp] at hokA
              rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hokA
              cases g9 with | zero => exact absurd hokA (needF0 _ rfl rfl h23) | succ g10 =>
              rw [runLoop_step_empty g10 _ rfl rfl h23, ho23] at hokA
              simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hokA
              have hclneg : ¬ (Int.ofNat codeLen < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
              have hcltoNat : (Int.ofNat codeLen).toNat = codeLen := rfl
              simp only [hclneg, hcltoNat, decide_false, Bool.false_or] at hokA
              have hremSz : (u1.extract p0.size u1.size).size = u1.size - p0.size := by
                rw [ba_size_extract u1 p0.size u1.size hp0le]; omega
              by_cases hclgt : codeLen > (tx.inputs[1].unlockingBytecode.extract p0.size tx.inputs[1].unlockingBytecode.size).size
              · simp only [decide_eq_true hclgt, ↓reduceIte, fail] at hokA
                rw [runLoop_error g10 _ .invalidSplitIndex rfl] at hokA; simp at hokA
              · have hclle : codeLen ≤ (u1.extract p0.size u1.size).size := Nat.le_of_not_lt hclgt
                simp only [decide_eq_false hclgt, Bool.false_eq_true, ↓reduceIte] at hokA
                cases g10 with | zero => exact absurd hokA (needF0 _ rfl rfl h24) | succ g11 =>
                rw [runLoop_step_empty g11 _ rfl rfl h24, ho24] at hokA
                simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
                rw [step_drop _ _ _ rfl rfl] at hokA
                cases g11 with | zero => exact absurd hokA (needF0 _ rfl rfl h25) | succ g12 =>
                rw [runLoop_step_empty g12 _ rfl rfl h25, ho25] at hokA
                simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
                rw [step_dup _ _ _ rfl rfl] at hokA
                cases g12 with | zero => exact absurd hokA (needF0 _ rfl rfl h26) | succ g13 =>
                rw [runLoop_step_empty g13 _ rfl rfl h26, ho26] at hokA
                simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
                rw [step_sha256 _ _ _ rfl rfl] at hokA
                cases g13 with | zero => exact absurd hokA (needF0 _ rfl rfl h27) | succ g14 =>
                rw [runLoop_step_empty g14 _ rfl rfl h27, ho27] at hokA
                simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hokA
                rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hokA
                cases g14 with | zero => exact absurd hokA (needF0 _ rfl rfl h28) | succ g15 =>
                rw [runLoop_step_empty g15 _ rfl rfl h28, ho28] at hokA
                simp only [whirRAuthPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokA
                cases heqH : (Sha256.sha256 ((tx.inputs[1].unlockingBytecode.extract p0.size tx.inputs[1].unlockingBytecode.size).extract 0 codeLen) == codeHash) with
                | false =>
                  simp only [heqH, Bool.false_eq_true, ↓reduceIte, fail] at hokA
                  rw [runLoop_error g15 _ .failedVerify rfl] at hokA; simp at hokA
                | true =>
                  have hHashEq : Sha256.sha256 ((u1.extract p0.size u1.size).extract 0 codeLen) = codeHash := eq_of_beq heqH
                  have hBlobSz : ((u1.extract p0.size u1.size).extract 0 codeLen).size = codeLen := by
                    rw [ba_size_extract _ 0 codeLen (Nat.zero_le _)]; omega
                  refine ⟨hLenN, by omega, fun k hk => hAllPin k (Nat.zero_le k) hk, fun k hk => hAllAcc k (by omega),
                          ⟨h1lt, by dsimp only [u1] at hremSz hclle hp0le; omega, hp0Eq, hBlobSz, hHashEq⟩⟩

/-- **Corollary 3b (`whir_v2_6input_covenant_and_code_auth` — `whir-m1-v2`, `N = 6`):** -/
theorem whir_v2_6input_covenant_and_code_auth
    (p0 : ByteArray) (codeLen : Nat) (codeHash : ByteArray)
    (suffix : Array Opcode) (tx : Tx) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hNotP2SH : ∀ u, tx.sourceOutputs[0]? = some u → isP2SH32 u.lockingBytecode = none)
    (hInput0Lock : ∀ u, tx.sourceOutputs[0]? = some u →
      decodeBytecode u.lockingBytecode = some (whirRAuthPrefix 6 p0 codeLen codeHash ++ suffix))
    (hAcc : AcceptsTx tx VmConfig.unbounded fuel) :
    let L := encodeBytecode (whirRAuthPrefix 6 p0 codeLen codeHash ++ suffix)
    tx.inputs.size = 6 ∧ tx.sourceOutputs.size = 6 ∧
    (∀ k < 6, ∃ hlt : k < tx.sourceOutputs.size, (tx.sourceOutputs[k]'hlt).lockingBytecode = L) ∧
    (∀ k < 6, InputAccepts tx k VmConfig.unbounded fuel) ∧
    (∃ (h1 : 1 < tx.inputs.size),
      let u1 := (tx.inputs[1]'h1).unlockingBytecode
      let blob1 := (u1.extract p0.size u1.size).extract 0 codeLen
      p0.size + codeLen ≤ u1.size ∧ u1.extract 0 p0.size = p0 ∧
      blob1.size = codeLen ∧ Sha256.sha256 blob1 = codeHash) :=
  whir_N_input_covenant_pin_and_code_auth 6 (by decide) p0 codeLen codeHash suffix tx fuel h0pos hNotP2SH hInput0Lock hAcc

/-- **Corollary 3c (`whir_d13_5input_covenant_and_code_auth` — `whir-m1-d13`, `N = 5`):** -/
theorem whir_d13_5input_covenant_and_code_auth
    (p0 : ByteArray) (codeLen : Nat) (codeHash : ByteArray)
    (suffix : Array Opcode) (tx : Tx) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hNotP2SH : ∀ u, tx.sourceOutputs[0]? = some u → isP2SH32 u.lockingBytecode = none)
    (hInput0Lock : ∀ u, tx.sourceOutputs[0]? = some u →
      decodeBytecode u.lockingBytecode = some (whirRAuthPrefix 5 p0 codeLen codeHash ++ suffix))
    (hAcc : AcceptsTx tx VmConfig.unbounded fuel) :
    let L := encodeBytecode (whirRAuthPrefix 5 p0 codeLen codeHash ++ suffix)
    tx.inputs.size = 5 ∧ tx.sourceOutputs.size = 5 ∧
    (∀ k < 5, ∃ hlt : k < tx.sourceOutputs.size, (tx.sourceOutputs[k]'hlt).lockingBytecode = L) ∧
    (∀ k < 5, InputAccepts tx k VmConfig.unbounded fuel) ∧
    (∃ (h1 : 1 < tx.inputs.size),
      let u1 := (tx.inputs[1]'h1).unlockingBytecode
      let blob1 := (u1.extract p0.size u1.size).extract 0 codeLen
      p0.size + codeLen ≤ u1.size ∧ u1.extract 0 p0.size = p0 ∧
      blob1.size = codeLen ∧ Sha256.sha256 blob1 = codeHash) :=
  whir_N_input_covenant_pin_and_code_auth 5 (by decide) p0 codeLen codeHash suffix tx fuel h0pos hNotP2SH hInput0Lock hAcc

/-! ## Section 4: Merkle Path Soundness & `SQZ_F` / `SQZ_EF` Canonicality -/

/-- Pure mathematical SHA-256 Merkle parent function:
    `idx % 2 == 0` → `SHA256(node || sib)`, else `SHA256(sib || node)`. -/
def merkleParent (idx : Nat) (node sib : ByteArray) : ByteArray :=
  if idx % 2 == 0 then Sha256.sha256 (node ++ sib)
  else Sha256.sha256 (sib ++ node)

/-- Pure mathematical SHA-256 Merkle authentication path evaluation from `leafHash` along `sibs`. -/
def merkleEvalPath : Nat → ByteArray → List ByteArray → ByteArray
  | _, node, [] => node
  | idx, node, sib :: rest => merkleEvalPath (idx / 2) (merkleParent idx node sib) rest

/-- Split a `32 * h`-byte sibling blob into `h` 32-byte sibling chunks. -/
def splitSiblings : Nat → ByteArray → List ByteArray
  | 0, _ => []
  | h + 1, bs => bs.extract 0 32 :: splitSiblings h (bs.extract 32 bs.size)

theorem splitSiblings_length (h : Nat) (bs : ByteArray) :
    (splitSiblings h bs).length = h := by
  induction h generalizing bs with
  | zero => rfl
  | succ m ih => simp [splitSiblings, ih]

/-- Exact CashVM single Merkle step bytecode (matching `onchain-v3/lib/kernels.mjs` line 311):
    Stack in (top first): `[sib, node, idx, ...]` → `[merkleParent idx node sib, idx / 2, ...]`. -/
def merkleStepOps : Array Opcode :=
  #[ .opSmallInt 2, .opPick, .opSmallInt 2, .opMod,
     .opIf, .opSwap, .opEndIf,
     .opCat, .opSha256,
     .opSwap, .opSmallInt 1, .opRShiftNum, .opSwap ]

theorem stepOne_rshift1_unbounded (st : VmState) (n : Nat) (rest : List ByteArray)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : executionIsActive st.controlStack = true)
    (hst : st.stack = encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (Int.ofNat n) :: rest) :
    stepOne st .opRShiftNum =
      { st with stack := encodeScriptNum (Int.ofNat (n / 2)) :: rest, ip := st.ip + 1 } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hcfg hc hst; subst hcfg hst
  unfold stepOne stepActive
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode]
  have h1n : ¬ (Int.ofNat 1 < 0) := by decide
  have h1t : (Int.ofNat 1).toNat = 1 := rfl
  simp only [h1n, ↓reduceIte, h1t]
  cases n with
  | zero =>
    have h00 : (Int.ofNat 0 == 0) = true := rfl
    simp only [h00, ↓reduceIte]; rfl
  | succ m =>
    have hne0 : (Int.ofNat (m + 1) == 0) = false := by
      apply beq_false_of_ne; intro h; cases h
    have hlen : (encodeScriptNum (Int.ofNat (m + 1))).size ≥ 1 := by
      unfold encodeScriptNum encodeScriptNumBytes
      have hneL := encodeNatLE_ne_nil (Nat.succ_ne_zero m)
      have hneA : attachSign false (encodeNatLE (m + 1)) ≠ [] := by
        cases hL : encodeNatLE (m + 1) with
        | nil => exact absurd hL hneL
        | cons b t =>
          cases t with
          | nil => simp only [attachSign]; split <;> simp
          | cons _ _ => simp [attachSign]
      cases hA : attachSign false (encodeNatLE (m + 1)) with
      | nil => exact absurd hA hneA
      | cons _ _ => simp [ByteArray.size, hA]
    have hnotgt : ¬ (1 > (encodeScriptNum (Int.ofNat (m + 1))).size * 8) := by omega
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hnotgt]
    have henc : encodeNumChecked VmConfig.unbounded (Int.fdiv (Int.ofNat (m + 1)) (Int.ofNat (2 ^ 1)))
        VmConfig.unbounded.maxStackItemLength = .ok (encodeScriptNum (Int.ofNat ((m + 1) / 2))) :=
      encodeNumChecked_unbounded _
    rw [henc]

private theorem runLoop_step_cond (fuel : Nat) (st : VmState) (b : Bool) (cRest : List ControlEntry)
    (he : st.error = none) (hc : st.controlStack = .cond b :: cRest) (hip : st.ip < st.ops.size) :
    runLoop (fuel + 1) st = runLoop fuel (stepOne st (st.ops[st.ip]'hip)) := by
  have hunw : unwindFrames st (st.controlStack.length + 1) = st := by
    rw [hc]; unfold unwindFrames; simp [hc]
  rw [runLoop.eq_def, he, hunw]; simp [hip]

/-- **Theorem 4a (`merkle_step_sound`):**
    For **ALL** `idx : Nat` and **ALL** `node sib : ByteArray`, executing `merkleStepOps`
    on `sib :: node :: encodeScriptNum idx :: rest` terminates cleanly with
    `merkleParent idx node sib :: encodeScriptNum (idx / 2) :: rest`! -/
theorem merkle_step_sound (idx : Nat) (node sib : ByteArray)
    (rest : List ByteArray) (tx : Tx) (inputIdx : Nat) (fuel : Nat) (hfuel : fuel ≥ 13) :
    let st := evalOps merkleStepOps (sib :: node :: encodeScriptNum (Int.ofNat idx) :: rest) tx inputIdx VmConfig.unbounded fuel
    st.error = none ∧
    st.stack = merkleParent idx node sib :: encodeScriptNum (Int.ofNat (idx / 2)) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 13 := ⟨fuel - 13, by omega⟩
  have h2ne : (Int.ofNat 2) ≠ 0 := by decide
  have htmod : Int.tmod (Int.ofNat idx) (Int.ofNat 2) = Int.ofNat (idx % 2) := rfl
  unfold evalOps merkleStepOps
  -- 0..3: 2 PICK 2 MOD
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [step_smallInt _ 2 rfl]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_pick _ 2 _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 2 rfl]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_mod _ _ _ _ rfl rfl rfl h2ne, htmod]
  -- 4: OP_IF
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, executionIsActive, ↓reduceIte]
  have hmod01 : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
  rcases hmod01 with h0 | h1
  · rw [h0, show toBool (encodeScriptNum (Int.ofNat 0)) = false from toBool_zero_false]
    rw [runLoop_step_cond (k + 7) _ false [] rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, executionIsActive, Bool.not_false, ↓reduceIte]
    rw [runLoop_step_cond (k + 6) _ false [] rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne]
    rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_cat _ _ _ _ rfl rfl rfl]
    rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_sha256 _ _ _ rfl rfl]
    rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_swap _ _ _ _ rfl rfl]
    rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_smallInt _ 1 rfl]
    rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [stepOne_rshift1_unbounded _ idx _ rfl rfl rfl]
    rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_swap _ _ _ _ rfl rfl]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    simp [merkleParent, h0]
  · rw [h1, show toBool (encodeScriptNum (Int.ofNat 1)) = true from toBool_one_true]
    rw [runLoop_step_cond (k + 7) _ true [] rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_swap _ _ _ _ rfl rfl]
    rw [runLoop_step_cond (k + 6) _ true [] rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne]
    rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_cat _ _ _ _ rfl rfl rfl]
    rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_sha256 _ _ _ rfl rfl]
    rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_swap _ _ _ _ rfl rfl]
    rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_smallInt _ 1 rfl]
    rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [stepOne_rshift1_unbounded _ idx _ rfl rfl rfl]
    rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [step_swap _ _ _ _ rfl rfl]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    simp [merkleParent, h1]

/-- Complete `OP_BEGIN .. OP_UNTIL` CashVM SHA-256 Merkle authentication path verifier!
    Stack in (top first): `[sibsBlob, leafHash, idx, root, ...]` (with `sibsBlob.size = 32 * h`, `h ≥ 1`). -/
def merkleChainVerifyOps : Array Opcode :=
  #[ .opBegin,
       pushIntOp 32, .opSplit, .opToAltStack,
       .opSmallInt 2, .opPick, .opSmallInt 2, .opMod,
       .opIf, .opSwap, .opEndIf,
       .opCat, .opSha256,
       .opSwap, .opSmallInt 1, .opRShiftNum, .opSwap,
       .opFromAltStack, .opSize, .opNot,
     .opUntil,
     .opDrop, .opNip, .opEqualVerify ]

/-- Single loop-body step of `merkleChainVerifyOps`: consumes 32 bytes from `sibsBlob` and advances `(idx, node)`. -/
private theorem merkle_chain_one_iter (idx : Nat) (node sibsBlob root : ByteArray) (h32 : 32 ≤ sibsBlob.size)
    (rest : List ByteArray) (tx : Tx) (inputIdx : Nat) (fuel : Nat)
    (hok : (runLoop fuel {
        ops := merkleChainVerifyOps, ip := 1, codeSep := 0,
        stack := sibsBlob :: node :: encodeScriptNum (Int.ofNat idx) :: root :: rest,
        altStack := [], controlStack := [.loop 0 false],
        fnTable := [], tx := tx, inputIndex := inputIdx,
        cfg := VmConfig.unbounded, error := none }).error = none) :
    let sib := sibsBlob.extract 0 32
    let rem := sibsBlob.extract 32 sibsBlob.size
    let parent := merkleParent idx node sib
    ∃ f_after,
      (if rem.size = 0 then
        (runLoop f_after {
          ops := merkleChainVerifyOps, ip := 21, codeSep := 0,
          stack := rem :: parent :: encodeScriptNum (Int.ofNat (idx / 2)) :: root :: rest,
          altStack := [], controlStack := [],
          fnTable := [], tx := tx, inputIndex := inputIdx,
          cfg := VmConfig.unbounded, error := none }).error = none
      else
        (runLoop f_after {
          ops := merkleChainVerifyOps, ip := 1, codeSep := 0,
          stack := rem :: parent :: encodeScriptNum (Int.ofNat (idx / 2)) :: root :: rest,
          altStack := [], controlStack := [.loop 0 false],
          fnTable := [], tx := tx, inputIndex := inputIdx,
          cfg := VmConfig.unbounded, error := none }).error = none) := by
  have hunwL : ∀ st : VmState, st.controlStack = [.loop 0 false] → unwindFrames st (st.controlStack.length + 1) = st := by
    intro st hc; rw [hc]; unfold unwindFrames; simp [hc]
  have stepL : ∀ (f : Nat) (st : VmState) (he : st.error = none) (hc : st.controlStack = [.loop 0 false])
      (hip : st.ip < st.ops.size), runLoop (f + 1) st = runLoop f (stepOne st (st.ops[st.ip]'hip)) := by
    intro f st he hc hip; rw [runLoop.eq_def, he, hunwL st hc]; simp [hip]
  have needFL : ∀ (st : VmState) (he : st.error = none) (hc : st.controlStack = [.loop 0 false])
      (hip : st.ip < st.ops.size), (runLoop 0 st).error = none → False := by
    intro st he hc hip h'; rw [runLoop.eq_def, he, hunwL st hc] at h'; simp [hip, fail] at h'
  have hactL : executionIsActive [.loop 0 false] = true := rfl
  have h2ne : (Int.ofNat 2) ≠ 0 := by decide
  have htmod : Int.tmod (Int.ofNat idx) (Int.ofNat 2) = Int.ofNat (idx % 2) := rfl
  -- 1: pushIntOp 32
  cases fuel with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f1 =>
  rw [stepL f1 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp] at hok
  rw [stepOne_pushBytesOp_active _ rfl hactL] at hok
  -- 2: OP_SPLIT
  cases f1 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f2 =>
  rw [stepL f2 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_split _ 32 sibsBlob _ rfl hactL rfl h32] at hok
  -- 3..7: TOALTSTACK 2 PICK 2 MOD
  cases f2 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f3 =>
  rw [stepL f3 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_toAlt _ _ _ hactL rfl] at hok
  cases f3 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f4 =>
  rw [stepL f4 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_smallInt _ 2 hactL] at hok
  cases f4 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f5 =>
  rw [stepL f5 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_pick _ 2 _ _ rfl hactL rfl rfl] at hok
  cases f5 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f6 =>
  rw [stepL f6 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_smallInt _ 2 hactL] at hok
  cases f6 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f7 =>
  rw [stepL f7 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_mod _ _ _ _ rfl hactL rfl h2ne, htmod] at hok
  -- 8..12: IF SWAP ENDIF CAT SHA256
  cases f7 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f8 =>
  rw [stepL f8 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, hactL, ↓reduceIte] at hok
  let sib := sibsBlob.extract 0 32
  let rem := sibsBlob.extract 32 sibsBlob.size
  have hAfterIf : ∃ g0,
      (runLoop g0 {
        ops := merkleChainVerifyOps, ip := 13, codeSep := 0,
        stack := merkleParent idx node sib :: encodeScriptNum (Int.ofNat idx) :: root :: rest,
        altStack := [rem], controlStack := [.loop 0 false],
        fnTable := [], tx := tx, inputIndex := inputIdx,
        cfg := VmConfig.unbounded, error := none }).error = none := by
    have hmod01 : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
    rcases hmod01 with h0 | h1
    · rw [h0, show toBool (encodeScriptNum (Int.ofNat 0)) = false from toBool_zero_false] at hok
      have hunwCF : ∀ st : VmState, st.controlStack = [.cond false, .loop 0 false] → unwindFrames st (st.controlStack.length + 1) = st := by
        intro st hc; rw [hc]; unfold unwindFrames; simp [hc]
      cases f8 with | zero => exfalso; rw [runLoop.eq_def, hunwCF _ rfl] at hok; simp [merkleChainVerifyOps, fail] at hok | succ f9 =>
      rw [runLoop_step_cond f9 _ false [.loop 0 false] rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, executionIsActive, Bool.not_false, ↓reduceIte] at hok
      cases f9 with | zero => exfalso; rw [runLoop.eq_def, hunwCF _ rfl] at hok; simp [merkleChainVerifyOps, fail] at hok | succ f10 =>
      rw [runLoop_step_cond f10 _ false [.loop 0 false] rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne] at hok
      cases f10 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f11 =>
      rw [stepL f11 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_cat _ _ _ _ rfl hactL rfl] at hok
      cases f11 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f12 =>
      rw [stepL f12 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_sha256 _ _ _ hactL rfl] at hok
      exact ⟨f12, by simpa [merkleParent, h0] using hok⟩
    · rw [h1, show toBool (encodeScriptNum (Int.ofNat 1)) = true from toBool_one_true] at hok
      have hunwCT : ∀ st : VmState, st.controlStack = [.cond true, .loop 0 false] → unwindFrames st (st.controlStack.length + 1) = st := by
        intro st hc; rw [hc]; unfold unwindFrames; simp [hc]
      cases f8 with | zero => exfalso; rw [runLoop.eq_def, hunwCT _ rfl] at hok; simp [merkleChainVerifyOps, fail] at hok | succ f9 =>
      rw [runLoop_step_cond f9 _ true [.loop 0 false] rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_swap _ _ _ _ rfl rfl] at hok
      cases f9 with | zero => exfalso; rw [runLoop.eq_def, hunwCT _ rfl] at hok; simp [merkleChainVerifyOps, fail] at hok | succ f10 =>
      rw [runLoop_step_cond f10 _ true [.loop 0 false] rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne] at hok
      cases f10 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f11 =>
      rw [stepL f11 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_cat _ _ _ _ rfl hactL rfl] at hok
      cases f11 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ f12 =>
      rw [stepL f12 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
      simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
      rw [step_sha256 _ _ _ hactL rfl] at hok
      exact ⟨f12, by simpa [merkleParent, h1] using hok⟩
  obtain ⟨g0, hok⟩ := hAfterIf
  -- 13..20: SWAP 1 RSHIFTNUM SWAP FROMALTSTACK SIZE NOT UNTIL
  cases g0 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g1 =>
  rw [stepL g1 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_swap _ _ _ _ hactL rfl] at hok
  cases g1 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g2 =>
  rw [stepL g2 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_smallInt _ 1 hactL] at hok
  cases g2 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g3 =>
  rw [stepL g3 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [stepOne_rshift1_unbounded _ idx _ rfl hactL rfl] at hok
  cases g3 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g4 =>
  rw [stepL g4 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_swap _ _ _ _ hactL rfl] at hok
  cases g4 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g5 =>
  rw [stepL g5 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_fromAlt _ _ _ hactL rfl] at hok
  cases g5 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g6 =>
  rw [stepL g6 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
  rw [step_size _ _ _ hactL rfl] at hok
  cases g6 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g7 =>
  rw [stepL g7 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    stepOne, stepActive, hactL, Bool.not_true, Bool.false_eq_true, ↓reduceIte, unaryNumOp,
    decodeNum_unbounded_encode, encodeNumChecked_unbounded] at hok
  cases g7 with | zero => exact absurd hok (needFL _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g8 =>
  rw [stepL g8 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
  simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    stepOne, hactL, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hrem0 : (sibsBlob.extract 32 sibsBlob.size).size = 0
  · have hbe : (Int.ofNat (sibsBlob.extract 32 sibsBlob.size).size == 0) = true := by
      rw [hrem0]; rfl
    rw [hbe] at hok
    simp only [↓reduceIte, toBool_one_true] at hok
    exact ⟨g8, by simp only [rem, hrem0, ↓reduceIte]; exact hok⟩
  · have hbe : (Int.ofNat (sibsBlob.extract 32 sibsBlob.size).size == 0) = false := by
      apply beq_false_of_ne; intro h; exact hrem0 (Int.ofNat.inj h)
    rw [hbe] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, toBool_zero_false] at hok
    exact ⟨g8, by simp only [rem, hrem0, ↓reduceIte]; exact hok⟩

private theorem merkle_chain_loop_sound (h : Nat) (idx : Nat) (node sibsBlob root : ByteArray)
    (hsibs : sibsBlob.size = 32 * (h + 1)) (rest : List ByteArray) (tx : Tx) (inputIdx : Nat) (fuel : Nat)
    (hok : (runLoop fuel {
        ops := merkleChainVerifyOps, ip := 1, codeSep := 0,
        stack := sibsBlob :: node :: encodeScriptNum (Int.ofNat idx) :: root :: rest,
        altStack := [], controlStack := [.loop 0 false],
        fnTable := [], tx := tx, inputIndex := inputIdx,
        cfg := VmConfig.unbounded, error := none }).error = none) :
    merkleEvalPath idx node (splitSiblings (h + 1) sibsBlob) = root := by
  induction h generalizing idx node sibsBlob fuel with
  | zero =>
    have h32 : 32 ≤ sibsBlob.size := by omega
    obtain ⟨g, hstep⟩ := merkle_chain_one_iter idx node sibsBlob root h32 rest tx inputIdx fuel hok
    have hrem0 : (sibsBlob.extract 32 sibsBlob.size).size = 0 := by
      rw [ba_size_extract sibsBlob 32 sibsBlob.size h32]; omega
    simp only [hrem0, ↓reduceIte] at hstep
    have needF0 : ∀ (st : VmState), st.error = none → st.controlStack = [] → st.ip < st.ops.size →
        (runLoop 0 st).error = none → False := by
      intro st he hc hip h'; rw [runLoop.eq_def, he, unwindFrames_empty st hc] at h'; simp [hip, fail] at h'
    cases g with | zero => exact absurd hstep (needF0 _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g1 =>
    rw [runLoop_step_empty g1 _ rfl rfl (by simp [merkleChainVerifyOps])] at hstep
    simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hstep
    rw [step_drop _ _ _ rfl rfl] at hstep
    cases g1 with | zero => exact absurd hstep (needF0 _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g2 =>
    rw [runLoop_step_empty g2 _ rfl rfl (by simp [merkleChainVerifyOps])] at hstep
    simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hstep
    rw [step_nip _ _ _ _ rfl rfl] at hstep
    cases g2 with | zero => exact absurd hstep (needF0 _ rfl rfl (by simp [merkleChainVerifyOps])) | succ g3 =>
    rw [runLoop_step_empty g3 _ rfl rfl (by simp [merkleChainVerifyOps])] at hstep
    simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
      stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases heqR : (root == merkleParent idx node (sibsBlob.extract 0 32)) with
    | false =>
      simp only [heqR, Bool.false_eq_true, ↓reduceIte, fail] at hstep
      rw [runLoop_error g3 _ .failedVerify rfl] at hstep; simp at hstep
    | true =>
      have hEq : root = merkleParent idx node (sibsBlob.extract 0 32) := eq_of_beq heqR
      simp only [splitSiblings, merkleEvalPath]
      exact hEq.symm
  | succ m ih =>
    have h32 : 32 ≤ sibsBlob.size := by omega
    obtain ⟨g, hstep⟩ := merkle_chain_one_iter idx node sibsBlob root h32 rest tx inputIdx fuel hok
    have hremSz : (sibsBlob.extract 32 sibsBlob.size).size = 32 * (m + 1) := by
      rw [ba_size_extract sibsBlob 32 sibsBlob.size h32]; omega
    have hremNe : (sibsBlob.extract 32 sibsBlob.size).size ≠ 0 := by omega
    simp only [hremNe, ↓reduceIte] at hstep
    simp only [splitSiblings, merkleEvalPath]
    exact ih (idx / 2) (merkleParent idx node (sibsBlob.extract 0 32)) (sibsBlob.extract 32 sibsBlob.size) hremSz g hstep

/-- **Theorem 4b (`merkle_chain_sound` — Inductive `h`-Step CashVM Merkle Path Soundness):**
    For **ALL** heights `h ≥ 1`, **ALL** indices `idx`, **ALL** `leafHash root sibsBlob` with
    `sibsBlob.size = 32 * h`, if `evalOps merkleChainVerifyOps` terminates without error, then
    there exists a valid `h`-step SHA-256 Merkle authentication path `sibs` (`sibs.length = h`)
    such that **`merkleEvalPath idx leafHash sibs = root`**! -/
theorem merkle_chain_sound (h : Nat) (hh : 1 ≤ h) (idx : Nat) (leafHash sibsBlob root : ByteArray)
    (hsibs : sibsBlob.size = 32 * h) (rest : List ByteArray) (tx : Tx) (inputIdx : Nat) (fuel : Nat)
    (hok : (evalOps merkleChainVerifyOps
      (sibsBlob :: leafHash :: encodeScriptNum (Int.ofNat idx) :: root :: rest)
      tx inputIdx VmConfig.unbounded fuel).error = none) :
    ∃ sibs : List ByteArray, sibs.length = h ∧ merkleEvalPath idx leafHash sibs = root := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  unfold evalOps at hok
  cases fuel with
  | zero =>
    exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [merkleChainVerifyOps, fail] at hok
  | succ f1 =>
    rw [runLoop_step_empty f1 _ rfl rfl (by simp [merkleChainVerifyOps])] at hok
    simp only [merkleChainVerifyOps, List.getElem_toArray, List.getElem_cons_zero, stepOne, executionIsActive, ↓reduceIte] at hok
    exact ⟨splitSiblings (m + 1) sibsBlob, splitSiblings_length (m + 1) sibsBlob,
           merkle_chain_loop_sound m idx leafHash sibsBlob root hsibs rest tx inputIdx f1 hok⟩

-- --- `SQZ_F` & `SQZ_EF` Rejection-Sampling Canonicality ---

/-- Single-lane `SQZ_F` squeeze-and-check kernel:
    `0x01 CAT SHA256 DUP 8 SPLIT DROP 0x00 CAT BIN2NUM DUP <P> LESSTHAN`. -/
def sqzFStepOps : Array Opcode :=
  #[ pushBytesOp oneByte, .opCat, .opSha256, .opDup,
     .opSmallInt 8, .opSplit, .opDrop,
     pushBytesOp zeroByte, .opCat, .opBin2Num,
     .opDup, pushIntOp pGoldilocks, .opLessThan ]

/-- **Theorem 4c (`sqz_f_step_canonical`):**
    Executing `sqzFStepOps` on any transcript state `st` computes `st' = SHA256(st || 0x01)` and
    its unsigned 64-bit little-endian lane `c = decodeNatLE (st'.extract 0 8)`, returning a
    boolean flag `ok` such that `ok = true ↔ (0 ≤ c ∧ c < pGoldilocks)`! -/
theorem sqz_f_step_canonical (st : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (fuel : Nat) (hfuel : fuel ≥ 13) :
    let st' := Sha256.sha256 (st ++ oneByte)
    let c := decodeNatLE (st'.extract 0 8).data.toList
    let res := evalOps sqzFStepOps (st :: rest) tx idx VmConfig.unbounded fuel
    res.error = none ∧
    res.stack = encodeBool (decide (Int.ofNat c < pGoldilocks)) ::
                encodeScriptNum (Int.ofNat c) :: st' :: rest ∧
    (toBool (encodeBool (decide (Int.ofNat c < pGoldilocks))) = true ↔
      (0 ≤ Int.ofNat c ∧ Int.ofNat c < pGoldilocks)) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 13 := ⟨fuel - 13, by omega⟩
  have hsha32 : (Sha256.sha256 (st ++ oneByte)).size = 32 := sha256_size _
  unfold evalOps sqzFStepOps
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sha256 _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_dup _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 8 _ _ rfl rfl rfl (by omega)]
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_drop _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_dup _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_lt _ _ _ _ rfl rfl rfl]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  refine ⟨rfl, rfl, ?_⟩
  rw [toBool_encodeBool, decide_eq_true_iff]
  exact ⟨fun h => ⟨Int.ofNat_nonneg _, h⟩, fun h => h.2⟩

/-- Exact 3-lane `SQZ_EF` squeeze-and-check body (`onchain-v3/lib/kernels.mjs` lines 224–229):
    squeezes `(c0, c1, c2)` from `SHA256(st || 0x01)` and pushes `max(c0, c1, c2) < P`! -/
def sqzEfStepOps : Array Opcode :=
  #[ pushBytesOp oneByte, .opCat, .opSha256, .opDup,
     .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opToAltStack,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opToAltStack,
     pushBytesOp zeroByte, .opCat, .opBin2Num, .opFromAltStack, .opFromAltStack,
     .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, pushIntOp pGoldilocks, .opLessThan ]

/-- **Theorem 4d (`sqz_ef_step_canonical`):**
    Executing `sqzEfStepOps` on ANY transcript state `st` computes `st' = SHA256(st || 0x01)`
    and all three 64-bit little-endian lanes `(c0, c1, c2)`, returning acceptance flag `ok`
    such that **`ok = true ↔ (c0 < P ∧ c1 < P ∧ c2 < P)`** (exact bias-free rejection test!). -/
theorem sqz_ef_step_canonical (st : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat)
    (fuel : Nat) (hfuel : fuel ≥ 31) :
    let st' := Sha256.sha256 (st ++ oneByte)
    let c0 := decodeNatLE (st'.extract 0 8).data.toList
    let c1 := decodeNatLE (st'.extract 8 16).data.toList
    let c2 := decodeNatLE (st'.extract 16 24).data.toList
    let res := evalOps sqzEfStepOps (st :: rest) tx idx VmConfig.unbounded fuel
    res.error = none ∧ res.altStack = [] ∧
    ∃ ok : Bool,
      res.stack = encodeBool ok :: encodeScriptNum (Int.ofNat c2) ::
                  encodeScriptNum (Int.ofNat c1) :: encodeScriptNum (Int.ofNat c0) :: st' :: rest ∧
      (ok = true ↔ (Int.ofNat c0 < pGoldilocks ∧ Int.ofNat c1 < pGoldilocks ∧ Int.ofNat c2 < pGoldilocks)) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 31 := ⟨fuel - 31, by omega⟩
  let st' := Sha256.sha256 (st ++ oneByte)
  have hsha32 : st'.size = 32 := sha256_size _
  have hs1 : (st'.extract 8 32).size = 24 := by rw [ba_size_extract st' 8 32 (by decide), hsha32]; decide
  have hs2 : ((st'.extract 8 32).extract 8 24).size = 16 := by rw [ba_size_extract _ 8 24 (by decide), hs1]; decide
  have he1 : (st'.extract 8 32).extract 0 8 = st'.extract 8 16 := by
    simpa using ba_extract_extract st' 8 32 0 8 (by decide) (by decide)
  have he2 : (st'.extract 8 32).extract 8 24 = st'.extract 16 32 := by
    simpa using ba_extract_extract st' 8 32 8 16 (by decide) (by decide)
  have he3 : (st'.extract 16 32).extract 0 8 = st'.extract 16 24 := by
    simpa using ba_extract_extract st' 16 32 0 8 (by decide) (by decide)
  unfold evalOps sqzEfStepOps
  rw [runLoop_step_empty (k + 30) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 29) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 28) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_sha256 _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 27) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_dup _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 26) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 25) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 8 st' _ rfl rfl rfl (by omega), hsha32]
  rw [runLoop_step_empty (k + 24) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 23) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_split _ 8 (st'.extract 8 32) _ rfl rfl rfl (by omega), hs1, he1, he2]
  rw [runLoop_step_empty (k + 22) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 8 rfl]
  rw [runLoop_step_empty (k + 21) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  have hs16 : (st'.extract 16 32).size = 16 := by rw [← he2]; exact hs2
  rw [step_split _ 8 (st'.extract 16 32) _ rfl rfl rfl (by omega), hs16, he3]
  rw [runLoop_step_empty (k + 20) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_drop _ _ _ rfl rfl]
  -- 11..14: 0x00 CAT BIN2NUM TOALTSTACK (c2)
  rw [runLoop_step_empty (k + 19) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 18) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 15..18: 0x00 CAT BIN2NUM TOALTSTACK (c1)
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_toAlt _ _ _ rfl rfl]
  -- 19..23: 0x00 CAT BIN2NUM FROMALTSTACK FROMALTSTACK (c0, then restore c1, c2)
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_cat _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_bin2num _ _ _ rfl rfl rfl, decodeScriptNum_append_zero]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_fromAlt _ _ _ rfl rfl]
  -- 24..30: 2DUP MAX 3 PICK MAX <P> LESSTHAN
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_2dup _ _ _ _ rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_max _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_smallInt _ 3 rfl]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_pick _ 3 _ _ rfl rfl rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_max _ _ _ _ rfl rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]; simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [step_lt _ _ _ _ rfl rfl rfl]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  let v0 : Int := Int.ofNat (decodeNatLE (st'.extract 0 8).data.toList)
  let v1 : Int := Int.ofNat (decodeNatLE (st'.extract 8 16).data.toList)
  let v2 : Int := Int.ofNat (decodeNatLE (st'.extract 16 24).data.toList)
  let m12 : Int := if v1 > v2 then v1 else v2
  let mAll : Int := if m12 > v0 then m12 else v0
  refine ⟨rfl, rfl, decide (mAll < pGoldilocks), rfl, ?_⟩
  rw [decide_eq_true_iff]
  dsimp only [mAll, m12, v0, v1, v2, st']
  split <;> split <;> omega

end CashVM.WhirLayer2
