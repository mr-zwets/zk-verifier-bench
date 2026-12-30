import CashVM.Plonky3D28CertDag
import CashVM.Plonky3D28CertFriDeepC

/-!
# Certified Plonky3 `d28-p2-1tx-cap5` Universal DAG Evaluator & Concrete 21-Chunk Closure

Eliminates the uninterpreted `P3DagChainRun` / `P3Fn1AirDagRun` existentials from
`Plonky3D28CertRoleCode.lean` (`fn[0]`, 16 concrete AIR DAG chunks) and
`Plonky3D28CertRoleHead.lean` (`fn[1]`, 5 concrete AIR DAG chunks):

1. Defines a pure mathematical typed DAG evaluator (`p3DagEvalList` / `p3DagEvalChunks`)
   over `List UInt8` instruction streams and canonical `P3EF3` stacks (`pushP3EF3List efStk baseRaw`).
2. Defines a pure decidable static checker & exact step-cost counter (`p3DagStaticCheckList` /
   `p3DagStaticCheckChunks`) over `List UInt8`, tracking `minDepth` so that the initial stack
   prefix is proven preserved verbatim (`efEnd = added ++ initEf`) and kernel `decide` runs in
   milliseconds with zero `ByteArray.copySlice` overhead.
3. Proves the universal soundness theorem `p3DagStreamRun_of_staticCheck` bridging ANY
   statically checked DAG bytecode stream directly into `P3DagStreamRun` (via `cert_p3_fn47`,
   `66`, `89`, `80`, `20`, `48`, `75`, `99`, `87`, `76`, `16`, `30`, `32`, `44`).
4. Discharges all 16 concrete `ROLE_CODE` (`fn[0]`) chunks (`p3Fn0DagCost = 29529`) and all
   5 concrete `ROLE_HEAD` (`fn[1]`) chunks (`p3Fn1DagCost = 10135`) by pure-kernel `decide`,
   yielding deterministic `P3EF3` evaluators `p3Fn0Air0Eval` / `p3Fn1Air1Eval`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## 1. Helper Lemmas for `pushP3EF3List`, `ByteArray.extract`, and `P3EF3` Bounds -/

/-- Extract push payload bytes from a decoded opcode. -/
def p3OpPushData : Opcode → ByteArray
  | .push _ b => b
  | _ => ByteArray.empty

theorem pushP3EF3List_length (efStk : List P3EF3) (base : List ByteArray) :
    (pushP3EF3List efStk base).length = 3 * efStk.length + base.length := by
  induction efStk with
  | nil => simp [pushP3EF3List]
  | cons a xs ih =>
    simp only [pushP3EF3List, pushP3EF3, List.length_cons, ih]
    omega

theorem pushP3EF3List_append_eq (xs ys : List P3EF3) (base : List ByteArray) :
    pushP3EF3List (xs ++ ys) base = pushP3EF3List xs (pushP3EF3List ys base) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, pushP3EF3List, pushP3EF3, ih]

theorem pushP3EF3List_get_ef3 (efStk : List P3EF3) (base : List ByteArray) (i : Nat)
    (hi : i < efStk.length) :
    (pushP3EF3List efStk base)[3 * i]? = some (encodeScriptNum (efStk[i]'hi).c2) ∧
    (pushP3EF3List efStk base)[3 * i + 1]? = some (encodeScriptNum (efStk[i]'hi).c1) ∧
    (pushP3EF3List efStk base)[3 * i + 2]? = some (encodeScriptNum (efStk[i]'hi).c0) := by
  induction efStk generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [pushP3EF3List, pushP3EF3]
    | succ j =>
      have hj : j < xs.length := by simp at hi; omega
      have hrec := ih j hj
      simp only [pushP3EF3List, pushP3EF3, Nat.mul_succ]
      exact hrec

theorem pushP3EF3List_get_base (efStk : List P3EF3) (base : List ByteArray) (j : Nat) :
    (pushP3EF3List efStk base)[3 * efStk.length + j]? = base[j]? := by
  induction efStk with
  | nil => simp [pushP3EF3List]
  | cons a xs ih =>
    simp only [pushP3EF3List, pushP3EF3, List.length_cons]
    rw [show 3 * (xs.length + 1) + j = (3 * xs.length + j) + 3 from by omega]
    exact ih

/-- Unpack `m` consecutive 24-byte `P3EF3` blocks (matching `p3UnpackU64Push bs (3*m)`). -/
def p3UnpackEF3List (bs : ByteArray) : Nat → List P3EF3 → List P3EF3
  | 0, acc => acc
  | m + 1, acc =>
    p3UnpackEF3List (bs.extract 24 bs.size) m (p3UnpackEF3At0 bs :: acc)

theorem p3UnpackEF3List_length (bs : ByteArray) (m : Nat) (acc : List P3EF3) :
    (p3UnpackEF3List bs m acc).length = m + acc.length := by
  induction m generalizing bs acc with
  | zero =>
    change acc.length = 0 + acc.length
    omega
  | succ m' ih =>
    change (p3UnpackEF3List (bs.extract 24 bs.size) m' (p3UnpackEF3At0 bs :: acc)).length = (m' + 1) + acc.length
    rw [ih (bs.extract 24 bs.size) (p3UnpackEF3At0 bs :: acc), List.length_cons]
    omega

/-- `p3BlocksCanon m bs` asserts that the first `m` 24-byte `P3EF3` blocks of `bs` are canonical. -/
def p3BlocksCanon : Nat → ByteArray → Prop
  | 0, _ => True
  | k + 1, bs => (p3UnpackEF3At0 bs).canonical ∧ p3BlocksCanon k (bs.extract 24 bs.size)

theorem p3UnpackEF3List_canon (bs : ByteArray) (m : Nat) (acc : List P3EF3)
    (hc : p3BlocksCanon m bs) (hacc : ∀ e ∈ acc, e.canonical) :
    ∀ e ∈ p3UnpackEF3List bs m acc, e.canonical := by
  induction m generalizing bs acc with
  | zero => exact hacc
  | succ m' ih =>
    rcases hc with ⟨h0, hrest⟩
    apply ih _ _ hrest
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact h0
    · exact hacc e he'

private theorem dag_ba_extract_extract (bs : ByteArray) (a b c d : Nat)
    (hab : a ≤ b) (hcd : c ≤ d) (hcd_le : d ≤ b - a) (_hb : b ≤ bs.size) :
    (bs.extract a b).extract c d = bs.extract (a + c) (a + d) := by
  apply ba_ext
  rw [ba_data_extract _ c d hcd, ba_data_extract bs a b hab, ba_data_extract bs (a + c) (a + d) (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

private theorem dag_ba_extract_tail (bs : ByteArray) (a b : Nat) (ha : a ≤ bs.size) (hb : a + b ≤ bs.size) :
    (bs.extract a bs.size).extract b (bs.extract a bs.size).size = bs.extract (a + b) bs.size := by
  have hsz : (bs.extract a bs.size).size = bs.size - a := by
    rw [ba_size_extract bs a bs.size ha]; omega
  rw [hsz]
  have h := dag_ba_extract_extract bs a bs.size b (bs.size - a) ha (by omega) (by omega) (Nat.le_refl _)
  simpa [show a + (bs.size - a) = bs.size from by omega] using h

private theorem p3UnpackU64Push_step3 (bs : ByteArray) (k : Nat) (acc : List ByteArray) (h24 : 24 ≤ bs.size) :
    p3UnpackU64Push bs (k + 3) acc =
      p3UnpackU64Push (bs.extract 24 bs.size) k (pushP3EF3 (p3UnpackEF3At0 bs) acc) := by
  have h8 : 8 ≤ bs.size := by omega
  have h16 : 16 ≤ bs.size := by omega
  have hb0Sz : (bs.extract 0 24).size = 24 := by rw [ba_size_extract bs 0 24 (by decide)]; omega
  have hb1Sz : ((bs.extract 0 24).extract 8 (bs.extract 0 24).size).size = 16 := by
    rw [hb0Sz, ba_size_extract _ 8 24 (by decide), hb0Sz]; decide
  have hc0 : bs.extract 0 8 = (bs.extract 0 24).extract 0 8 := by
    have h := dag_ba_extract_extract bs 0 24 0 8 (by decide) (by decide) (by decide) h24
    simpa using h.symm
  have ht1 : (bs.extract 0 24).extract 8 (bs.extract 0 24).size = bs.extract 8 24 := by
    rw [hb0Sz]; simpa using dag_ba_extract_extract bs 0 24 8 24 (by decide) (by decide) (by decide) h24
  have hc1 : (bs.extract 8 bs.size).extract 0 8 = ((bs.extract 0 24).extract 8 (bs.extract 0 24).size).extract 0 8 := by
    rw [ht1]
    have hA := dag_ba_extract_extract bs 8 bs.size 0 8 h8 (by decide) (by omega) (Nat.le_refl _)
    have hB := dag_ba_extract_extract bs 8 24 0 8 (by decide) (by decide) (by decide) h24
    exact hA.trans hB.symm
  have ht2 : ((bs.extract 0 24).extract 8 (bs.extract 0 24).size).extract 8
      ((bs.extract 0 24).extract 8 (bs.extract 0 24).size).size = bs.extract 16 24 := by
    rw [hb1Sz, ht1]
    simpa using dag_ba_extract_extract bs 8 24 8 16 (by decide) (by decide) (by decide) h24
  have hc2 : ((bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size).extract 0 8 =
      (((bs.extract 0 24).extract 8 (bs.extract 0 24).size).extract 8
        ((bs.extract 0 24).extract 8 (bs.extract 0 24).size).size).extract 0 8 := by
    rw [dag_ba_extract_tail bs 8 8 h8 h16, ht2]
    have hA := dag_ba_extract_extract bs 16 bs.size 0 8 h16 (by decide) (by omega) (Nat.le_refl _)
    have hB := dag_ba_extract_extract bs 16 24 0 8 (by decide) (by decide) (by decide) h24
    exact hA.trans hB.symm
  have heq24 : ((bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size).extract 8
      ((bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size).size = bs.extract 24 bs.size := by
    rw [dag_ba_extract_tail bs 8 8 h8 h16]
    exact dag_ba_extract_tail bs 16 8 h16 h24
  simp only [p3UnpackU64Push, p3UnpackEF3At0, pushP3EF3]
  rw [heq24, hc0, hc1, hc2]

theorem p3UnpackU64Push_eq_ef3List (bs : ByteArray) (m : Nat) (efAcc : List P3EF3) (base : List ByteArray)
    (hsz : 24 * m ≤ bs.size) :
    p3UnpackU64Push bs (3 * m) (pushP3EF3List efAcc base) =
      pushP3EF3List (p3UnpackEF3List bs m efAcc) base := by
  induction m generalizing bs efAcc with
  | zero => rfl
  | succ m' ih =>
    have h24 : 24 ≤ bs.size := by omega
    have hsz24 : 24 * m' ≤ (bs.extract 24 bs.size).size := by
      rw [ba_size_extract bs 24 bs.size h24]; omega
    rw [show 3 * (m' + 1) = 3 * m' + 3 from by omega, p3UnpackU64Push_step3 bs (3 * m') _ h24]
    exact ih (bs.extract 24 bs.size) (p3UnpackEF3At0 bs :: efAcc) hsz24

theorem p3BlocksCanon_drop (bs : ByteArray) (k m : Nat) (hsz : 24 * (k + m) ≤ bs.size)
    (hc : p3BlocksCanon (k + m) bs) :
    p3BlocksCanon m (bs.extract (24 * k) bs.size) := by
  induction k generalizing bs with
  | zero =>
    have hfull : bs.extract 0 bs.size = bs := by
      apply ba_ext; rw [ba_data_extract bs 0 bs.size (Nat.zero_le _)]
      apply Array.toList_inj.mp
      simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      exact List.take_of_length_le (Nat.le_refl _)
    simpa [hfull] using hc
  | succ k' ih =>
    rw [show k' + 1 + m = (k' + m) + 1 from by omega] at hc hsz
    rcases hc with ⟨_, hrest⟩
    have h24 : 24 ≤ bs.size := by omega
    have hsz' : 24 * (k' + m) ≤ (bs.extract 24 bs.size).size := by
      rw [ba_size_extract bs 24 bs.size h24]; omega
    have hrec := ih (bs.extract 24 bs.size) hsz' hrest
    rw [dag_ba_extract_tail bs 24 (24 * k') h24 (by omega),
        show 24 + 24 * k' = 24 * (k' + 1) from by omega] at hrec
    exact hrec

theorem p3BlocksCanon_prefix (bs : ByteArray) (m len : Nat) (hle : 24 * m ≤ len) (hlen : len ≤ bs.size)
    (hc : p3BlocksCanon m bs) :
    p3BlocksCanon m (bs.extract 0 len) := by
  induction m generalizing bs len with
  | zero => trivial
  | succ m' ih =>
    rcases hc with ⟨h0, hrest⟩
    have heq0 : p3UnpackEF3At0 (bs.extract 0 len) = p3UnpackEF3At0 bs := by
      have h24eq : (bs.extract 0 len).extract 0 24 = bs.extract 0 24 := by
        simpa using dag_ba_extract_extract bs 0 len 0 24 (Nat.zero_le _) (by decide) (by omega) hlen
      unfold p3UnpackEF3At0
      rw [h24eq]
    have htail : (bs.extract 0 len).extract 24 (bs.extract 0 len).size = (bs.extract 24 bs.size).extract 0 (len - 24) := by
      have hsz : (bs.extract 0 len).size = len := by rw [ba_size_extract bs 0 len (Nat.zero_le _)]; omega
      rw [hsz]
      have hA := dag_ba_extract_extract bs 0 len 24 len (Nat.zero_le _) (by omega) (by omega) hlen
      have hB := dag_ba_extract_extract bs 24 bs.size 0 (len - 24) (by omega) (Nat.zero_le _) (by omega) (Nat.le_refl _)
      rw [Nat.zero_add, Nat.zero_add] at hA
      rw [Nat.add_zero, show 24 + (len - 24) = len from by omega] at hB
      exact hA.trans hB.symm
    refine ⟨by rw [heq0]; exact h0, ?_⟩
    rw [htail]
    exact ih (bs.extract 24 bs.size) (len - 24) (by omega)
      (by rw [ba_size_extract bs 24 bs.size (by omega)]; omega) hrest

private theorem dag_ba_cons {bs : ByteArray} {b : UInt8} {tl : List UInt8}
    (hl : bs.data.toList = b :: tl) :
    1 ≤ bs.size ∧
    bs.extract 0 1 = ByteArray.mk #[b] ∧
    (bs.extract 1 bs.size).data.toList = tl := by
  have hsz : bs.size = tl.length + 1 := by
    change bs.data.toList.length = tl.length + 1
    rw [hl]; rfl
  refine ⟨by omega, ?_, ?_⟩
  · apply ba_ext
    rw [ba_data_extract bs 0 1 (by decide)]
    apply Array.toList_inj.mp
    simp [Array.toList_extract, List.extract_eq_take_drop, hl]
  · rw [ba_data_extract bs 1 bs.size (by omega)]
    simp [Array.toList_extract, List.extract_eq_take_drop, hl, hsz]

private theorem dag_ba_cons8 {bs : ByteArray} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {tl : List UInt8}
    (hl : bs.data.toList = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl) :
    8 ≤ bs.size ∧
    (bs.extract 0 8).data.toList = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
    (bs.extract 8 bs.size).data.toList = tl := by
  have hsz : bs.size = tl.length + 8 := by
    change bs.data.toList.length = tl.length + 8
    rw [hl]; simp
  refine ⟨by omega, ?_, ?_⟩
  · rw [ba_data_extract bs 0 8 (by decide)]
    simp [Array.toList_extract, List.extract_eq_take_drop, hl]
  · rw [ba_data_extract bs 8 bs.size (by omega)]
    simp [Array.toList_extract, List.extract_eq_take_drop, hl, hsz]

private theorem dag_decode_u8_lt128 (b : UInt8) (hb : b.toNat < 128) :
    decodeScriptNum (ByteArray.mk #[b]) = Int.ofNat b.toNat := by
  have h : ∀ n : Nat, n < 128 → decodeScriptNum (ByteArray.mk #[UInt8.ofNat n]) = Int.ofNat n := by
    decide
  have h1 := h b.toNat hb
  simpa [UInt8.ofNat_toNat] using h1

private theorem dag_decode_u64_append0 (bs : ByteArray) (l : List UInt8) (hl : bs.data.toList = l) :
    decodeScriptNum (bs ++ ByteArray.mk #[0]) = Int.ofNat (decodeNatLE l) := by
  have h1 := decodeScriptNum_append_zero bs
  simpa [zeroByte, hl] using h1

private theorem dag_ba_eq_empty_of_nil {bs : ByteArray} (h : bs.data.toList = []) : bs = ByteArray.empty := by
  apply ba_ext
  apply Array.toList_inj.mp
  exact h

private theorem dag_empty_eq_enc0 : ByteArray.empty = encodeScriptNum 0 := rfl

private theorem dag_u64_fits {x : Int} (h0 : 0 ≤ x) (hlt : x < (2 ^ 64 : Int)) : FitsNum x :=
  fitsNum_of_nonneg_lt h0 hlt (by decide)

private theorem dag_u64_sub_pre {b a : Int} (hb : FpCanon b) (ha0 : 0 ≤ a) (haLt : a < (2 ^ 64 : Int)) :
    FitsNum a ∧ FitsNum b ∧ FitsNum (b - a) ∧ FitsNum (b - a + 2 * P) ∧ 0 ≤ b - a + 2 * P := by
  have hP : P = 18446744069414584321 := rfl
  unfold FpCanon at hb
  refine ⟨dag_u64_fits ha0 haLt, p3_canon_fits hb, ?_, ?_, by omega⟩
  · exact fitsNum_of_natAbs_lt (b - a) 10 (by decide) (by omega)
  · exact fitsNum_of_nonneg_lt (by omega) (show b - a + 2 * P < 3 * P by omega) (by decide)

private theorem dag_fp_u64_mul_fits {a s : Int} (ha : FpCanon a) (hs0 : 0 ≤ s) (hsLt : s < (2 ^ 64 : Int)) :
    FitsNum (a * s) ∧ 0 ≤ a * s := by
  have h0 : 0 ≤ a * s := Int.mul_nonneg ha.1 hs0
  have hle : a * s ≤ P * (2 ^ 64 : Int) :=
    Int.mul_le_mul (Int.le_of_lt ha.2) (Int.le_of_lt hsLt) hs0 (by unfold P pGoldilocks; decide)
  exact ⟨fitsNum_of_nonneg_lt h0 (show a * s < P * (2 ^ 64 : Int) + 1 by omega) (by unfold P pGoldilocks; decide), h0⟩

private theorem dag_canon_neg_pre {x : Int} (hx : FpCanon x) :
    FitsNum x ∧ FitsNum (2 * P - x) ∧ 0 ≤ 2 * P - x := by
  unfold FpCanon at hx
  refine ⟨p3_canon_fits hx, ?_, by omega⟩
  exact fitsNum_of_nonneg_lt (by omega) (show 2 * P - x < 2 * P + 1 by omega) (by unfold P pGoldilocks; decide)

/-! ## 2. Fast List-Based Typed DAG Evaluator & Decidable Static Checker -/

/-- Stack canonicality invariant for the typed DAG evaluator. -/
def P3DagStackInv : Bool → List P3EF3 → Prop
  | false, xs => ∀ e ∈ xs, e.canonical
  | true, [] => False
  | true, a :: xs =>
      0 ≤ a.c0 ∧ a.c0 < (2 ^ 64 : Int) ∧ FpCanon a.c1 ∧ FpCanon a.c2 ∧ (∀ e ∈ xs, e.canonical)

private theorem p3DagStackInv_get_canon {topU64 : Bool} {efStk : List P3EF3}
    (hinv : P3DagStackInv topU64 efStk) (i : Nat) (hi : i < efStk.length)
    (hpos : topU64 = true → 0 < i) :
    (efStk[i]'hi).canonical := by
  cases topU64 with
  | false => exact hinv _ (List.getElem_mem hi)
  | true =>
    cases efStk with
    | nil => exact False.elim hinv
    | cons a xs =>
      have hi0 : 0 < i := hpos rfl
      cases i with
      | zero => omega
      | succ j => exact hinv.2.2.2.2 _ (List.getElem_mem _)

/-- Base-stack invariant for `0x65` (`DAG_LOAD_FP`). -/
def P3DagBaseInv (slotBase fpMax : Nat) (fpVals : Nat → Option Int) (baseRaw : List ByteArray) : Prop :=
  1 ≤ slotBase ∧ slotBase < 10000 ∧
  baseRaw.length = 3 * slotBase - 1 ∧
  fpMax < baseRaw.length ∧
  ∀ k : Nat, 1 ≤ k → k ≤ fpMax →
    ∃ v : Int, fpVals k = some v ∧ 0 ≤ v ∧ v < (2 ^ 64 : Int) ∧
      baseRaw[baseRaw.length - 1 - k]? = some (encodeScriptNum v)

/-- Pure decidable single-instruction static checker on `List UInt8` (zero `ByteArray.extract`!).
    Returns `(remBytes, newDepth, newTopU64, opCost)`. -/
def p3DagStepCheckList (slotBase fpMax minDepth : Nat) (bs : List UInt8) (depth : Nat) (topU64 : Bool) :
    Option (List UInt8 × Nat × Bool × Nat) :=
  match bs with
  | [] => none
  | op :: rest0 =>
    if op = 0x64 then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        if k < 128 && slotBase ≤ k && k < depth + slotBase && !topU64 && depth < 10000 then
          some (rest, depth + 1, false, 17)
        else none
      | [] => none
    else if op = 0x65 then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        if 1 ≤ k && k ≤ fpMax && k < 128 && !topU64 && depth < 10000 then
          some (rest, depth + 1, true, 13)
        else none
      | [] => none
    else if op = 0x66 then
      match rest0 with
      | vb :: rest =>
        let v := vb.toNat
        if v < 128 && !topU64 && depth < 10000 then
          some (rest, depth + 1, false, 7)
        else none
      | [] => none
    else if op = 0x67 then
      match rest0 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
        let v := Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])
        if v < P && !topU64 && depth < 10000 then
          some (rest, depth + 1, false, 9)
        else none
      | _ => none
    else if op = 0x68 then
      if minDepth + 2 ≤ depth && !topU64 then some (rest0, depth - 1, false, 23) else none
    else if op = 0x69 then
      if minDepth + 2 ≤ depth && !topU64 then some (rest0, depth - 1, false, 35) else none
    else if op = 0x6a then
      if minDepth + 1 ≤ depth && !topU64 then some (rest0, depth, false, 32) else none
    else if op = 0x6b then
      if minDepth + 2 ≤ depth && !topU64 then some (rest0, depth - 1, false, 67) else none
    else if op = 0x6c then
      match rest0 with
      | vb :: rest =>
        let v := vb.toNat
        if minDepth + 1 ≤ depth && v < 128 && !topU64 then some (rest, depth, false, 27) else none
      | [] => none
    else if op = 0x6d then
      match rest0 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
        let v := Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])
        if minDepth + 1 ≤ depth && v < (2 ^ 64 : Int) && !topU64 then some (rest, depth, false, 29) else none
      | _ => none
    else if op = 0x6e then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        if minDepth + 1 ≤ depth && k < 128 && slotBase ≤ k && k < depth + slotBase && !topU64 && depth < 10000 then
          some (rest, depth, false, 38)
        else none
      | [] => none
    else if op = 0x6f then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        if minDepth + 1 ≤ depth && k < 128 && slotBase ≤ k && k < depth + slotBase && !topU64 && depth < 10000 then
          some (rest, depth, false, 50)
        else none
      | [] => none
    else if op = 0x70 then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        let slotOk := if topU64 then k + 1 < depth + slotBase else k < depth + slotBase
        if minDepth + 1 ≤ depth && k < 128 && slotBase ≤ k && slotOk && depth < 10000 then
          some (rest, depth, false, 47)
        else none
      | [] => none
    else if op = 0x71 then
      match rest0 with
      | kb :: rest =>
        let k := kb.toNat
        if minDepth + 1 ≤ depth && k < 128 && slotBase ≤ k && k < depth + slotBase && !topU64 && depth < 10000 then
          some (rest, depth, false, 82)
        else none
      | [] => none
    else none

/-- Pure decidable static checker for a complete DAG byte-list (returns `(finalDepth, finalTopU64, loopCost)`). -/
def p3DagStaticCheckList (slotBase fpMax minDepth : Nat) : Nat → List UInt8 → Nat → Bool → Option (Nat × Bool × Nat)
  | 0, _, _, _ => none
  | fuel + 1, bs, depth, topU64 =>
    match p3DagStepCheckList slotBase fpMax minDepth bs depth topU64 with
    | none => none
    | some ([], depth', topU64', opCost) => some (depth', topU64', 7 + opCost)
    | some (rem, depth', topU64', opCost) =>
      if rem.length < 256 ^ 10 then
        match p3DagStaticCheckList slotBase fpMax minDepth fuel rem depth' topU64' with
        | none => none
        | some (dEnd, tEnd, restCost) => some (dEnd, tEnd, 7 + opCost + restCost)
      else none

/-- Pure mathematical typed single-step DAG evaluator on `List UInt8`. -/
def p3DagEvalStepList (slotBase : Nat) (fpVals : Nat → Option Int) (bs : List UInt8)
    (efStk : List P3EF3) : Option (List UInt8 × List P3EF3) :=
  match bs with
  | [] => none
  | op :: rest0 =>
    if op = 0x64 then
      match rest0 with
      | kb :: rest =>
        match efStk[efStk.length + slotBase - 1 - kb.toNat]? with
        | some b => some (rest, b :: efStk)
        | none => none
      | [] => none
    else if op = 0x65 then
      match rest0 with
      | kb :: rest =>
        match fpVals kb.toNat with
        | some v => some (rest, ⟨v, 0, 0⟩ :: efStk)
        | none => none
      | [] => none
    else if op = 0x66 then
      match rest0 with
      | vb :: rest => some (rest, ⟨Int.ofNat vb.toNat, 0, 0⟩ :: efStk)
      | [] => none
    else if op = 0x67 then
      match rest0 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
        some (rest, ⟨Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7]), 0, 0⟩ :: efStk)
      | _ => none
    else if op = 0x68 then
      match efStk with
      | b :: a :: tl => some (rest0, P3EF3.add a b :: tl)
      | _ => none
    else if op = 0x69 then
      match efStk with
      | b :: a :: tl => some (rest0, P3EF3.sub a b :: tl)
      | _ => none
    else if op = 0x6a then
      match efStk with
      | a :: tl => some (rest0, P3EF3.neg a :: tl)
      | _ => none
    else if op = 0x6b then
      match efStk with
      | b :: a :: tl => some (rest0, P3EF3.mul a b :: tl)
      | _ => none
    else if op = 0x6c then
      match rest0, efStk with
      | vb :: rest, a :: tl => some (rest, P3EF3.scale a (Int.ofNat vb.toNat) :: tl)
      | _, _ => none
    else if op = 0x6d then
      match rest0, efStk with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, a :: tl =>
        some (rest, P3EF3.scale a (Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) :: tl)
      | _, _ => none
    else if op = 0x6e then
      match rest0, efStk, efStk[efStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, P3EF3.add a b :: tl)
      | _, _, _ => none
    else if op = 0x6f then
      match rest0, efStk, efStk[efStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, P3EF3.sub a b :: tl)
      | _, _, _ => none
    else if op = 0x70 then
      match rest0, efStk, efStk[efStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, P3EF3.sub b a :: tl)
      | _, _, _ => none
    else if op = 0x71 then
      match rest0, efStk, efStk[efStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, P3EF3.mul a b :: tl)
      | _, _, _ => none
    else none

/-- Pure mathematical typed DAG stream evaluator on `List UInt8`. -/
def p3DagEvalList (slotBase : Nat) (fpVals : Nat → Option Int) :
    Nat → List UInt8 → List P3EF3 → Option (List P3EF3)
  | 0, _, _ => none
  | fuel + 1, bs, efStk =>
    match p3DagEvalStepList slotBase fpVals bs efStk with
    | none => none
    | some ([], efStk') => some efStk'
    | some (rem, efStk') => p3DagEvalList slotBase fpVals fuel rem efStk'

/-- Pure mathematical typed multi-chunk DAG evaluator. -/
def p3DagEvalChunks (slotBase : Nat) (fpVals : Nat → Option Int) (fuel : Nat) :
    List ByteArray → List P3EF3 → Option (List P3EF3)
  | [], efStk => some efStk
  | ch :: chs, efStk =>
    match p3DagEvalList slotBase fpVals fuel ch.data.toList efStk with
    | none => none
    | some efStk' => p3DagEvalChunks slotBase fpVals fuel chs efStk'

/-- Pure decidable static checker for a list of DAG chunks (matches `P3DagChainRun` cost `5 + loopCost`). -/
def p3DagStaticCheckChunks (slotBase fpMax minDepth fuel : Nat) :
    List ByteArray → Nat → Bool → Option (Nat × Bool × Nat)
  | [], depth, topU64 => some (depth, topU64, 0)
  | ch :: chs, depth, topU64 =>
    match p3DagStaticCheckList slotBase fpMax minDepth fuel ch.data.toList depth topU64 with
    | none => none
    | some (d1, t1, c1) =>
      match p3DagStaticCheckChunks slotBase fpMax minDepth fuel chs d1 t1 with
      | none => none
      | some (d2, t2, c2) => some (d2, t2, (5 + c1) + c2)

/-! ## 3. Universal Soundness Theorem (`p3DagStreamRun_of_staticCheck`) -/

private theorem dag_slot_lookup {slotBase : Nat} {efStk : List P3EF3} {baseRaw : List ByteArray}
    {k : Nat} (hbLen : baseRaw.length = 3 * slotBase - 1) (hsb : 1 ≤ slotBase)
    (hkLo : slotBase ≤ k) (hkHi : k < efStk.length + slotBase) :
    let s := pushP3EF3List efStk baseRaw
    let i := efStk.length + slotBase - 1 - k
    ∃ hi : i < efStk.length,
      3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
      s[s.length + 1 - 3 * k - 1]? = some (encodeScriptNum (efStk[i]'hi).c0) ∧
      s[s.length + 1 - 3 * k - 2]? = some (encodeScriptNum (efStk[i]'hi).c1) ∧
      s[s.length + 1 - 3 * k - 3]? = some (encodeScriptNum (efStk[i]'hi).c2) := by
  have hi : efStk.length + slotBase - 1 - k < efStk.length := by omega
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pushP3EF3List_length, hbLen]; omega
  · rw [pushP3EF3List_length, hbLen]; omega
  · have hget := pushP3EF3List_get_ef3 efStk baseRaw (efStk.length + slotBase - 1 - k) hi
    rw [show (pushP3EF3List efStk baseRaw).length + 1 - 3 * k - 1 = 3 * (efStk.length + slotBase - 1 - k) + 2 from by
      rw [pushP3EF3List_length, hbLen]; omega]
    exact hget.2.2
  · have hget := pushP3EF3List_get_ef3 efStk baseRaw (efStk.length + slotBase - 1 - k) hi
    rw [show (pushP3EF3List efStk baseRaw).length + 1 - 3 * k - 2 = 3 * (efStk.length + slotBase - 1 - k) + 1 from by
      rw [pushP3EF3List_length, hbLen]; omega]
    exact hget.2.1
  · have hget := pushP3EF3List_get_ef3 efStk baseRaw (efStk.length + slotBase - 1 - k) hi
    rw [show (pushP3EF3List efStk baseRaw).length + 1 - 3 * k - 3 = 3 * (efStk.length + slotBase - 1 - k) from by
      rw [pushP3EF3List_length, hbLen]; omega]
    exact hget.1

section
set_option maxHeartbeats 1200000

/-- Single-step soundness with suffix preservation. -/
theorem p3DagStep_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray)
    (slotBase fpMax : Nat) (fpVals : Nat → Option Int) (baseRaw : List ByteArray)
    (hBase : P3DagBaseInv slotBase fpMax fpVals baseRaw)
    (stream : ByteArray) (bs : List UInt8) (hbs : stream.data.toList = bs)
    (remList : List UInt8) (added initEf : List P3EF3) (topU64 topU64' : Bool)
    (depth' opCost : Nat)
    (hInv : P3DagStackInv topU64 (added ++ initEf))
    (hCheck : p3DagStepCheckList slotBase fpMax initEf.length bs (added ++ initEf).length topU64 =
      some (remList, depth', topU64', opCost)) :
    ∃ (remOut : ByteArray) (added' : List P3EF3),
      remOut.data.toList = remList ∧
      p3DagEvalStepList slotBase fpVals bs (added ++ initEf) = some (remList, added' ++ initEf) ∧
      (added' ++ initEf).length = depth' ∧
      P3DagStackInv topU64' (added' ++ initEf) ∧
      P3DagDispatch tx idx cfg fn alt stream
        (pushP3EF3List (added ++ initEf) baseRaw) remOut
        (pushP3EF3List (added' ++ initEf) baseRaw) opCost := by
  rcases hBase with ⟨hsb, hsbMax, hbLen, hfpLt, hfpGet⟩
  cases bs with
  | nil => simp [p3DagStepCheckList] at hCheck
  | cons op rest0 =>
    simp only [p3DagStepCheckList] at hCheck
    by_cases hop64 : op = 0x64
    · simp only [hop64, ↓reduceIte] at hCheck
      cases rest0 with
      | nil => cases hCheck
      | cons kb rest =>
        dsimp only at hCheck
        split at hCheck
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
          rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
          rcases hcond with ⟨⟨⟨⟨hk128, hkLo⟩, hkHi⟩, htopF⟩, hdLt⟩
          subst htopF
          obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
          obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
          obtain ⟨hi, hdGe, h3kLe, hc0, hc1, hc2⟩ := dag_slot_lookup hbLen hsb hkLo hkHi
          let b := (added ++ initEf)[(added ++ initEf).length + slotBase - 1 - kb.toNat]'hi
          have hget : (added ++ initEf)[(added ++ initEf).length + slotBase - 1 - kb.toNat]? = some b :=
            List.getElem?_eq_getElem hi
          refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, b :: added,
            hRem2, ?_, by simp, ?_, h1, p3FnBody_47, p3FnOps_47, _, cert_p3_fn47, ?_, decode_p3FnBody_47, ?_⟩
          · simp only [p3DagEvalStepList, hop64, ↓reduceIte, hget, List.cons_append]
          · intro e he; rcases List.mem_cons.mp he with rfl | he'
            · exact hInv _ (List.getElem_mem hi)
            · exact hInv e he'
          · rw [hOp0, hop64]; exact p3FnLookup_of_hasTable htbl p3FnLookup_47
          · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, pushP3EF3List (added ++ initEf) baseRaw, kb.toNat, _, _, _,
              h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, by omega, ?_, hdGe, h3kLe, hc0, hc1, hc2, rfl, rfl⟩
            rw [pushP3EF3List_length, hbLen]; omega
        · cases hCheck
    · simp only [hop64, ↓reduceIte] at hCheck
      by_cases hop65 : op = 0x65
      · simp only [hop65, ↓reduceIte] at hCheck
        cases rest0 with
        | nil => cases hCheck
        | cons kb rest =>
          dsimp only at hCheck
          split at hCheck
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
            rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
            rcases hcond with ⟨⟨⟨⟨hk1, hkFp⟩, hk128⟩, htopF⟩, hdLt⟩
            subst htopF
            obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
            obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
            obtain ⟨v, hvEq, hv0, hvLt, hvBase⟩ := hfpGet kb.toNat hk1 hkFp
            refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, ⟨v, 0, 0⟩ :: added,
              hRem2, ?_, by simp, ?_, h1, p3FnBody_66, p3FnOps_66, _, cert_p3_fn66, ?_, decode_p3FnBody_66, ?_⟩
            · simp only [p3DagEvalStepList, hop64, ↓reduceIte]; simp only [hop65, ↓reduceIte, hvEq, List.cons_append]
            · exact ⟨hv0, hvLt, p3ef3_zero_canon.2.1, p3ef3_zero_canon.2.2, hInv⟩
            · rw [hOp0, hop65]; exact p3FnLookup_of_hasTable htbl p3FnLookup_66
            · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, pushP3EF3List (added ++ initEf) baseRaw, kb.toNat, encodeScriptNum v,
                h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, ?_, ?_, ?_, rfl, ?_⟩
              · rw [pushP3EF3List_length]; omega
              · rw [pushP3EF3List_length, hbLen]; omega
              · rw [pushP3EF3List_length, show 3 * (added ++ initEf).length + baseRaw.length - 1 - kb.toNat =
                    3 * (added ++ initEf).length + (baseRaw.length - 1 - kb.toNat) from by omega]
                rw [pushP3EF3List_get_base]; exact hvBase
              · simp only [List.cons_append, pushP3EF3List, pushP3EF3, dag_empty_eq_enc0]
          · cases hCheck
      · simp only [hop65, ↓reduceIte] at hCheck
        by_cases hop66 : op = 0x66
        · simp only [hop66, ↓reduceIte] at hCheck
          cases rest0 with
          | nil => cases hCheck
          | cons vb rest =>
            dsimp only at hCheck
            split at hCheck
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨hv128, htopF⟩, _⟩
              subst htopF
              obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
              obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
              refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, ⟨Int.ofNat vb.toNat, 0, 0⟩ :: added,
                hRem2, ?_, by simp, ?_, h1, p3FnBody_89, p3FnOps_89, _, cert_p3_fn89, ?_, decode_p3FnBody_89, ?_⟩
              · simp only [p3DagEvalStepList, hop64, hop65, ↓reduceIte]; simp only [hop66, ↓reduceIte, List.cons_append]
              · intro e he; rcases List.mem_cons.mp he with rfl | he'
                · refine ⟨⟨Int.natCast_nonneg _, ?_⟩, p3ef3_zero_canon.2.1, p3ef3_zero_canon.2.2⟩
                  dsimp only; unfold P pGoldilocks; simp only [Int.ofNat_eq_natCast]; omega
                · exact hInv e he'
              · rw [hOp0, hop66]; exact p3FnLookup_of_hasTable htbl p3FnLookup_89
              · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, pushP3EF3List (added ++ initEf) baseRaw, h2, rfl, ?_⟩
                rw [hArg0, dag_decode_u8_lt128 vb hv128]
                simp only [List.cons_append, pushP3EF3List, pushP3EF3, dag_empty_eq_enc0]
            · cases hCheck
        · simp only [hop66, ↓reduceIte] at hCheck
          by_cases hop67 : op = 0x67
          · simp only [hop67, ↓reduceIte] at hCheck
            match rest0 with
            | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
              dsimp only at hCheck
              split at hCheck
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                rcases hcond with ⟨⟨hvP, htopF⟩, _⟩
                subst htopF
                obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                obtain ⟨h8, hArg8, hRem8⟩ := dag_ba_cons8 hRem1
                let v := Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])
                refine ⟨(stream.extract 1 stream.size).extract 8 (stream.extract 1 stream.size).size, ⟨v, 0, 0⟩ :: added,
                  hRem8, ?_, by simp, ?_, h1, p3FnBody_80, p3FnOps_80, _, cert_p3_fn80, ?_, decode_p3FnBody_80, ?_⟩
                · simp only [p3DagEvalStepList, hop64, hop65, hop66, ↓reduceIte]; simp only [hop67, ↓reduceIte, List.cons_append, v]
                · intro e he; rcases List.mem_cons.mp he with rfl | he'
                  · exact ⟨⟨Int.natCast_nonneg _, hvP⟩, p3ef3_zero_canon.2.1, p3ef3_zero_canon.2.2⟩
                  · exact hInv e he'
                · rw [hOp0, hop67]; exact p3FnLookup_of_hasTable htbl p3FnLookup_80
                · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, pushP3EF3List (added ++ initEf) baseRaw, h8, rfl, ?_⟩
                  rw [dag_decode_u64_append0 _ _ hArg8]
                  simp only [List.cons_append, pushP3EF3List, pushP3EF3, dag_empty_eq_enc0, v]
              · cases hCheck
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              cases hCheck
          · simp only [hop67, ↓reduceIte] at hCheck
            by_cases hop68 : op = 0x68
            · simp only [hop68, ↓reduceIte] at hCheck
              split at hCheck
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                rcases hcond with ⟨hd2, htopF⟩
                subst htopF
                obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                have hadd2 : 2 ≤ added.length := by simp at hd2; omega
                match added with
                | b :: a :: tl =>
                  have hb : b.canonical := hInv b List.mem_cons_self
                  have ha : a.canonical := hInv a (List.mem_cons_of_mem _ List.mem_cons_self)
                  refine ⟨stream.extract 1 stream.size, P3EF3.add a b :: tl,
                    hRem1, ?_, by simp, ?_, h1, p3FnBody_20, p3FnOps_20, _, cert_p3_fn20, ?_, decode_p3FnBody_20, ?_⟩
                  · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, ↓reduceIte]; simp only [hop68, ↓reduceIte, List.cons_append]
                  · intro e he; rcases List.mem_cons.mp he with rfl | he'
                    · exact p3ef3_add_canon a b
                    · exact hInv e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'))
                  · rw [hOp0, hop68]; exact p3FnLookup_of_hasTable htbl p3FnLookup_20
                  · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw,
                      p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                      p3_canon_fits hb.1, p3_canon_fits hb.2.1, p3_canon_fits hb.2.2,
                      p3_canon_add_fits ha.1 hb.1, Int.add_nonneg ha.1.1 hb.1.1,
                      p3_canon_add_fits ha.2.1 hb.2.1, Int.add_nonneg ha.2.1.1 hb.2.1.1,
                      p3_canon_add_fits ha.2.2 hb.2.2, Int.add_nonneg ha.2.2.1 hb.2.2.1, rfl, rfl⟩
                | [] => simp at hadd2
                | [_] => simp at hadd2
              · cases hCheck
            · simp only [hop68, ↓reduceIte] at hCheck
              by_cases hop69 : op = 0x69
              · simp only [hop69, ↓reduceIte] at hCheck
                split at hCheck
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                  rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                  rcases hcond with ⟨hd2, htopF⟩
                  subst htopF
                  obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                  have hadd2 : 2 ≤ added.length := by simp at hd2; omega
                  match added with
                  | b :: a :: tl =>
                    have hb : b.canonical := hInv b List.mem_cons_self
                    have ha : a.canonical := hInv a (List.mem_cons_of_mem _ List.mem_cons_self)
                    have ha0 := ha.1; have ha1 := ha.2.1; have ha2 := ha.2.2
                    have hb0 := hb.1; have hb1 := hb.2.1; have hb2 := hb.2.2
                    unfold FpCanon at ha0 ha1 ha2 hb0 hb1 hb2
                    refine ⟨stream.extract 1 stream.size, P3EF3.sub a b :: tl,
                      hRem1, ?_, by simp, ?_, h1, p3FnBody_48, p3FnOps_48, _, cert_p3_fn48, ?_, decode_p3FnBody_48, ?_⟩
                    · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, ↓reduceIte]; simp only [hop69, ↓reduceIte, List.cons_append]
                    · intro e he; rcases List.mem_cons.mp he with rfl | he'
                      · exact p3ef3_sub_canon a b
                      · exact hInv e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'))
                    · rw [hOp0, hop69]; exact p3FnLookup_of_hasTable htbl p3FnLookup_48
                    · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw,
                        p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                        p3_canon_fits hb.1, p3_canon_fits hb.2.1, p3_canon_fits hb.2.2,
                        p3_canon_sub_fits ha.1 hb.1, p3_canon_sub_add_2P_fits ha.1 hb.1, by omega,
                        p3_canon_sub_fits ha.2.1 hb.2.1, p3_canon_sub_add_2P_fits ha.2.1 hb.2.1, by omega,
                        p3_canon_sub_fits ha.2.2 hb.2.2, p3_canon_sub_add_2P_fits ha.2.2 hb.2.2, by omega, rfl, rfl⟩
                  | [] => simp at hadd2
                  | [_] => simp at hadd2
                · cases hCheck
              · simp only [hop69, ↓reduceIte] at hCheck
                by_cases hop6a : op = 0x6a
                · simp only [hop6a, ↓reduceIte] at hCheck
                  split at hCheck
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                    rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                    rcases hcond with ⟨hd1, htopF⟩
                    subst htopF
                    obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                    have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                    match added with
                    | a :: tl =>
                      have ha : a.canonical := hInv a List.mem_cons_self
                      have h0 := dag_canon_neg_pre ha.1
                      have h1' := dag_canon_neg_pre ha.2.1
                      have h2' := dag_canon_neg_pre ha.2.2
                      refine ⟨stream.extract 1 stream.size, P3EF3.neg a :: tl,
                        hRem1, ?_, by simp, ?_, h1, p3FnBody_75, p3FnOps_75, _, cert_p3_fn75, ?_, decode_p3FnBody_75, ?_⟩
                      · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, ↓reduceIte]; simp only [hop6a, ↓reduceIte, List.cons_append]
                      · intro e he; rcases List.mem_cons.mp he with rfl | he'
                        · exact p3ef3_neg_canon a
                        · exact hInv e (List.mem_cons_of_mem _ he')
                      · rw [hOp0, hop6a]; exact p3FnLookup_of_hasTable htbl p3FnLookup_75
                      · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, pushP3EF3List (tl ++ initEf) baseRaw,
                          h0.1, h0.2.1, h0.2.2, h1'.1, h1'.2.1, h1'.2.2, h2'.1, h2'.2.1, h2'.2.2, rfl, rfl⟩
                    | [] => simp at hadd1
                  · cases hCheck
                · simp only [hop6a, ↓reduceIte] at hCheck
                  by_cases hop6b : op = 0x6b
                  · simp only [hop6b, ↓reduceIte] at hCheck
                    split at hCheck
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                      rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                      rcases hcond with ⟨hd2, htopF⟩
                      subst htopF
                      obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                      have hadd2 : 2 ≤ added.length := by simp at hd2; omega
                      match added with
                      | b :: a :: tl =>
                        have hb : b.canonical := hInv b List.mem_cons_self
                        have ha : a.canonical := hInv a (List.mem_cons_of_mem _ List.mem_cons_self)
                        refine ⟨stream.extract 1 stream.size, P3EF3.mul a b :: tl,
                          hRem1, ?_, by simp, ?_, h1, p3FnBody_99, p3FnOps_99, _, cert_p3_fn99, ?_, decode_p3FnBody_99, ?_⟩
                        · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, ↓reduceIte]; simp only [hop6b, ↓reduceIte, List.cons_append]
                        · intro e he; rcases List.mem_cons.mp he with rfl | he'
                          · exact p3ef3_mul_canon a b
                          · exact hInv e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'))
                        · rw [hOp0, hop6b]; exact p3FnLookup_of_hasTable htbl p3FnLookup_99
                        · exact ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw, ha, hb, rfl, rfl⟩
                      | [] => simp at hadd2
                      | [_] => simp at hadd2
                    · cases hCheck
                  · simp only [hop6b, ↓reduceIte] at hCheck
                    by_cases hop6c : op = 0x6c
                    · simp only [hop6c, ↓reduceIte] at hCheck
                      cases rest0 with
                      | nil => cases hCheck
                      | cons vb rest =>
                        dsimp only at hCheck
                        split at hCheck
                        · rename_i hcond
                          simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                          rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                          rcases hcond with ⟨⟨hd1, hv128⟩, htopF⟩
                          subst htopF
                          obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                          obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
                          have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                          match added with
                          | a :: tl =>
                            have ha : a.canonical := hInv a List.mem_cons_self
                            have hdec : decodeScriptNum ((stream.extract 1 stream.size).extract 0 1) = Int.ofNat vb.toNat := by
                              rw [hArg0]; exact dag_decode_u8_lt128 vb hv128
                            have hvLt64 : Int.ofNat vb.toNat < (2 ^ 64 : Int) := by simp only [Int.ofNat_eq_natCast]; omega
                            have hm0 := dag_fp_u64_mul_fits ha.1 (Int.natCast_nonneg _) hvLt64
                            have hm1 := dag_fp_u64_mul_fits ha.2.1 (Int.natCast_nonneg _) hvLt64
                            have hm2 := dag_fp_u64_mul_fits ha.2.2 (Int.natCast_nonneg _) hvLt64
                            refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, P3EF3.scale a (Int.ofNat vb.toNat) :: tl,
                              hRem2, ?_, by simp, ?_, h1, p3FnBody_87, p3FnOps_87, _, cert_p3_fn87, ?_, decode_p3FnBody_87, ?_⟩
                            · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, ↓reduceIte]; simp only [hop6c, ↓reduceIte, List.cons_append]
                            · intro e he; rcases List.mem_cons.mp he with rfl | he'
                              · exact p3ef3_scale_canon a _
                              · exact hInv e (List.mem_cons_of_mem _ he')
                            · rw [hOp0, hop6c]; exact p3FnLookup_of_hasTable htbl p3FnLookup_87
                            · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, pushP3EF3List (tl ++ initEf) baseRaw, h2,
                                p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                                by rw [hdec]; exact hm0.1, by rw [hdec]; exact hm0.2,
                                by rw [hdec]; exact hm1.1, by rw [hdec]; exact hm1.2,
                                by rw [hdec]; exact hm2.1, by rw [hdec]; exact hm2.2,
                                rfl, by rw [hdec]; rfl⟩
                          | [] => simp at hadd1
                        · cases hCheck
                    · simp only [hop6c, ↓reduceIte] at hCheck
                      by_cases hop6d : op = 0x6d
                      · simp only [hop6d, ↓reduceIte] at hCheck
                        match rest0 with
                        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
                          dsimp only at hCheck
                          split at hCheck
                          · rename_i hcond
                            simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                            rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                            rcases hcond with ⟨⟨hd1, hvLt⟩, htopF⟩
                            subst htopF
                            obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                            obtain ⟨h8, hArg8, hRem8⟩ := dag_ba_cons8 hRem1
                            have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                            let v := Int.ofNat (decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])
                            match added with
                            | a :: tl =>
                              have ha : a.canonical := hInv a List.mem_cons_self
                              have hdec : decodeScriptNum ((stream.extract 1 stream.size).extract 0 8 ++ ByteArray.mk #[0]) = v :=
                                dag_decode_u64_append0 _ _ hArg8
                              have hm0 := dag_fp_u64_mul_fits ha.1 (Int.natCast_nonneg _) hvLt
                              have hm1 := dag_fp_u64_mul_fits ha.2.1 (Int.natCast_nonneg _) hvLt
                              have hm2 := dag_fp_u64_mul_fits ha.2.2 (Int.natCast_nonneg _) hvLt
                              refine ⟨(stream.extract 1 stream.size).extract 8 (stream.extract 1 stream.size).size, P3EF3.scale a v :: tl,
                                hRem8, ?_, by simp, ?_, h1, p3FnBody_76, p3FnOps_76, _, cert_p3_fn76, ?_, decode_p3FnBody_76, ?_⟩
                              · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, hop6c, ↓reduceIte]; simp only [hop6d, ↓reduceIte, List.cons_append, v]
                              · intro e he; rcases List.mem_cons.mp he with rfl | he'
                                · exact p3ef3_scale_canon a v
                                · exact hInv e (List.mem_cons_of_mem _ he')
                              · rw [hOp0, hop6d]; exact p3FnLookup_of_hasTable htbl p3FnLookup_76
                              · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, pushP3EF3List (tl ++ initEf) baseRaw, h8,
                                  p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                                  by rw [hdec]; exact hm0.1, by rw [hdec]; exact hm0.2,
                                  by rw [hdec]; exact hm1.1, by rw [hdec]; exact hm1.2,
                                  by rw [hdec]; exact hm2.1, by rw [hdec]; exact hm2.2,
                                  rfl, by rw [hdec]; rfl⟩
                            | [] => simp at hadd1
                          · cases hCheck
                        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
                          cases hCheck
                      · simp only [hop6d, ↓reduceIte] at hCheck
                        by_cases hop6e : op = 0x6e
                        · simp only [hop6e, ↓reduceIte] at hCheck
                          cases rest0 with
                          | nil => cases hCheck
                          | cons kb rest =>
                            dsimp only at hCheck
                            split at hCheck
                            · rename_i hcond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                              rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                              rcases hcond with ⟨⟨⟨⟨⟨hd1, hk128⟩, hkLo⟩, hkHi⟩, htopF⟩, hdLt⟩
                              subst htopF
                              obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                              obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
                              have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                              match added with
                              | a :: tl =>
                                have ha : a.canonical := hInv a List.mem_cons_self
                                obtain ⟨hi, hdGe, h3kLe, hc0, hc1, hc2⟩ := dag_slot_lookup hbLen hsb hkLo hkHi
                                let b := ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]'hi
                                have hb : b.canonical := hInv b (List.getElem_mem hi)
                                have hget : ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]? = some b :=
                                  List.getElem?_eq_getElem hi
                                refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, P3EF3.add a b :: tl,
                                  hRem2, ?_, by simp, ?_, h1, p3FnBody_16, p3FnOps_16, _, cert_p3_fn16, ?_, decode_p3FnBody_16, ?_⟩
                                · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, hop6c, hop6d, ↓reduceIte]
                                  simp only [hop6e, ↓reduceIte, hget]; simp only [List.cons_append]
                                · intro e he; rcases List.mem_cons.mp he with rfl | he'
                                  · exact p3ef3_add_canon a b
                                  · exact hInv e (List.mem_cons_of_mem _ he')
                                · rw [hOp0, hop6e]; exact p3FnLookup_of_hasTable htbl p3FnLookup_16
                                · refine ⟨hcfg, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw, kb.toNat,
                                    h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, by omega, ?_, hdGe, h3kLe, hc0, hc1, hc2,
                                    p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                                    p3_canon_fits hb.1, p3_canon_fits hb.2.1, p3_canon_fits hb.2.2,
                                    p3_canon_add_fits ha.1 hb.1, Int.add_nonneg ha.1.1 hb.1.1,
                                    p3_canon_add_fits ha.2.1 hb.2.1, Int.add_nonneg ha.2.1.1 hb.2.1.1,
                                    p3_canon_add_fits ha.2.2 hb.2.2, Int.add_nonneg ha.2.2.1 hb.2.2.1, rfl, rfl⟩
                                  change (pushP3EF3List ((a :: tl) ++ initEf) baseRaw).length < 256 ^ 9
                                  rw [pushP3EF3List_length, hbLen]; omega
                              | [] => simp at hadd1
                            · cases hCheck
                        · simp only [hop6e, ↓reduceIte] at hCheck
                          by_cases hop6f : op = 0x6f
                          · simp only [hop6f, ↓reduceIte] at hCheck
                            cases rest0 with
                            | nil => cases hCheck
                            | cons kb rest =>
                              dsimp only at hCheck
                              split at hCheck
                              · rename_i hcond
                                simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                                rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                                rcases hcond with ⟨⟨⟨⟨⟨hd1, hk128⟩, hkLo⟩, hkHi⟩, htopF⟩, hdLt⟩
                                subst htopF
                                obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                                obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
                                have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                                match added with
                                | a :: tl =>
                                  have ha : a.canonical := hInv a List.mem_cons_self
                                  obtain ⟨hi, hdGe, h3kLe, hc0, hc1, hc2⟩ := dag_slot_lookup hbLen hsb hkLo hkHi
                                  let b := ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]'hi
                                  have hb : b.canonical := hInv b (List.getElem_mem hi)
                                  have hget : ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]? = some b :=
                                    List.getElem?_eq_getElem hi
                                  have ha0 := ha.1; have ha1 := ha.2.1; have ha2 := ha.2.2
                                  have hb0 := hb.1; have hb1 := hb.2.1; have hb2 := hb.2.2
                                  unfold FpCanon at ha0 ha1 ha2 hb0 hb1 hb2
                                  refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, P3EF3.sub a b :: tl,
                                    hRem2, ?_, by simp, ?_, h1, p3FnBody_30, p3FnOps_30, _, cert_p3_fn30, ?_, decode_p3FnBody_30, ?_⟩
                                  · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, hop6c, hop6d, hop6e, ↓reduceIte]
                                    simp only [hop6f, ↓reduceIte, hget]; simp only [List.cons_append]
                                  · intro e he; rcases List.mem_cons.mp he with rfl | he'
                                    · exact p3ef3_sub_canon a b
                                    · exact hInv e (List.mem_cons_of_mem _ he')
                                  · rw [hOp0, hop6f]; exact p3FnLookup_of_hasTable htbl p3FnLookup_30
                                  · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw, kb.toNat,
                                      h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, by omega, ?_, hdGe, h3kLe, hc0, hc1, hc2,
                                      p3_canon_fits ha.1, p3_canon_fits ha.2.1, p3_canon_fits ha.2.2,
                                      p3_canon_fits hb.1, p3_canon_fits hb.2.1, p3_canon_fits hb.2.2,
                                      p3_canon_sub_fits ha.1 hb.1, p3_canon_sub_add_2P_fits ha.1 hb.1, by omega,
                                      p3_canon_sub_fits ha.2.1 hb.2.1, p3_canon_sub_add_2P_fits ha.2.1 hb.2.1, by omega,
                                      p3_canon_sub_fits ha.2.2 hb.2.2, p3_canon_sub_add_2P_fits ha.2.2 hb.2.2, by omega, rfl, rfl⟩
                                    change (pushP3EF3List ((a :: tl) ++ initEf) baseRaw).length < 256 ^ 9
                                    rw [pushP3EF3List_length, hbLen]; omega
                                | [] => simp at hadd1
                              · cases hCheck
                          · simp only [hop6f, ↓reduceIte] at hCheck
                            by_cases hop70 : op = 0x70
                            · simp only [hop70, ↓reduceIte] at hCheck
                              cases rest0 with
                              | nil => cases hCheck
                              | cons kb rest =>
                                have hcond70 :
                                    remList = rest ∧ depth' = (added ++ initEf).length ∧ topU64' = false ∧ opCost = 47 ∧
                                    initEf.length + 1 ≤ (added ++ initEf).length ∧ kb.toNat < 128 ∧
                                    slotBase ≤ kb.toNat ∧
                                    (kb.toNat < (added ++ initEf).length + slotBase) ∧
                                    (topU64 = true → 0 < (added ++ initEf).length + slotBase - 1 - kb.toNat) ∧
                                    (added ++ initEf).length < 10000 := by
                                  cases topU64 with
                                  | false =>
                                    dsimp only at hCheck
                                    simp only [Bool.false_eq_true, ↓reduceIte] at hCheck
                                    split at hCheck
                                    · rename_i hcond
                                      simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                                      rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                      rcases hcond with ⟨⟨⟨⟨hd1, hk128⟩, hkLo⟩, hkHi⟩, hdLt⟩
                                      exact ⟨rfl, rfl, rfl, rfl, hd1, hk128, hkLo, hkHi, fun h => Bool.noConfusion h, hdLt⟩
                                    · cases hCheck
                                  | true =>
                                    dsimp only at hCheck
                                    simp only [↓reduceIte] at hCheck
                                    split at hCheck
                                    · rename_i hcond
                                      simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                                      rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                      rcases hcond with ⟨⟨⟨⟨hd1, hk128⟩, hkLo⟩, hkHi⟩, hdLt⟩
                                      exact ⟨rfl, rfl, rfl, rfl, hd1, hk128, hkLo, by omega, fun _ => by omega, hdLt⟩
                                    · cases hCheck
                                rcases hcond70 with ⟨rfl, rfl, rfl, rfl, hd1, hk128, hkLo, hkHi, hpos, hdLt⟩
                                obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                                obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
                                have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                                match added with
                                | a :: tl =>
                                  obtain ⟨hi, hdGe, h3kLe, hc0, hc1, hc2⟩ := dag_slot_lookup hbLen hsb hkLo hkHi
                                  let b := ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]'hi
                                  have hb : b.canonical := p3DagStackInv_get_canon hInv _ hi hpos
                                  have haBounds : 0 ≤ a.c0 ∧ a.c0 < (2 ^ 64 : Int) ∧ FpCanon a.c1 ∧ FpCanon a.c2 := by
                                    cases topU64 with
                                    | false =>
                                      have ha : a.canonical := hInv a List.mem_cons_self
                                      exact ⟨ha.1.1, Int.lt_trans ha.1.2 (by unfold P pGoldilocks; decide), ha.2.1, ha.2.2⟩
                                    | true => exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1⟩
                                  have hrestCanon : ∀ e ∈ tl ++ initEf, e.canonical := by
                                    cases topU64 with
                                    | false => intro e he; exact hInv e (List.mem_cons_of_mem _ he)
                                    | true => exact hInv.2.2.2.2
                                  have hget : ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]? = some b :=
                                    List.getElem?_eq_getElem hi
                                  have hs0 := dag_u64_sub_pre hb.1 haBounds.1 haBounds.2.1
                                  have hs1 := dag_u64_sub_pre hb.2.1 haBounds.2.2.1.1 (Int.lt_trans haBounds.2.2.1.2 (by unfold P pGoldilocks; decide))
                                  have hs2 := dag_u64_sub_pre hb.2.2 haBounds.2.2.2.1 (Int.lt_trans haBounds.2.2.2.2 (by unfold P pGoldilocks; decide))
                                  refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, P3EF3.sub b a :: tl,
                                    hRem2, ?_, by simp, ?_, h1, p3FnBody_32, p3FnOps_32, _, cert_p3_fn32, ?_, decode_p3FnBody_32, ?_⟩
                                  · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, hop6c, hop6d, hop6e, hop6f, ↓reduceIte]
                                    simp only [hop70, ↓reduceIte, hget]; simp only [List.cons_append]
                                  · intro e he; rcases List.mem_cons.mp he with rfl | he'
                                    · exact p3ef3_sub_canon b a
                                    · exact hrestCanon e he'
                                  · rw [hOp0, hop70]; exact p3FnLookup_of_hasTable htbl p3FnLookup_32
                                  · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw, kb.toNat,
                                      h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, by omega, ?_, hdGe, h3kLe, hc0, hc1, hc2,
                                      hs0.1, hs1.1, hs2.1, hs0.2.1, hs1.2.1, hs2.2.1,
                                      hs0.2.2.1, hs0.2.2.2.1, hs0.2.2.2.2,
                                      hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2,
                                      hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2, rfl, rfl⟩
                                    change (pushP3EF3List ((a :: tl) ++ initEf) baseRaw).length < 256 ^ 9
                                    rw [pushP3EF3List_length, hbLen]; omega
                                | [] => simp at hadd1
                            · simp only [hop70, ↓reduceIte] at hCheck
                              by_cases hop71 : op = 0x71
                              · simp only [hop71, ↓reduceIte] at hCheck
                                cases rest0 with
                                | nil => cases hCheck
                                | cons kb rest =>
                                  dsimp only at hCheck
                                  split at hCheck
                                  · rename_i hcond
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
                                    rcases hCheck with ⟨rfl, rfl, rfl, rfl⟩
                                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
                                    rcases hcond with ⟨⟨⟨⟨⟨hd1, hk128⟩, hkLo⟩, hkHi⟩, htopF⟩, hdLt⟩
                                    subst htopF
                                    obtain ⟨h1, hOp0, hRem1⟩ := dag_ba_cons hbs
                                    obtain ⟨h2, hArg0, hRem2⟩ := dag_ba_cons hRem1
                                    have hadd1 : 1 ≤ added.length := by simp at hd1; omega
                                    match added with
                                    | a :: tl =>
                                      have ha : a.canonical := hInv a List.mem_cons_self
                                      obtain ⟨hi, hdGe, h3kLe, hc0, hc1, hc2⟩ := dag_slot_lookup hbLen hsb hkLo hkHi
                                      let b := ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]'hi
                                      have hb : b.canonical := hInv b (List.getElem_mem hi)
                                      have hget : ((a :: tl) ++ initEf)[((a :: tl) ++ initEf).length + slotBase - 1 - kb.toNat]? = some b :=
                                        List.getElem?_eq_getElem hi
                                      refine ⟨(stream.extract 1 stream.size).extract 1 (stream.extract 1 stream.size).size, P3EF3.mul a b :: tl,
                                        hRem2, ?_, by simp, ?_, h1, p3FnBody_44, p3FnOps_44, _, cert_p3_fn44, ?_, decode_p3FnBody_44, ?_⟩
                                      · simp only [p3DagEvalStepList, hop64, hop65, hop66, hop67, hop68, hop69, hop6a, hop6b, hop6c, hop6d, hop6e, hop6f, hop70, ↓reduceIte]
                                        simp only [hop71, ↓reduceIte, hget]; simp only [List.cons_append]
                                      · intro e he; rcases List.mem_cons.mp he with rfl | he'
                                        · exact p3ef3_mul_canon a b
                                        · exact hInv e (List.mem_cons_of_mem _ he')
                                      · rw [hOp0, hop71]; exact p3FnLookup_of_hasTable htbl p3FnLookup_44
                                      · refine ⟨hcfg, htbl, rfl, rfl, rfl, stream.extract 1 stream.size, a, b, pushP3EF3List (tl ++ initEf) baseRaw, kb.toNat,
                                          h2, by rw [hArg0]; exact dag_decode_u8_lt128 kb hk128, by omega, ?_, hdGe, h3kLe, hc0, hc1, hc2,
                                          ha, hb, rfl, rfl⟩
                                        change (pushP3EF3List ((a :: tl) ++ initEf) baseRaw).length < 256 ^ 9
                                        rw [pushP3EF3List_length, hbLen]; omega
                                    | [] => simp at hadd1
                                  · cases hCheck
                              · simp only [hop71, ↓reduceIte] at hCheck
                                cases hCheck

end

/-- **Universal DAG Stream Soundness Theorem (with suffix preservation):**
    For ANY concrete DAG stream statically verified by `p3DagStaticCheckList`, the pure typed
    evaluator `p3DagEvalList` produces `added' ++ initEf` with exact depth, preserves
    `P3DagStackInv`, and witnesses a full `P3DagStreamRun` certificate for `fn[88]`. -/
theorem p3DagStreamRun_of_staticCheck
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray)
    (slotBase fpMax : Nat) (fpVals : Nat → Option Int) (baseRaw : List ByteArray)
    (hBase : P3DagBaseInv slotBase fpMax fpVals baseRaw)
    (fuel : Nat) (stream : ByteArray) (added initEf : List P3EF3) (topU64 topU64' : Bool)
    (depth' loopCost : Nat)
    (hInv : P3DagStackInv topU64 (added ++ initEf))
    (hCheck : p3DagStaticCheckList slotBase fpMax initEf.length fuel stream.data.toList (added ++ initEf).length topU64 =
      some (depth', topU64', loopCost)) :
    ∃ added' : List P3EF3,
      p3DagEvalList slotBase fpVals fuel stream.data.toList (added ++ initEf) = some (added' ++ initEf) ∧
      (added' ++ initEf).length = depth' ∧
      P3DagStackInv topU64' (added' ++ initEf) ∧
      P3DagStreamRun tx idx cfg fn alt stream
        (pushP3EF3List (added ++ initEf) baseRaw)
        (pushP3EF3List (added' ++ initEf) baseRaw) loopCost := by
  induction fuel generalizing stream added topU64 depth' topU64' loopCost with
  | zero => cases hCheck
  | succ f ih =>
    unfold p3DagStaticCheckList at hCheck
    cases hs : p3DagStepCheckList slotBase fpMax initEf.length stream.data.toList (added ++ initEf).length topU64 with
    | none => rw [hs] at hCheck; cases hCheck
    | some r =>
      rcases r with ⟨remList, d1, t1, opCost⟩
      rw [hs] at hCheck
      obtain ⟨remOut, add1, hRemList, he1, hlen1, hinv1, hdisp1⟩ :=
        p3DagStep_sound tx idx cfg hcfg fn htbl alt slotBase fpMax fpVals baseRaw hBase
          stream stream.data.toList rfl remList added initEf topU64 t1 d1 opCost hInv hs
      cases remList with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
        rcases hCheck with ⟨rfl, rfl, rfl⟩
        have hremE : remOut = ByteArray.empty := dag_ba_eq_empty_of_nil hRemList
        rw [hremE] at hdisp1
        refine ⟨add1, ?_, hlen1, hinv1, P3DagStreamRun.last stream _ _ opCost hdisp1⟩
        unfold p3DagEvalList; rw [he1]
      | cons b tl =>
        dsimp only at hCheck
        by_cases hlt : (b :: tl).length < 256 ^ 10
        · simp only [hlt, ↓reduceIte] at hCheck
          cases hrec : p3DagStaticCheckList slotBase fpMax initEf.length f (b :: tl) d1 t1 with
          | none => rw [hrec] at hCheck; cases hCheck
          | some r2 =>
            rcases r2 with ⟨dEnd, tEnd, restCost⟩
            rw [hrec] at hCheck
            simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
            rcases hCheck with ⟨rfl, rfl, rfl⟩
            rw [← hRemList, ← hlen1] at hrec
            obtain ⟨addEnd, heEnd, hlenEnd, hinvEnd, hrunEnd⟩ :=
              ih remOut add1 t1 tEnd dEnd restCost hinv1 hrec
            have hRemSz : remOut.size = (b :: tl).length := by
              change remOut.data.toList.length = (b :: tl).length; rw [hRemList]
            refine ⟨addEnd, ?_, hlenEnd, hinvEnd,
              P3DagStreamRun.step stream remOut _ _ _ opCost restCost (by simp [hRemSz]) (by omega) hdisp1 hrunEnd⟩
            unfold p3DagEvalList; rw [he1]; dsimp only; rw [← hRemList]; exact heEnd
        · simp only [hlt, ↓reduceIte] at hCheck; cases hCheck

/-- Multi-chunk `P3DagStreamRun` chain predicate (matching `RoleCode` `fn[0]`). -/
inductive P3DagChainRun (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) :
    List ByteArray → List ByteArray → List ByteArray → Nat → Prop where
  | nil {s} : P3DagChainRun tx idx cfg fn alt [] s s 0
  | cons {ch chs s0 s1 s2 c1 c2} :
      P3DagStreamRun tx idx cfg fn alt ch s0 s1 c1 →
      P3DagChainRun tx idx cfg fn alt chs s1 s2 c2 →
      P3DagChainRun tx idx cfg fn alt (ch :: chs) s0 s2 ((5 + c1) + c2)

/-- Multi-chunk soundness theorem for `p3DagStaticCheckChunks` (with suffix preservation). -/
theorem p3DagChainRun_of_staticCheckChunks
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray)
    (slotBase fpMax : Nat) (fpVals : Nat → Option Int) (baseRaw : List ByteArray)
    (hBase : P3DagBaseInv slotBase fpMax fpVals baseRaw)
    (fuel : Nat) (chunks : List ByteArray) (added initEf : List P3EF3) (topU64 topU64' : Bool)
    (depth' totalCost : Nat)
    (hInv : P3DagStackInv topU64 (added ++ initEf))
    (hCheck : p3DagStaticCheckChunks slotBase fpMax initEf.length fuel chunks (added ++ initEf).length topU64 =
      some (depth', topU64', totalCost)) :
    ∃ added' : List P3EF3,
      p3DagEvalChunks slotBase fpVals fuel chunks (added ++ initEf) = some (added' ++ initEf) ∧
      (added' ++ initEf).length = depth' ∧
      P3DagStackInv topU64' (added' ++ initEf) ∧
      P3DagChainRun tx idx cfg fn alt chunks
        (pushP3EF3List (added ++ initEf) baseRaw)
        (pushP3EF3List (added' ++ initEf) baseRaw) totalCost := by
  induction chunks generalizing added topU64 depth' topU64' totalCost with
  | nil =>
    simp only [p3DagStaticCheckChunks, Option.some.injEq, Prod.mk.injEq] at hCheck
    rcases hCheck with ⟨rfl, rfl, rfl⟩
    exact ⟨added, rfl, rfl, hInv, P3DagChainRun.nil⟩
  | cons ch chs ih =>
    unfold p3DagStaticCheckChunks at hCheck
    cases h1 : p3DagStaticCheckList slotBase fpMax initEf.length fuel ch.data.toList (added ++ initEf).length topU64 with
    | none => rw [h1] at hCheck; cases hCheck
    | some r1 =>
      rcases r1 with ⟨d1, t1, c1⟩
      rw [h1] at hCheck; dsimp only at hCheck
      cases h2 : p3DagStaticCheckChunks slotBase fpMax initEf.length fuel chs d1 t1 with
      | none => rw [h2] at hCheck; cases hCheck
      | some r2 =>
        rcases r2 with ⟨d2, t2, c2⟩
        rw [h2] at hCheck; dsimp only at hCheck
        simp only [Option.some.injEq, Prod.mk.injEq] at hCheck
        rcases hCheck with ⟨rfl, rfl, rfl⟩
        obtain ⟨add1, he1, hlen1, hinv1, hrun1⟩ :=
          p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt slotBase fpMax fpVals baseRaw hBase
            fuel ch added initEf topU64 t1 d1 c1 hInv h1
        rw [← hlen1] at h2
        obtain ⟨add2, he2, hlen2, hinv2, hrun2⟩ := ih add1 t1 t2 d2 c2 hinv1 h2
        refine ⟨add2, ?_, hlen2, hinv2, P3DagChainRun.cons hrun1 hrun2⟩
        unfold p3DagEvalChunks; rw [he1]; exact he2

/-! ## 4. Concrete Static Verification of ALL 16 `ROLE_CODE` (`fn[0]`) DAG Chunks -/

/-- The 16 concrete AIR constraint DAG chunks embedded in `fn[0]` (`ROLE_CODE`, constraints `[0, 24)`). -/
def p3Fn0DagChunks : List ByteArray :=
  [p3OpPushData (p3Fn0_c7[11]), p3OpPushData (p3Fn0_c7[14]),
   p3OpPushData (p3Fn0_c8[0]),  p3OpPushData (p3Fn0_c8[3]),
   p3OpPushData (p3Fn0_c9[0]),  p3OpPushData (p3Fn0_c9[3]),
   p3OpPushData (p3Fn0_c10[0]), p3OpPushData (p3Fn0_c10[3]),
   p3OpPushData (p3Fn0_c11[0]), p3OpPushData (p3Fn0_c11[3]),
   p3OpPushData (p3Fn0_c12[0]), p3OpPushData (p3Fn0_c12[3]),
   p3OpPushData (p3Fn0_c13[0]), p3OpPushData (p3Fn0_c13[3]),
   p3OpPushData (p3Fn0_c14[0]), p3OpPushData (p3Fn0_c14[3])]

private theorem p3Fn0Dag_chk0  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c7[11])).data.toList 47 false = some (62, false, 1565) := by decide
private theorem p3Fn0Dag_chk1  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c7[14])).data.toList 62 false = some (76, false, 1888) := by decide
private theorem p3Fn0Dag_chk2  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c8[0])).data.toList  76 false = some (90, false, 1833) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk3  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c8[3])).data.toList  90 false = some (92, false, 2635) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk4  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c9[0])).data.toList  92 false = some (91, false, 2582) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk5  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c9[3])).data.toList  91 false = some (95, false, 1966) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk6  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c10[0])).data.toList 95 false = some (93, false, 1994) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk7  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c10[3])).data.toList 93 false = some (94, false, 1881) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk8  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c11[0])).data.toList 94 false = some (92, false, 1928) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk9  : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c11[3])).data.toList 92 false = some (95, false, 1703) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk10 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c12[0])).data.toList 95 false = some (94, false, 2011) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk11 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c12[3])).data.toList 94 false = some (93, false, 2019) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk12 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c13[0])).data.toList 93 false = some (93, false, 1647) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk13 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c13[3])).data.toList 93 false = some (92, false, 1707) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk14 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c14[0])).data.toList 92 false = some (94, false, 1766) := by decide
set_option maxRecDepth 8192 in
private theorem p3Fn0Dag_chk15 : p3DagStaticCheckList 1 0 47 50 (p3OpPushData (p3Fn0_c14[3])).data.toList 94 false = some (91, false, 324)  := by decide

/-- Exact constant CashVM step cost of all 16 `ROLE_CODE` AIR DAG chunks (`fn[88]` × 16). -/
def p3Fn0DagCost : Nat := 29529

set_option maxRecDepth 8192 in
theorem p3Fn0Dag_staticCheck :
    p3DagStaticCheckChunks 1 0 47 50 p3Fn0DagChunks 47 false = some (91, false, p3Fn0DagCost) := by
  unfold p3Fn0DagChunks p3DagStaticCheckChunks
  simp only [p3Fn0Dag_chk0, p3Fn0Dag_chk1, p3Fn0Dag_chk2, p3Fn0Dag_chk3,
             p3Fn0Dag_chk4, p3Fn0Dag_chk5, p3Fn0Dag_chk6, p3Fn0Dag_chk7,
             p3Fn0Dag_chk8, p3Fn0Dag_chk9, p3Fn0Dag_chk10, p3Fn0Dag_chk11,
             p3Fn0Dag_chk12, p3Fn0Dag_chk13, p3Fn0Dag_chk14, p3Fn0Dag_chk15]
  rfl

/-- Pure mathematical evaluation of `fn[0]`'s 16 AIR constraint DAG chunks (constraints `[0, 24)`):
    returns the final canonical `P3EF3` accumulator `air0`. -/
def p3Fn0Air0Eval (initEf47 : List P3EF3) : P3EF3 :=
  match p3DagEvalChunks 1 (fun _ => none) 50 p3Fn0DagChunks initEf47 with
  | some (air0 :: _) => air0
  | _ => P3EF3.zero

/-- **Concrete 16-Chunk `ROLE_CODE` AIR DAG Closure Theorem:**
    Eliminates the `P3DagChainRun` existential in `Plonky3D28CertRoleCode.lean` completely! -/
theorem p3Fn0Dag_certified_run
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray)
    (midEf45 : List P3EF3) (m4 alpha : P3EF3) (aux24 codeBlob : ByteArray)
    (hMidLen : midEf45.length = 45)
    (hMidCan : ∀ e ∈ midEf45, e.canonical) (hm4 : m4.canonical) (halpha : alpha.canonical) :
    let initEf47 := midEf45 ++ [m4, alpha]
    ∃ nips : List ByteArray,
      nips.length = 129 ∧
      (p3Fn0Air0Eval initEf47).canonical ∧
      P3DagChainRun tx idx cfg fn alt p3Fn0DagChunks
        (pushP3EF3List midEf45 [] ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob]))
        (pushP3EF3 (p3Fn0Air0Eval initEf47)
          (nips ++ pushP3EF3List midEf45 [] ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob])))
        p3Fn0DagCost := by
  intro initEf47
  have hBase : P3DagBaseInv 1 0 (fun _ => none) [aux24, codeBlob] :=
    ⟨by decide, by decide, rfl, by simp, fun _ h1 h0 => by omega⟩
  have hInitLen : initEf47.length = 47 := by simp [initEf47, hMidLen]
  have hInitCan : ∀ e ∈ initEf47, e.canonical := by
    intro e he
    rcases List.mem_append.mp he with he' | he'
    · exact hMidCan e he'
    · rcases List.mem_cons.mp he' with rfl | he''
      · exact hm4
      · rcases List.mem_cons.mp he'' with rfl | hnil
        · exact halpha
        · cases hnil
  have hChk : p3DagStaticCheckChunks 1 0 initEf47.length 50 p3Fn0DagChunks ([] ++ initEf47).length false =
      some (91, false, p3Fn0DagCost) := by
    simpa [hInitLen] using p3Fn0Dag_staticCheck
  obtain ⟨added, hEval, hEndLen, hEndInv, hChain⟩ :=
    p3DagChainRun_of_staticCheckChunks tx idx cfg hcfg fn htbl alt 1 0 (fun _ => none) [aux24, codeBlob]
      hBase 50 p3Fn0DagChunks [] initEf47 false false 91 p3Fn0DagCost hInitCan hChk
  have hAddLen : added.length = 44 := by simp [hInitLen] at hEndLen; omega
  match added with
  | [] => simp at hAddLen
  | air0 :: nipsEf =>
    have hNipsLen : nipsEf.length = 43 := by simp at hAddLen; omega
    have hair0Eq : p3Fn0Air0Eval initEf47 = air0 := by
      unfold p3Fn0Air0Eval
      simp only [List.nil_append, List.cons_append] at hEval
      rw [hEval]
    have hair0Can : air0.canonical := hEndInv air0 (by simp)
    have hPushEq : ∀ (xs : List P3EF3) (base : List ByteArray),
        pushP3EF3List xs base = pushP3EF3List xs [] ++ base := by
      intro xs base
      induction xs with
      | nil => rfl
      | cons a tl ih => simp only [pushP3EF3List, pushP3EF3, List.cons_append, ih]
    have hInEq : pushP3EF3List ([] ++ initEf47) [aux24, codeBlob] =
        pushP3EF3List midEf45 [] ++ pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob]) := by
      simp only [List.nil_append, initEf47, pushP3EF3List_append_eq, pushP3EF3List]
      exact hPushEq midEf45 _
    have hOutEq : pushP3EF3List ((air0 :: nipsEf) ++ initEf47) [aux24, codeBlob] =
        pushP3EF3 air0 (pushP3EF3List nipsEf [] ++ pushP3EF3List midEf45 [] ++
          pushP3EF3 m4 (pushP3EF3 alpha [aux24, codeBlob])) := by
      simp only [List.cons_append, pushP3EF3List, pushP3EF3List_append_eq]
      rw [hPushEq nipsEf _, show initEf47 = midEf45 ++ [m4, alpha] from rfl,
          pushP3EF3List_append_eq, pushP3EF3List, pushP3EF3List, pushP3EF3List,
          hPushEq midEf45 _, List.append_assoc]
    refine ⟨pushP3EF3List nipsEf [], ?_, by rw [hair0Eq]; exact hair0Can, ?_⟩
    · rw [pushP3EF3List_length, hNipsLen]; rfl
    · rw [hair0Eq, ← hInEq, ← hOutEq]
      exact hChain

/-! ## 5. Concrete Static Verification of ALL 5 `ROLE_HEAD` (`fn[1]`) DAG Chunks -/

/-- The 5 concrete AIR constraint DAG chunks embedded in `fn[1]` (`ROLE_HEAD`, constraints `[24, 53)`). -/
def p3Fn1Dag0 : ByteArray := ByteArray.mk #[0x64, 0x08, 0x71, 0x09, 0x64, 0x09, 0x71, 0x1a, 0x64, 0x12, 0x6f, 0x0a, 0x71, 0x16, 0x6e, 0x0a, 0x70, 0x1b, 0x71, 0x2c, 0x71, 0x02, 0x64, 0x13, 0x6f, 0x0b, 0x71, 0x16, 0x6e, 0x0b, 0x70, 0x1c, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x14, 0x6f, 0x0c, 0x71, 0x16, 0x6e, 0x0c, 0x70, 0x1d, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x15, 0x6f, 0x0d, 0x71, 0x16, 0x6e, 0x0d, 0x70, 0x1e, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0a, 0x6f, 0x12, 0x71, 0x16, 0x6e, 0x12]
def p3Fn1Dag1 : ByteArray := ByteArray.mk #[0x70, 0x1f, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0b, 0x6f, 0x13, 0x71, 0x16, 0x6e, 0x13, 0x70, 0x20, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0c, 0x6f, 0x14, 0x71, 0x16, 0x6e, 0x14, 0x70, 0x21, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0d, 0x6f, 0x15, 0x71, 0x16, 0x6e, 0x15, 0x70, 0x22, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x09, 0x71, 0x16, 0x66, 0x01, 0x70, 0x16, 0x6b, 0x71, 0x05, 0x68, 0x71, 0x02, 0x66, 0x01, 0x70, 0x1a, 0x71, 0x06, 0x68, 0x71, 0x02]
def p3Fn1Dag2 : ByteArray := ByteArray.mk #[0x66, 0x01, 0x6f, 0x09, 0x71, 0x1a, 0x70, 0x2b, 0x71, 0x08, 0x68, 0x71, 0x02, 0x64, 0x2d, 0x71, 0x16, 0x71, 0x05, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0e, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0f, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x10, 0x68, 0x71, 0x02, 0x67, 0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76, 0x70, 0x11, 0x71, 0x06, 0x68, 0x71, 0x02, 0x65, 0x01, 0x70, 0x0a, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x02, 0x70, 0x0b]
def p3Fn1Dag3 : ByteArray := ByteArray.mk #[0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x03, 0x70, 0x0c, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x04, 0x70, 0x0d, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x67, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x70, 0x0a, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x70, 0x0b, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x70, 0x0c, 0x71, 0x07, 0x68]
def p3Fn1Dag4 : ByteArray := ByteArray.mk #[0x71, 0x02, 0x67, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x70, 0x0d, 0x71, 0x07, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x12, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x13, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x14, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x15, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x16, 0x68]

def p3Fn1DagChunks : List ByteArray :=
  [p3Fn1Dag0, p3Fn1Dag1, p3Fn1Dag2, p3Fn1Dag3, p3Fn1Dag4]

private theorem p3Fn1Dag_chk0 : p3DagStaticCheckList 2 4 42 50 p3Fn1Dag0.data.toList 42 false = some (46, false, 2319) := by decide
private theorem p3Fn1Dag_chk1 : p3DagStaticCheckList 2 4 42 50 p3Fn1Dag1.data.toList 46 false = some (45, false, 2432) := by decide
private theorem p3Fn1Dag_chk2 : p3DagStaticCheckList 2 4 42 50 p3Fn1Dag2.data.toList 45 false = some (46, false, 2162) := by decide
private theorem p3Fn1Dag_chk3 : p3DagStaticCheckList 2 4 42 50 p3Fn1Dag3.data.toList 46 false = some (45, false, 1784) := by decide
private theorem p3Fn1Dag_chk4 : p3DagStaticCheckList 2 4 42 50 p3Fn1Dag4.data.toList 45 false = some (45, false, 1438) := by decide

/-- Exact constant CashVM step cost of all 5 `ROLE_HEAD` AIR DAG chunks (`2319+2432+2162+1784+1438`). -/
def p3Fn1DagCost : Nat := 10135

/-- Lookup table for the 4 public-value `Fp` slots (`1..4`) in `ROLE_HEAD` (`fn[1]`). -/
def p3Fn1FpVals (u0 u1 u2 u3 : Int) : Nat → Option Int
  | 1 => some u0
  | 2 => some u1
  | 3 => some u2
  | 4 => some u3
  | _ => none

/-- Pure mathematical evaluation of `fn[1]`'s 5 AIR constraint DAG chunks (constraints `[24, 53)`):
    returns the final canonical `P3EF3` accumulator `air1`. -/
def p3Fn1Air1Eval (u0 u1 u2 u3 : Int) (initEf42 : List P3EF3) : P3EF3 :=
  match p3DagEvalChunks 2 (p3Fn1FpVals u0 u1 u2 u3) 50 p3Fn1DagChunks initEf42 with
  | some (air1 :: _) => air1
  | _ => P3EF3.zero

/-- **Concrete 5-Chunk `ROLE_HEAD` AIR DAG Closure Theorem:**
    Eliminates the `P3Fn1AirDagRun` existential in `Plonky3D28CertRoleHead.lean` completely! -/
theorem p3Fn1Dag_certified_run
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray)
    (u0 u1 u2 u3 : Int) (f2 : ByteArray) (initEf42 : List P3EF3)
    (hu0 : 0 ≤ u0 ∧ u0 < (2 ^ 64 : Int)) (hu1 : 0 ≤ u1 ∧ u1 < (2 ^ 64 : Int))
    (hu2 : 0 ≤ u2 ∧ u2 < (2 ^ 64 : Int)) (hu3 : 0 ≤ u3 ∧ u3 < (2 ^ 64 : Int))
    (hLen : initEf42.length = 42) (hCan : ∀ e ∈ initEf42, e.canonical) :
    let base5 := [encodeScriptNum u3, encodeScriptNum u2, encodeScriptNum u1, encodeScriptNum u0, f2]
    let sIn := pushP3EF3List initEf42 base5
    let air1 := p3Fn1Air1Eval u0 u1 u2 u3 initEf42
    ∃ (temps6 : List ByteArray) (s1 s2 s3 s4 : List ByteArray),
      air1.canonical ∧ temps6.length = 6 ∧
      p3Fn1DagCost = 2319 + 2432 + 2162 + 1784 + 1438 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag0 sIn s1 2319 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag1 s1 s2 2432 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag2 s2 s3 2162 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag3 s3 s4 1784 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag4 s4 (pushP3EF3 air1 (temps6 ++ sIn)) 1438 := by
  intro base5 sIn air1
  have hBase : P3DagBaseInv 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 := by
    refine ⟨by decide, by decide, rfl, by simp [base5], ?_⟩
    intro k hk1 hk4
    have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hkcases with rfl | rfl | rfl | rfl
    · exact ⟨u0, rfl, hu0.1, hu0.2, rfl⟩
    · exact ⟨u1, rfl, hu1.1, hu1.2, rfl⟩
    · exact ⟨u2, rfl, hu2.1, hu2.2, rfl⟩
    · exact ⟨u3, rfl, hu3.1, hu3.2, rfl⟩
  have hc0 : p3DagStaticCheckList 2 4 initEf42.length 50 p3Fn1Dag0.data.toList ([] ++ initEf42).length false = some (46, false, 2319) := by
    simpa [hLen] using p3Fn1Dag_chk0
  obtain ⟨a1, he1, hl1, hi1, hr1⟩ :=
    p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 hBase
      50 p3Fn1Dag0 [] initEf42 false false 46 2319 hCan hc0
  have hc1 : p3DagStaticCheckList 2 4 initEf42.length 50 p3Fn1Dag1.data.toList (a1 ++ initEf42).length false = some (45, false, 2432) := by
    rw [hLen, hl1]; exact p3Fn1Dag_chk1
  obtain ⟨a2, he2, hl2, hi2, hr2⟩ :=
    p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 hBase
      50 p3Fn1Dag1 a1 initEf42 false false 45 2432 hi1 hc1
  have hc2 : p3DagStaticCheckList 2 4 initEf42.length 50 p3Fn1Dag2.data.toList (a2 ++ initEf42).length false = some (46, false, 2162) := by
    rw [hLen, hl2]; exact p3Fn1Dag_chk2
  obtain ⟨a3, he3, hl3, hi3, hr3⟩ :=
    p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 hBase
      50 p3Fn1Dag2 a2 initEf42 false false 46 2162 hi2 hc2
  have hc3 : p3DagStaticCheckList 2 4 initEf42.length 50 p3Fn1Dag3.data.toList (a3 ++ initEf42).length false = some (45, false, 1784) := by
    rw [hLen, hl3]; exact p3Fn1Dag_chk3
  obtain ⟨a4, he4, hl4, hi4, hr4⟩ :=
    p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 hBase
      50 p3Fn1Dag3 a3 initEf42 false false 45 1784 hi3 hc3
  have hc4 : p3DagStaticCheckList 2 4 initEf42.length 50 p3Fn1Dag4.data.toList (a4 ++ initEf42).length false = some (45, false, 1438) := by
    rw [hLen, hl4]; exact p3Fn1Dag_chk4
  obtain ⟨a5, he5, hl5, hi5, hr5⟩ :=
    p3DagStreamRun_of_staticCheck tx idx cfg hcfg fn htbl alt 2 4 (p3Fn1FpVals u0 u1 u2 u3) base5 hBase
      50 p3Fn1Dag4 a4 initEf42 false false 45 1438 hi4 hc4
  have ha5Len : a5.length = 3 := by simp [hLen] at hl5; omega
  match a5 with
  | [] => simp at ha5Len
  | air1v :: tempsEf =>
    have hTempsLen : tempsEf.length = 2 := by simp at ha5Len; omega
    have hair1Eq : air1 = air1v := by
      dsimp only [air1, p3Fn1Air1Eval, p3Fn1DagChunks, p3DagEvalChunks]
      simp only [List.nil_append] at he1
      simp only [he1, he2, he3, he4, he5]
      rfl
    have hair1Can : air1v.canonical := hi5 air1v (by simp)
    have hPushEq : ∀ (xs : List P3EF3) (base : List ByteArray),
        pushP3EF3List xs base = pushP3EF3List xs [] ++ base := by
      intro xs base
      induction xs with
      | nil => rfl
      | cons a tl ih => simp only [pushP3EF3List, pushP3EF3, List.cons_append, ih]
    have hOutEq : pushP3EF3List ((air1v :: tempsEf) ++ initEf42) base5 =
        pushP3EF3 air1v (pushP3EF3List tempsEf [] ++ sIn) := by
      simp only [List.cons_append, pushP3EF3List, pushP3EF3List_append_eq]
      rw [hPushEq tempsEf sIn]
    refine ⟨pushP3EF3List tempsEf [], _, _, _, _, by rw [hair1Eq]; exact hair1Can,
            by rw [pushP3EF3List_length, hTempsLen]; rfl, rfl, hr1, hr2, hr3, hr4, ?_⟩
    rw [hair1Eq, ← hOutEq]
    exact hr5

end CashVM.Plonky3D28Cert
