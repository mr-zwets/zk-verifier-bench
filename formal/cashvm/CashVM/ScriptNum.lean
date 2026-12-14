/-!
# CashVM.ScriptNum

Exact BCH 2026 minimally-encoded signed-magnitude BigInt representation
(`ByteArray` ↔ `Int`), matching Bitcoin Cash consensus and `@bitauth/libauth`.

All algebraic round-trip and minimality theorems are machine-checked by the
Lean 4 kernel with zero `sorry`.
-/

namespace CashVM

/-- Little-endian unsigned base-256 encoding of a natural number (minimal, no trailing zero). -/
def encodeNatLE (n : Nat) : List UInt8 :=
  if h : n = 0 then
    []
  else
    UInt8.ofNat (n % 256) :: encodeNatLE (n / 256)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Little-endian unsigned base-256 decoding of a byte list. -/
def decodeNatLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeNatLE bs

/-- Append the BCH sign-magnitude encoding to a non-empty minimal magnitude list. -/
def attachSign (neg : Bool) : List UInt8 → List UInt8
  | [] => []
  | [b] =>
    if b.toNat ≥ 128 then
      [b, if neg then (0x80 : UInt8) else (0x00 : UInt8)]
    else
      [if neg then UInt8.ofNat (b.toNat + 128) else b]
  | b :: b' :: bs => b :: attachSign neg (b' :: bs)

/-- Split a BCH script-number byte list into `(isNegative, magnitudeBytes)`. -/
def splitSign : List UInt8 → Bool × List UInt8
  | [] => (false, [])
  | [b] => (b.toNat ≥ 128, [UInt8.ofNat (b.toNat % 128)])
  | b :: b' :: bs =>
    let r := splitSign (b' :: bs)
    (r.1, b :: r.2)

/-- Encode an arbitrary-precision `Int` into a BCH minimally-encoded byte list. -/
def encodeScriptNumBytes (z : Int) : List UInt8 :=
  match z with
  | Int.ofNat 0 => []
  | Int.ofNat (n + 1) => attachSign false (encodeNatLE (n + 1))
  | Int.negSucc n => attachSign true (encodeNatLE (n + 1))

/-- Decode a byte list as a BCH signed-magnitude integer (without checking minimality). -/
def decodeScriptNumBytes (bs : List UInt8) : Int :=
  let (neg, mag) := splitSign bs
  let m := decodeNatLE mag
  if neg then -(m : Int) else (m : Int)

/-- BCH minimal-encoding predicate on a byte list (CScriptNum / libauth `requireMinimalEncoding`). -/
def isMinimalBytes : List UInt8 → Bool
  | [] => true
  | [b] => (b.toNat % 128) != 0
  | [b2, b1] =>
    if (b1.toNat % 128) == 0 then
      b2.toNat ≥ 128
    else
      true
  | _ :: b2 :: b1 :: bs => isMinimalBytes (b2 :: b1 :: bs)

/-- BCH `CastToBool` / `stackItemIsTruthy` on a byte list: false iff all zero or negative zero. -/
def toBoolBytes : List UInt8 → Bool
  | [] => false
  | [b] => b != 0x00 && b != 0x80
  | b :: b' :: bs => (b != 0x00) || toBoolBytes (b' :: bs)

-- ByteArray wrappers

def encodeScriptNum (z : Int) : ByteArray :=
  ByteArray.mk (encodeScriptNumBytes z).toArray

def decodeScriptNum (bs : ByteArray) : Int :=
  decodeScriptNumBytes bs.data.toList

def isMinimal (bs : ByteArray) : Bool :=
  isMinimalBytes bs.data.toList

def toBool (bs : ByteArray) : Bool :=
  toBoolBytes bs.data.toList

/-- Minimal-encoding-checked decode (with optional max byte length, 0 = unbounded). -/
def decodeScriptNumChecked (bs : ByteArray) (maxLen : Nat := 10000) (requireMinimal : Bool := true) : Option Int :=
  if maxLen != 0 && bs.size > maxLen then
    none
  else if requireMinimal && !isMinimal bs then
    none
  else
    some (decodeScriptNum bs)

/-- Encode a `Bool` as BCH VM number (`1` or `0`). -/
def encodeBool (b : Bool) : ByteArray :=
  if b then ByteArray.mk #[1] else ByteArray.empty

/-- Pad a minimally-encoded script number to `targetLen` bytes (`OP_NUM2BIN`). -/
def padScriptNumBytes (bs : List UInt8) (targetLen : Nat) : Option (List UInt8) :=
  if bs.length > targetLen then
    none
  else if bs.length == targetLen then
    some bs
  else
    let (neg, mag) := splitSign bs
    let signByte : UInt8 := if neg then 0x80 else 0x00
    let padCount := targetLen - mag.length - 1
    some (mag ++ List.replicate padCount (0x00 : UInt8) ++ [signByte])

def padScriptNum (bs : ByteArray) (targetLen : Nat) : Option ByteArray :=
  (padScriptNumBytes bs.data.toList targetLen).map (fun l => ByteArray.mk l.toArray)

/-! ## Machine-Checked Theorems on `ScriptNum` -/

theorem uint8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl

theorem decodeNatLE_encodeNatLE (n : Nat) : decodeNatLE (encodeNatLE n) = n := by
  unfold encodeNatLE
  by_cases h0 : n = 0
  · simp [h0, decodeNatLE]
  · simp only [h0, ↓reduceDIte, decodeNatLE, uint8_ofNat_toNat_mod]
    have ih := decodeNatLE_encodeNatLE (n / 256)
    rw [ih]
    omega
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)

theorem encodeNatLE_ne_nil {n : Nat} (hn : n ≠ 0) : encodeNatLE n ≠ [] := by
  unfold encodeNatLE
  simp [hn]

/-- Last byte of `encodeNatLE n` for `n > 0` is non-zero (`1..255`). -/
def lastByteNonZero : List UInt8 → Prop
  | [] => False
  | [b] => b.toNat > 0
  | _ :: b' :: bs => lastByteNonZero (b' :: bs)

theorem encodeNatLE_lastByteNonZero (n : Nat) (hn : n ≠ 0) : lastByteNonZero (encodeNatLE n) := by
  unfold encodeNatLE
  simp only [hn, ↓reduceDIte]
  by_cases hdiv : n / 256 = 0
  · have hrec : encodeNatLE (n / 256) = [] := by rw [hdiv]; unfold encodeNatLE; simp
    rw [hrec]
    simp only [lastByteNonZero, uint8_ofNat_toNat_mod]
    omega
  · have hsub := encodeNatLE_lastByteNonZero (n / 256) hdiv
    have hne : encodeNatLE (n / 256) ≠ [] := encodeNatLE_ne_nil hdiv
    cases heq : encodeNatLE (n / 256) with
    | nil => exact absurd heq hne
    | cons b' bs =>
      rw [heq] at hsub
      exact hsub
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)

theorem splitSign_attachSign (neg : Bool) (bs : List UInt8) (hne : bs ≠ []) :
    let r := splitSign (attachSign neg bs)
    r.1 = neg ∧ decodeNatLE r.2 = decodeNatLE bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [attachSign]
      split
      · next hge =>
        cases neg <;> simp [splitSign, decodeNatLE]
      · next hlt =>
        have hlt' : b.toNat < 128 := Nat.lt_of_not_le hlt
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, splitSign, decodeNatLE,
            uint8_ofNat_toNat_mod, decide_eq_false_iff_not]
          constructor
          · exact hlt
          · omega
        · simp only [↓reduceIte, splitSign, decodeNatLE, uint8_ofNat_toNat_mod,
            decide_eq_true_eq]
          omega
    | cons b' bs' =>
      have hsub := ih (List.cons_ne_nil b' bs')
      have hneA : attachSign neg (b' :: bs') ≠ [] := by
        cases bs' with
        | nil =>
          simp only [attachSign]
          split <;> simp
        | cons _ _ => simp [attachSign]
      cases heq : attachSign neg (b' :: bs') with
      | nil => exact absurd heq hneA
      | cons c cs =>
        rw [heq] at hsub
        simp only [attachSign, heq, splitSign, decodeNatLE]
        refine ⟨hsub.1, ?_⟩
        simpa [decodeNatLE] using congrArg (fun x => b.toNat + 256 * x) hsub.2

theorem decode_encode_bytes_id (z : Int) : decodeScriptNumBytes (encodeScriptNumBytes z) = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [encodeScriptNumBytes, decodeScriptNumBytes]
      have hne : encodeNatLE (k + 1) ≠ [] := encodeNatLE_ne_nil (Nat.succ_ne_zero k)
      have hsp := splitSign_attachSign false (encodeNatLE (k + 1)) hne
      simp only [hsp.1, hsp.2, decodeNatLE_encodeNatLE, Bool.false_eq_true, ↓reduceIte]
      rfl
  | negSucc k =>
    simp only [encodeScriptNumBytes, decodeScriptNumBytes]
    have hne : encodeNatLE (k + 1) ≠ [] := encodeNatLE_ne_nil (Nat.succ_ne_zero k)
    have hsp := splitSign_attachSign true (encodeNatLE (k + 1)) hne
    simp only [hsp.1, hsp.2, decodeNatLE_encodeNatLE, ↓reduceIte]
    omega

/-- **Theorem (`decode_encode_id`):** `decodeScriptNum (encodeScriptNum z) = z` for all `z : Int`. -/
theorem decode_encode_id (z : Int) : decodeScriptNum (encodeScriptNum z) = z := by
  unfold decodeScriptNum encodeScriptNum
  simpa using decode_encode_bytes_id z

theorem isMinimalBytes_attachSign (neg : Bool) (bs : List UInt8) (hlz : lastByteNonZero bs) :
    isMinimalBytes (attachSign neg bs) = true := by
  induction bs with
  | nil => cases hlz
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [lastByteNonZero] at hlz
      simp only [attachSign]
      split
      · next hge =>
        cases neg <;> simp [isMinimalBytes, hge]
      · next hlt =>
        have hlt' : b.toNat < 128 := Nat.lt_of_not_le hlt
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, isMinimalBytes, bne_iff_ne, ne_eq]
          omega
        · simp only [↓reduceIte, isMinimalBytes, bne_iff_ne, ne_eq, uint8_ofNat_toNat_mod]
          omega
    | cons b' bs' =>
      simp only [lastByteNonZero] at hlz
      have hsub := ih hlz
      cases bs' with
      | nil =>
        simp only [attachSign] at hsub ⊢
        split at hsub
        · next hge =>
          simp only [hge, ↓reduceIte]
          cases neg <;> exact hsub
        · next hlt =>
          simp only [hlt, ↓reduceIte]
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte, isMinimalBytes] at hsub ⊢
            simp only [bne_iff_ne, ne_eq] at hsub
            simp [hsub]
          · simp only [↓reduceIte, isMinimalBytes] at hsub ⊢
            simp only [bne_iff_ne, ne_eq, uint8_ofNat_toNat_mod] at hsub
            simp only [uint8_ofNat_toNat_mod]
            have : (b'.toNat + 128) % 256 % 128 ≠ 0 := hsub
            simp only [ite_eq_right_iff, beq_iff_eq, decide_eq_true_eq]
            intro h0
            omega
      | cons b'' bs'' =>
        simp only [attachSign] at hsub ⊢
        cases htail : attachSign neg (b'' :: bs'') with
        | nil =>
          exfalso
          cases bs'' with
          | nil =>
            simp only [attachSign] at htail
            split at htail <;> cases htail
          | cons _ _ => simp [attachSign] at htail
        | cons c cs =>
          rw [htail] at hsub
          simpa [isMinimalBytes] using hsub

theorem encode_isMinimal_bytes (z : Int) : isMinimalBytes (encodeScriptNumBytes z) = true := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      exact isMinimalBytes_attachSign false _ (encodeNatLE_lastByteNonZero (k + 1) (Nat.succ_ne_zero k))
  | negSucc k =>
    exact isMinimalBytes_attachSign true _ (encodeNatLE_lastByteNonZero (k + 1) (Nat.succ_ne_zero k))

/-- **Theorem (`encode_isMinimal`):** Every encoded script number is minimally encoded. -/
theorem encode_isMinimal (z : Int) : isMinimal (encodeScriptNum z) = true := by
  unfold isMinimal encodeScriptNum
  simpa using encode_isMinimal_bytes z

/-- **Theorem (`decodeChecked_encode_id`):** Checked minimal decode succeeds on every encoded `z` within `maxLen`. -/
theorem decodeChecked_encode_id (z : Int) (maxLen : Nat)
    (hlen : maxLen = 0 ∨ (encodeScriptNum z).size ≤ maxLen) :
    decodeScriptNumChecked (encodeScriptNum z) maxLen true = some z := by
  unfold decodeScriptNumChecked
  have h1 : (maxLen != 0 && (encodeScriptNum z).size > maxLen) = false := by
    cases hlen with
    | inl h0 => simp [h0]
    | inr hle =>
      have : ¬((encodeScriptNum z).size > maxLen) := Nat.not_lt.mpr hle
      simp [this]
  simp [h1, encode_isMinimal z, decode_encode_id z]

/-- **Theorem (`toBool_zero_false`):** Encoding of `0` is falsy. -/
theorem toBool_zero_false : toBool (encodeScriptNum 0) = false := rfl

/-- **Theorem (`toBool_neg_zero_false`):** Negative zero `[0x80]` is falsy. -/
theorem toBool_neg_zero_false : toBool (ByteArray.mk #[0x80]) = false := rfl

theorem toBoolBytes_of_lastByteNonZero {neg : Bool} {bs : List UInt8} (hlz : lastByteNonZero bs) :
    toBoolBytes (attachSign neg bs) = true := by
  induction bs with
  | nil => cases hlz
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [lastByteNonZero] at hlz
      simp only [attachSign]
      split
      · next hge =>
        have hbne : b != 0x00 := by
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have h := congrArg UInt8.toNat heq
          change b.toNat = 0 at h
          omega
        cases neg <;> simp [toBoolBytes, hbne]
      · next hlt =>
        have hlt' : b.toNat < 128 := Nat.lt_of_not_le hlt
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, toBoolBytes, Bool.and_eq_true, bne_iff_ne, ne_eq]
          constructor
          · intro heq
            have h := congrArg UInt8.toNat heq
            change b.toNat = 0 at h
            omega
          · intro heq
            have h := congrArg UInt8.toNat heq
            change b.toNat = 128 at h
            omega
        · simp only [↓reduceIte, toBoolBytes, Bool.and_eq_true, bne_iff_ne, ne_eq]
          constructor
          · intro heq
            have h := congrArg UInt8.toNat heq
            rw [uint8_ofNat_toNat_mod] at h
            change (b.toNat + 128) % 256 = 0 at h
            omega
          · intro heq
            have h := congrArg UInt8.toNat heq
            rw [uint8_ofNat_toNat_mod] at h
            change (b.toNat + 128) % 256 = 128 at h
            omega
    | cons b' bs' =>
      simp only [lastByteNonZero] at hlz
      have hsub := ih hlz
      have hneA : attachSign neg (b' :: bs') ≠ [] := by
        cases bs' with
        | nil => simp only [attachSign]; split <;> simp
        | cons _ _ => simp [attachSign]
      cases heq : attachSign neg (b' :: bs') with
      | nil => exact absurd heq hneA
      | cons c cs =>
        rw [heq] at hsub
        simp [attachSign, heq, toBoolBytes, hsub]

/-- **Theorem (`toBool_encode_iff`):** `toBool (encodeScriptNum z) = true ↔ z ≠ 0`. -/
theorem toBool_encode_iff (z : Int) : toBool (encodeScriptNum z) = true ↔ z ≠ 0 := by
  unfold toBool encodeScriptNum
  simp only [List.toList_toArray]
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [encodeScriptNumBytes, toBoolBytes]
    | succ k =>
      have ht := toBoolBytes_of_lastByteNonZero (neg := false) (encodeNatLE_lastByteNonZero (k + 1) (Nat.succ_ne_zero k))
      simp only [encodeScriptNumBytes, ht, true_iff]
      intro h; cases h
  | negSucc k =>
    have ht := toBoolBytes_of_lastByteNonZero (neg := true) (encodeNatLE_lastByteNonZero (k + 1) (Nat.succ_ne_zero k))
    simp only [encodeScriptNumBytes, ht, true_iff]
    intro h; cases h

/-- **Theorem (`toBool_one_true`):** Encoding of `1` is truthy. -/
theorem toBool_one_true : toBool (encodeScriptNum 1) = true :=
  (toBool_encode_iff 1).mpr (by decide)

/-- **Theorem (`toBool_encodeBool`):** `toBool (encodeBool b) = b`. -/
theorem toBool_encodeBool (b : Bool) : toBool (encodeBool b) = b := by
  cases b <;> rfl

/-- **Theorem (`decode_encodeBool`):** `decodeScriptNum (encodeBool b) = if b then 1 else 0`. -/
theorem decode_encodeBool (b : Bool) : decodeScriptNum (encodeBool b) = if b then 1 else 0 := by
  cases b <;> rfl

end CashVM
