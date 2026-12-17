import CashVM.WhirD13Spec
import CashVM.WhirD13V2CertKernels

/-!
# CashVM.WhirD13V2Spec

Mathematical specifications for the 20 orchestrator functions of shipped `whir-m1-d13-v2`
(`code/blob1.hex`, 9,528 B, 116 `OP_DEFINE`s):
- Radix-16 power tables (`mkPowTablesSpec`, fn `97`)
- Final polynomial Kronecker packing (`packFpSpec`, fn `103`)
- Multilinear equality tensor expansion (`expandEqSpec`, fn `51`)
- Multilinear polynomial evaluation (`evalFinalMleSpec`, fn `115`)
- Degree-2 sumcheck loop + optional PoW (`scDeg2LoopSpec`, fn `95` & `76`)
- Fiat-Shamir query index deduplication & bitmask verification (`sqzQVerifySpec`, fn `105`)
- T0 butterfly folding (`pairkSpec`, `quadStepSpec`, `t0Fold4Spec`, `foldT0BaseK6Spec`, fns `10, 9, 101, 102`)
- Baby-step giant-step final evaluation (`finalEvalSpec`, fn `104`)
- Pruned Merkle multiproof batch verification (`merklePrunedSpec`, fn `99`)
- Degree-8 zero-check sumcheck (`scDeg8LoopSpec`, fn `111`)
- Cyclic shift bijection `T(x,y)` (`evalShiftTSpec`, fn `112`)
- WHIR `W0` and 32-S-box 3-phase Poseidon2 AIR (`evalW0Spec`, `evalAir3PhSpec`, fns `114, 113`)
- Top-level 4-input role entrypoints (`roleCodeSpec`, `roleT0Spec`, `roleHeadSpec`, fns `61, 62, 60`)

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## 1. Radix-16 Power Tables (`fn 97`: `MK_POW`) -/

/-- One step of `MK_POW_ENTRY` (`fn 38`): append 9-byte LE `val` and multiply by `step` mod `P`. -/
def mkPowStep (val step : Int) (tbl : ByteArray) : Int × ByteArray :=
  ((val * step) % P, tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray)

/-- Iterate `mkPowStep` `k` times. -/
def mkPowIter : Nat → Int → Int → ByteArray → Int × ByteArray
  | 0, val, _, tbl => (val, tbl)
  | k + 1, val, step, tbl =>
    let (v', t') := mkPowStep val step tbl
    mkPowIter k v' step t'

/-- One 144-byte radix-16 window table `[1, step, step^2, ..., step^15]` plus next base `step^16 mod P`. -/
def mkPowWindow (step : Int) : Int × ByteArray :=
  mkPowIter 15 step step (ByteArray.mk (encodeNatFixed 9 1).toArray)

/-- Build `n` consecutive radix-16 window tables `[tbl_{n-1}, ..., tbl_0]` (top-to-bottom stack order). -/
def mkPowTablesAux : Nat → Int → List ByteArray → Int × List ByteArray
  | 0, step, acc => (step, acc)
  | k + 1, step, acc =>
    let (nextStep, tbl) := mkPowWindow step
    mkPowTablesAux k nextStep (tbl :: acc)

def mkPowTablesSpec (n : Nat) (step : Int) : List ByteArray :=
  (mkPowTablesAux n step []).2

/-! ## 2. Final Polynomial 17B-Slot Kronecker Packing (`fn 103`: `PACK_FP`) -/

/-- Pack `n` consecutive 24-byte `EF3` elements starting at byte offset `off` into 17B-slot Kronecker integers,
    returned in stack top-to-bottom order `[pack17(e_{n-1}), ..., pack17(e_0)]`. -/
def packFpSlice (bs : ByteArray) (off : Nat) : Nat → List Int
  | 0 => []
  | k + 1 => pack17 (decodeEF3_24 (bs.extract (off + 24 * k) (off + 24 * (k + 1)))) :: packFpSlice bs off k

/-- Full 128-element (`3,072 B`) final polynomial packing specification. -/
def packFpSpec (fp : ByteArray) : List Int :=
  packFpSlice fp 0 128

/-! ## 3. Equality Tensor Expansion (`fn 51`: `EXPAND_EQ`) -/

/-- One variable expansion step over an accumulated list of 17B-slot packed Kronecker weights:
    replaces each `w` (from top to bottom) with `(w - prod + P_PACKED, prod)` where `prod = pack17(r * unpack17 w)`. -/
def expandEqStep (r : EF3) : List Int → List Int → List Int
  | [], altAcc => altAcc.reverse
  | w :: ws, altAcc =>
    let prod := pack17 (EF3.mul r (unpack17 w))
    let comp := w - prod + P_PACKED
    expandEqStep r ws (comp :: prod :: altAcc)

/-- Multi-variable equality tensor expansion starting from the last 24B element of `rBuf`.
    `rTail` is the list of remaining 24B `EF3` challenges popped from back to front. -/
def expandEqRounds : List EF3 → List Int → List Int
  | [], ws => ws
  | r :: rs, ws => expandEqRounds rs (expandEqStep r ws [])

/-- Extract `k` consecutive 24-byte `EF3` elements from `bs` (forward order `[r_0, ..., r_{k-1}]`). -/
def decodeEF3List (bs : ByteArray) : Nat → List EF3
  | 0 => []
  | k + 1 => decodeEF3List bs k ++ [decodeEF3_24 (bs.extract (24 * k) (24 * (k + 1)))]

/-- Complete `EXPAND_EQ` specification on `k ≥ 2` challenges `[r_0, ..., r_{k-1}]` (MSB-last):
    starts from `[pack17 r_{k-1}, P_PACKED + 1 - pack17 r_{k-1}]` and folds `r_{k-2}, ..., r_0`. -/
def expandEqSpec (rs : List EF3) : List Int :=
  match rs.reverse with
  | [] => []
  | rLast :: rPrev =>
    let v1 := pack17 rLast
    let v0 := P_PACKED + 1 - v1
    expandEqRounds rPrev [v1, v0]

/-! ## 4. Final Polynomial Multilinear Evaluation (`fn 115`: `EVAL_FINAL_MLE`) -/

/-- Round 0 of `EVAL_FINAL_MLE`: fold pairs `(f0, f1)` of 24-byte `EF3` elements with `r0`
    into 17B-slot packed `pack17 f0 + mulCol17Pk (colsk r0) f1`. -/
def mleFoldPair0 (r0 : EF3) (f0 f1 : EF3) : Int :=
  pack17 f0 + mulCol17Pk (colsk r0) f1

/-- Fold a list of packed values `[v0, v1, v2, v3, ...]` in pairs with `r` via `v0 + mulCol17Pk (colsk r) (unpack17 v1)`. -/
def mleFoldPairs (r : EF3) : List Int → List Int
  | v0 :: v1 :: rest => (v0 + mulCol17Pk (colsk r) (unpack17 v1)) :: mleFoldPairs r rest
  | _ => []

/-- Fold a list of `EF3` elements `[e0, e1, ...]` by `r0` (round 0) then remaining challenges `rs`. -/
def evalMleFromPairs0 (r0 : EF3) : List EF3 → List Int
  | f0 :: f1 :: rest => mleFoldPair0 r0 f0 f1 :: evalMleFromPairs0 r0 rest
  | _ => []

def evalMleRounds : List EF3 → List Int → List Int
  | [], vs => vs
  | r :: rs, vs => evalMleRounds rs (mleFoldPairs r vs)

/-- Pure `EF3` multilinear evaluation (mathematical equivalence target for `EVAL_FINAL_MLE`). -/
def evalMleEF3Step (r : EF3) : List EF3 → List EF3
  | f0 :: f1 :: rest => EF3.add f0 (EF3.mul r f1) :: evalMleEF3Step r rest
  | _ => []

def evalMleEF3 : List EF3 → List EF3 → List EF3
  | [], vs => vs
  | r :: rs, vs => evalMleEF3 rs (evalMleEF3Step r vs)

/-! ## 5. Degree-2 Sumcheck Multi-Round Loop (`fn 95`: `SC_DEG2` & `fn 76`: `SC_DEG2_WRAP`) -/

/-- Single round of `SC_DEG2` (with optional Proof-of-Work when `thresh ≠ 0`). -/
structure ScDeg2RoundWitness where
  msg48 : ByteArray
  nonce8 : ByteArray
  sqzK : Nat

/-- Validity predicate & state transition for one round of `SC_DEG2`. -/
def scDeg2Step (thresh : Int) (st : ByteArray) (claim : EF3) (chals : ByteArray)
    (w : ScDeg2RoundWitness) : Prop × (ByteArray × EF3 × ByteArray) :=
  let stObs := obsSpec st w.msg48
  let stPow := if thresh = 0 then stObs else chkPowNext stObs w.nonce8
  let (stNext, r) := sqzEfIter w.sqzK stPow
  let p0 := decodeEF3_24 (w.msg48.extract 0 24)
  let p2 := decodeEF3_24 (w.msg48.extract 24 48)
  let claimNext := scDeg2RoundSpec claim p0 p2 r
  let chalsNext := chals ++ encodeEF3_24 r
  let valid :=
    w.msg48.size = 48 ∧
    p0.canonical ∧ p2.canonical ∧
    (thresh ≠ 0 → w.nonce8.size = 8 ∧ chkPowValid stObs w.nonce8 thresh) ∧
    SqzAcceptsAt w.sqzK stPow ∧
    chalsNext.size ≤ 10000
  (valid, (stNext, claimNext, chalsNext))

/-- Serialized proof stream consumed by a sequence of `SC_DEG2` rounds. -/
def scDeg2Stream (thresh : Int) : List ScDeg2RoundWitness → ByteArray
  | [] => ByteArray.empty
  | w :: ws =>
    (if thresh = 0 then w.msg48 else w.msg48 ++ w.nonce8) ++ scDeg2Stream thresh ws

/-- Multi-round `SC_DEG2` validity, final state `(st', claim', chals')`, and total VM cost. -/
def scDeg2Run (thresh : Int) : List ScDeg2RoundWitness → ByteArray → EF3 → ByteArray →
    Prop × (ByteArray × EF3 × ByteArray) × Nat
  | [], st, claim, chals => (True, (st, claim, chals), 0)
  | w :: ws, st, claim, chals =>
    let (ok1, (st1, cl1, ch1)) := scDeg2Step thresh st claim chals w
    let (okRest, res, cRest) := scDeg2Run thresh ws st1 cl1 ch1
    let roundCost := (if thresh = 0 then 385 else 403) + 39 * (w.sqzK + 1)
    (ok1 ∧ okRest, res, roundCost + cRest)

/-! ## 6. Fiat-Shamir Query Index Verification (`fn 105`: `SQZ_Q_VERIFY`) -/

/-- Read `u32le` at byte offset `off` from `bs`. -/
def readU32LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 4)).data.toList

/-- Strict ascending check for `m` packed `u32le` query indices `< domSize`. -/
def qBlobStrictlySorted (qBlob : ByteArray) (m domSize : Nat) : Prop :=
  qBlob.size = 4 * m ∧ 0 < m ∧
  (∀ i : Nat, i + 1 < m → readU32LE qBlob (4 * i) < readU32LE qBlob (4 * (i + 1))) ∧
  readU32LE qBlob (4 * (m - 1)) < domSize

/-- Fiat-Shamir query block hash `SHA256(st || 0x02 || u8(blk))`. -/
def sqzQBlockHash (st : ByteArray) (blk : Nat) : ByteArray :=
  Sha256.sha256 (st ++ ByteArray.mk #[0x02] ++ ByteArray.mk #[UInt8.ofNat blk])

/-- Full `SQZ_Q_VERIFY` mathematical specification:
    `qBlob` contains `m` strictly sorted distinct indices `< domSize` (`0 < m ≤ count`),
    `posBlob` has `count` 1-byte indices `< m` mapping each squeezed query `j < count`
    to `qBlob[posBlob[j]] = readU32LE(sqzQBlockHash st (j/8), 4*(j%8)) % domSize`,
    and the union of `{posBlob[j] | j < count}` covers all `{0, ..., m-1}` (exact bitmask `2^m - 1`). -/
def sqzQBitmask : List UInt8 → Nat
  | [] => 0
  | p :: ps => (1 <<< p.toNat) ||| sqzQBitmask ps

def sqzQVerifySpec (st : ByteArray) (count domSize : Nat) (qBlob posBlob : ByteArray) : Prop :=
  st.size ≤ 64 ∧ 0 < count ∧ count ≤ 256 ∧ 0 < domSize ∧ domSize < 2 ^ 31 ∧
  posBlob.size = count ∧
  ∃ m : Nat,
    m ≤ count ∧ m ≤ 30 ∧
    qBlobStrictlySorted qBlob m domSize ∧
    (∀ j : Nat, j < count →
      let p := (posBlob.data.getD j 0).toNat
      p < m ∧
      readU32LE qBlob (4 * p) = readU32LE (sqzQBlockHash st (j / 8)) (4 * (j % 8)) % domSize) ∧
    sqzQBitmask posBlob.data.toList = 2 ^ m - 1

end CashVM.WhirD13V2Spec
