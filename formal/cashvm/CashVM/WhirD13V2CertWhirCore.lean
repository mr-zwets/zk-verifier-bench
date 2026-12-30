import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle
import CashVM.WhirD13V2CertSmall

/-!
# CashVM.WhirD13V2CertWhirCore

Direct zero-`sorry` Lean 4 bytecode certification of **3 core WHIR functions**
extracted directly from the exact shipped `9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

1. `v2FnBody_111` (`SC_DEG8`, 175 B, 153 ops, 2 loops, 0 ifs) — degree-8 AIR zero-check sumcheck multi-round loop
2. `v2FnBody_112` (`EVAL_SHIFT_T`, 251 B, 235 ops, 1 loop, 0 ifs) — 128-row cyclic shift bijection `T(x, y)`
3. `v2FnBody_99`  (`MERKLE_PRUNED`, 311 B, 304 ops, 5 loops, 15 ifs) — post-order DFS pruned Merkle multiproof verifier

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**, **ZERO warnings**.
-/

set_option maxRecDepth 2000

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## 7. Degree-8 Zero-Check Sumcheck (`fn 111`: `SC_DEG8`) -/

/-- Pure `F_{p^3}` Horner evaluation `p_0 + r * (p_1 + r * (...))` over `[p_0, p_1, ...]`. -/
def hornerEF3 (r : EF3) : List EF3 → EF3
  | [] => EF3.zero
  | c :: cs => EF3.add c (EF3.mul r (hornerEF3 r cs))

/-- Pure `F_{p^3}` sum of a list of elements. -/
def sumEF3 : List EF3 → EF3
  | [] => EF3.zero
  | c :: cs => EF3.add c (sumEF3 cs)

/-- Single degree-8 sumcheck round transition:
    recovers `p1 = claim - (2 * p0 + p2 + ... + p8)` and evaluates
    `p(r) = p0 + r * (p1 + r * (p2 + r * (... + r * p8)))`. -/
def scDeg8RoundSpec (claim p0 : EF3) (pTail : List EF3) (r : EF3) : EF3 :=
  let sumOther := EF3.add (sumEF3 pTail) (EF3.add p0 p0)
  let p1 := EF3.sub claim sumOther
  hornerEF3 r (p0 :: p1 :: pTail)

/-- Single round witness of `SC_DEG8` (`192 B` = 8 canonical `EF3` coefficients `[p0, p2..p8]`). -/
structure ScDeg8RoundWitness where
  msg192 : ByteArray
  sqzK : Nat

/-- Validity predicate & state transition for one round of `SC_DEG8`. -/
def scDeg8Step (st : ByteArray) (claim : EF3) (chals : ByteArray)
    (w : ScDeg8RoundWitness) : Prop × (ByteArray × EF3 × ByteArray) :=
  let stObs := obsSpec st w.msg192
  let (stNext, r) := sqzEfIter w.sqzK stObs
  let p0 := decodeEF3_24 (w.msg192.extract 0 24)
  let pTail := decodeEF3List (w.msg192.extract 24 192) 7
  let claimNext := scDeg8RoundSpec claim p0 pTail r
  let chalsNext := chals ++ encodeEF3_24 r
  let valid :=
    w.msg192.size = 192 ∧
    p0.canonical ∧
    (∀ i < 7, (decodeEF3_24 (w.msg192.extract (24 * (i + 1)) (24 * (i + 2)))).canonical) ∧
    SqzAcceptsAt w.sqzK stObs ∧
    chalsNext.size ≤ 10000
  (valid, (stNext, claimNext, chalsNext))

/-- Serialized proof stream consumed by a sequence of `SC_DEG8` rounds. -/
def scDeg8Stream : List ScDeg8RoundWitness → ByteArray
  | [] => ByteArray.empty
  | w :: ws => w.msg192 ++ scDeg8Stream ws

/-- Multi-round `SC_DEG8` validity, final state `(st', claim', chals')`, and total VM cost. -/
def scDeg8Spec : List ScDeg8RoundWitness → ByteArray → EF3 → ByteArray →
    Prop × (ByteArray × EF3 × ByteArray) × Nat
  | [], st, claim, chals => (True, (st, claim, chals), 0)
  | w :: ws, st, claim, chals =>
    let (ok1, (st1, cl1, ch1)) := scDeg8Step st claim chals w
    let (okRest, res, cRest) := scDeg8Spec ws st1 cl1 ch1
    let roundCost := 939 + 39 * (w.sqzK + 1)
    (ok1 ∧ okRest, res, roundCost + cRest)

/-! ## 8. Cyclic Shift Bijection `T(x, y)` (`fn 112`: `EVAL_SHIFT_T`) -/

/-- One bit step of the 5-bit binary increment + wraparound automaton `(carry, match)`. -/
def shiftIncStep (x y : EF3) (ab : EF3 × EF3) : EF3 × EF3 :=
  let xy := EF3.mul x y
  let t1 := EF3.sub y xy
  let t2 := EF3.sub x xy
  let twoXY := EF3.add xy xy
  let onePlus2XY : EF3 := ⟨(twoXY.c0 + 1) % P, twoXY.c1, twoXY.c2⟩
  let eqi := EF3.sub (EF3.sub onePlus2XY y) x
  let bEq := EF3.mul ab.2 eqi
  let aT2 := EF3.mul ab.1 t2
  let aT1 := EF3.mul ab.1 t1
  (aT2, EF3.add aT1 bEq)

/-- Iterate `shiftIncStep` over paired bit challenges `[(x_0, y_0), ...]`. -/
def shiftIncLoop : List (EF3 × EF3) → EF3 × EF3 → EF3 × EF3
  | [], ab => ab
  | (x, y) :: ps, ab => shiftIncLoop ps (shiftIncStep x y ab)

/-- 128-row 3+1-phase cyclic shift bijection `T(x, y)` over 7-variable points `x, y` (`168 B` each):
    - Phase 0 → 1 and 1 → 2 preserve the 5-bit slot (`eqLo`)
    - Phase 2 → 0 and 3 → 3 advance the 5-bit slot cyclically mod 32 (`cyc5`) -/
def evalShiftTSpec (x y : ByteArray) : EF3 :=
  let x0 := x.extract 0 24; let x1 := x.extract 24 48; let x2 := x.extract 48 72
  let x3 := x.extract 72 96; let x4 := x.extract 96 120
  let y0 := y.extract 0 24; let y1 := y.extract 24 48; let y2 := y.extract 48 72
  let y3 := y.extract 72 96; let y4 := y.extract 96 120
  let eqLo := CashVM.WhirD13V2Cert.eqFoldSpec
    (EF3.eqFactor (decodeEF3_24 x0) (decodeEF3_24 y0))
    [(x1, y1), (x2, y2), (x3, y3), (x4, y4)]
  let ab := shiftIncLoop
    [(decodeEF3_24 x0, decodeEF3_24 y0), (decodeEF3_24 x1, decodeEF3_24 y1),
     (decodeEF3_24 x2, decodeEF3_24 y2), (decodeEF3_24 x3, decodeEF3_24 y3),
     (decodeEF3_24 x4, decodeEF3_24 y4)]
    (EF3.one, EF3.zero)
  let cyc5 := EF3.add ab.1 ab.2
  let ex := (expandEqSpec (decodeEF3List (x.extract 120 168) 2)).map unpack17
  let ey := (expandEqSpec (decodeEF3List (y.extract 120 168) 2)).map unpack17
  let ex3 := ex.getD 0 EF3.zero; let ex2 := ex.getD 1 EF3.zero
  let ex1 := ex.getD 2 EF3.zero; let ex0 := ex.getD 3 EF3.zero
  let ey3 := ey.getD 0 EF3.zero; let ey2 := ey.getD 1 EF3.zero
  let ey1 := ey.getD 2 EF3.zero; let ey0 := ey.getD 3 EF3.zero
  let sameSlot := EF3.mul (EF3.add (EF3.mul ex0 ey1) (EF3.mul ex1 ey2)) eqLo
  let nextSlot := EF3.mul (EF3.add (EF3.mul ex2 ey0) (EF3.mul ex3 ey3)) cyc5
  EF3.add sameSlot nextSlot

/-! ## 9. Post-Order DFS Pruned Merkle Multiproof (`fn 99`: `MERKLE_PRUNED`) -/

/-- 5-step binary-search MSB (`floor(log2 n)`) for `1 ≤ n < 2^32`. -/
def msb32 (n : Nat) : Nat :=
  let (a1, n1) := if 0 < n / 65536 then (16, n / 65536) else (0, n)
  let (a2, n2) := if 0 < n1 / 256 then (a1 + 8, n1 / 256) else (a1, n1)
  let (a3, n3) := if 0 < n2 / 16 then (a2 + 4, n2 / 16) else (a2, n2)
  let (a4, n4) := if 0 < n3 / 4 then (a3 + 2, n3 / 4) else (a3, n3)
  if 0 < n4 / 2 then a4 + 1 else a4

/-- 1-based binary-heap Merkle climb: consumes `d` consecutive 32-byte siblings from `sibs`,
    combining `cur` with each sibling via `merkleParent nodeIdx cur sib` and advancing `nodeIdx ↦ nodeIdx / 2`. -/
def merkleHeapClimb : Nat → ByteArray → Nat → ByteArray → ByteArray × ByteArray
  | 0, sibs, _, cur => (sibs, cur)
  | d + 1, sibs, nodeIdx, cur =>
    let sib := sibs.extract 0 32
    let sibRem := sibs.extract 32 sibs.size
    let cur' := WhirD13Spec.merkleParent nodeIdx cur sib
    merkleHeapClimb d sibRem (nodeIdx / 2) cur'

/-- Climb and merge a leaf/subtree hash `(cur, idx, lvl)` up to `target`, consuming
    siblings from `sibs` via `merkleHeapClimb` and merging with pending left-children
    stored on `pend`. Returns `some (cur', sibs', pend', climbCost)` on success. -/
def merkleClimbTo (target height : Nat) :
    Nat → ByteArray → ByteArray → Nat → Nat → List (Nat × ByteArray) →
    Option (ByteArray × ByteArray × List (Nat × ByteArray) × Nat)
  | 0, cur, sibs, _, lvl, pend =>
    if lvl = target then some (cur, sibs, pend, 0) else none
  | fuel + 1, cur, sibs, idx, lvl, pend =>
    if lvl = target then some (cur, sibs, pend, 0)
    else if target < lvl then none
    else
      let topPendLvl := match pend with | [] => height + 1 | (l, _) :: _ => l
      let stop := min target topPendLvl
      if stop < lvl then none
      else
        let d := stop - lvl
        if sibs.size < 32 * d then none
        else
          let (sibs1, cur1) :=
            if d = 0 then (sibs, cur)
            else merkleHeapClimb d sibs (2 ^ d + idx % 2 ^ d) cur
          let stepBase := if d = 0 then 96 else 74 + 22 * d
          let idx1 := idx / 2 ^ d
          let lvl1 := stop
          if lvl1 = topPendLvl then
            match pend with
            | [] => none
            | (_, pHash) :: pend' =>
              let cur2 := Sha256.sha256 (pHash ++ cur1)
              match merkleClimbTo target height fuel cur2 sibs1 (idx1 / 2) (lvl1 + 1) pend' with
              | none => none
              | some (curF, sibsF, pendF, cRest) => some (curF, sibsF, pendF, stepBase + cRest)
          else
            match merkleClimbTo target height fuel cur1 sibs1 idx1 lvl1 pend with
            | none => none
            | some (curF, sibsF, pendF, cRest) => some (curF, sibsF, pendF, stepBase + cRest)

/-- Pure mathematical post-order DFS pruned Merkle multiproof verification over
    a non-empty list of `(leafIdx, leafHash32)` pairs and concatenated 32-byte siblings `sibs`. -/
def merkleDfsAux (height : Nat) :
    List (Nat × ByteArray) → ByteArray → List (Nat × ByteArray) → Option ByteArray
  | [], _, _ => none
  | [(idx, leafHash)], sibs, pend =>
    match merkleClimbTo height height height leafHash sibs idx 0 pend with
    | some (root, sibsRem, [], _) =>
      if sibsRem.size = 0 then some root else none
    | _ => none
  | (idx, leafHash) :: (nextIdx, nextHash) :: rest, sibs, pend =>
    let diff := idx ^^^ nextIdx
    if diff = 0 then none
    else
      let target := msb32 diff
      if height < target then none
      else
        match merkleClimbTo target height target leafHash sibs idx 0 pend with
        | some (cur', sibs', pend', _) =>
          merkleDfsAux height ((nextIdx, nextHash) :: rest) sibs' ((target, cur') :: pend')
        | none => none

/-- Unchecked post-order DFS pruned Merkle evaluator returning `(computedRoot, remSibs)`
    without asserting `remSibs.size = 0` or comparing against any claimed root. -/
def merkleDfsEval (height : Nat) :
    List (Nat × ByteArray) → ByteArray → List (Nat × ByteArray) → Option (ByteArray × ByteArray)
  | [], _, _ => none
  | [(idx, leafHash)], sibs, pend =>
    match merkleClimbTo height height height leafHash sibs idx 0 pend with
    | some (root, sibsRem, [], _) => some (root, sibsRem)
    | _ => none
  | (idx, leafHash) :: (nextIdx, nextHash) :: rest, sibs, pend =>
    let diff := idx ^^^ nextIdx
    if diff = 0 then none
    else
      let target := msb32 diff
      if height < target then none
      else
        match merkleClimbTo target height target leafHash sibs idx 0 pend with
        | some (cur', sibs', pend', _) =>
          merkleDfsEval height ((nextIdx, nextHash) :: rest) sibs' ((target, cur') :: pend')
        | none => none

theorem merkleDfsAux_eq_some_iff (height : Nat) :
    ∀ (leaves : List (Nat × ByteArray)) (sibs : ByteArray) (pend : List (Nat × ByteArray)) (r : ByteArray),
      merkleDfsAux height leaves sibs pend = some r ↔
      ∃ remSibs, merkleDfsEval height leaves sibs pend = some (r, remSibs) ∧ remSibs.size = 0
  | [], _, _, _ => by simp [merkleDfsAux, merkleDfsEval]
  | [(idx, leafHash)], sibs, pend, r => by
    unfold merkleDfsAux merkleDfsEval
    cases merkleClimbTo height height height leafHash sibs idx 0 pend with
    | none => simp
    | some res =>
      rcases res with ⟨root, sibsRem, pendOut, cClimb⟩
      cases pendOut with
      | cons _ _ => simp
      | nil =>
        dsimp only
        by_cases h0 : sibsRem.size = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          exact ⟨fun hr => ⟨sibsRem, ⟨hr, rfl⟩, h0⟩, fun ⟨_, ⟨hr, _⟩, _⟩ => hr⟩
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          exact ⟨(fun hc => by cases hc), fun ⟨_, ⟨_, hEq⟩, hz⟩ => absurd (hEq ▸ hz) h0⟩
  | (idx, leafHash) :: (nextIdx, nextHash) :: rest, sibs, pend, r => by
    unfold merkleDfsAux merkleDfsEval
    dsimp only
    split
    · simp
    · split
      · simp
      · cases merkleClimbTo (msb32 (idx ^^^ nextIdx)) height (msb32 (idx ^^^ nextIdx)) leafHash sibs idx 0 pend with
        | none => simp
        | some res =>
          rcases res with ⟨cur', sibs', pend', cClimb⟩
          exact merkleDfsAux_eq_some_iff height ((nextIdx, nextHash) :: rest) sibs' ((msb32 (idx ^^^ nextIdx), cur') :: pend') r

/-- Serialize a list of `(u32le leafIdx, 32B leafHash)` pairs into the `36 * m`-byte `layerBlob`. -/
def encodeMerkleLeaves : List (Nat × ByteArray) → ByteArray
  | [] => ByteArray.empty
  | (idx, h) :: rest => ByteArray.mk (encodeNatFixed 4 idx).toArray ++ h ++ encodeMerkleLeaves rest

/-- Clean mathematical specification of `MERKLE_PRUNED` (`fn 99`). -/
def merklePrunedSpec (root32 : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (sibsBlob : ByteArray) : Prop :=
  root32.size = 32 ∧
  1 ≤ height ∧ height ≤ 28 ∧
  leaves ≠ [] ∧
  (∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32) ∧
  sibsBlob.size ≤ 10000 ∧
  sibsBlob.size % 32 = 0 ∧
  merkleDfsAux height leaves sibsBlob [] = some root32

/-- Termination measure for `MERKLE_PRUNED`'s binary 384B pre-chunking loop. -/
def prechunkMeasure : List ByteArray → Nat
  | [] => 0
  | c :: r => c.size * c.size + 1 + prechunkMeasure r

/-- Exact step-count and chunk-list simulator for `MERKLE_PRUNED` Loop 1 (binary 384B pre-chunking). -/
def merklePrechunkAux : Nat → List ByteArray → List ByteArray → List ByteArray × Nat
  | 0, _, alt => (alt, 0)
  | _ + 1, [], alt => (alt, 0)
  | fuel + 1, c :: stk, alt =>
    if 384 < c.size then
      let mid := (c.size / 64) * 32
      let left := c.extract 0 mid
      let right := c.extract mid c.size
      let (alt', steps) := merklePrechunkAux fuel (right :: left :: stk) alt
      (alt', 21 + steps)
    else if 0 < c.size then
      let (alt', steps) := merklePrechunkAux fuel stk (c :: alt)
      (alt', 21 + steps)
    else
      let (alt', steps) := merklePrechunkAux fuel stk alt
      (alt', 21 + steps)

/-- Exact simulator for `MERKLE_PRUNED` Loop 3 (per-leaf sibling buffer refill). -/
def merkleRefillAux (target : Nat) (buf : ByteArray) :
    List ByteArray → ByteArray × List ByteArray × Nat
  | [] => (buf, [], 22)
  | c :: cs =>
    if buf.size < 32 * target then
      let (buf', cs', steps) := merkleRefillAux target (buf ++ c) cs
      (buf', cs', 22 + steps)
    else
      (buf, c :: cs, 22)

/-- Exact per-leaf step-cost accumulator for `MERKLE_PRUNED`'s main DFS loop. -/
def merkleDfsCost (height : Nat) :
    List (Nat × ByteArray) → ByteArray → List ByteArray → List (Nat × ByteArray) → Nat
  | [], _, _, _ => 0
  | [(idx, leafHash)], buf, chunks, pend =>
    let (buf1, _, cRefill) := merkleRefillAux height buf chunks
    let cClimb := match merkleClimbTo height height height leafHash buf1 idx 0 pend with
      | some (_, _, _, c) => c
      | none => 0
    94 + 5 + cRefill + 7 + (if height = 0 then 99 else 3 + cClimb) + 35
  | (idx, leafHash) :: (nextIdx, nextHash) :: rest, buf, chunks, pend =>
    let target := msb32 (idx ^^^ nextIdx)
    let (buf1, chunks1, cRefill) := merkleRefillAux target buf chunks
    match merkleClimbTo target height target leafHash buf1 idx 0 pend with
    | some (cur', buf2, pend', cClimb) =>
      let cStep := 94 + 5 + cRefill + 7 + (if target = 0 then 99 else 3 + cClimb) + 35
      cStep + merkleDfsCost height ((nextIdx, nextHash) :: rest) buf2 chunks1 ((target, cur') :: pend')
    | none => 0

/-- Exact total CashVM step cost of `MERKLE_PRUNED` (`fn 99`). -/
def merklePrunedCost (height : Nat) (leaves : List (Nat × ByteArray)) (sibsBlob : ByteArray) : Nat :=
  let (chunks, cPre) := merklePrechunkAux (prechunkMeasure [sibsBlob]) [sibsBlob] []
  5 + cPre + 7 + merkleDfsCost height leaves ByteArray.empty chunks [] + 9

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

/-! ## Section 0: Shared Helpers & Chunked Opcode Arrays -/

/-- Control-stack simulator for skipping arbitrarily nested inactive `IF/ELSE/ENDIF/BEGIN/UNTIL` blocks. -/
private def skipCtrlStep (op : Opcode) (inner : List ControlEntry) : Option (List ControlEntry) :=
  match op with
  | .opIf | .opNotIf => some (.cond false :: inner)
  | .opElse => match inner with | .cond b :: r => some (.cond (!b) :: r) | _ => none
  | .opEndIf => match inner with | .cond _ :: r => some r | _ => none
  | .opBegin => some (.loop 0 true :: inner)
  | .opUntil => match inner with | .loop _ true :: r => some r | _ => none
  | _ => some inner

private def skipCtrlRun (ops : Array Opcode) (ip : Nat) :
    Nat → List ControlEntry → Option (List ControlEntry)
  | 0, inner => some inner
  | k + 1, inner =>
    match ops[ip]? with
    | none => none
    | some op =>
      match skipCtrlStep op inner with
      | none => none
      | some inner' => skipCtrlRun ops (ip + 1) k inner'

private theorem executionIsActive_append_false (inner base : List ControlEntry)
    (hbase : executionIsActive base = false) :
    executionIsActive (inner ++ base) = false := by
  induction inner with
  | nil => exact hbase
  | cons e r ih =>
    cases e with
    | cond b =>
      cases b
      · simp [executionIsActive]
      · simpa [executionIsActive] using ih
    | loop s inact =>
      cases inact
      · simpa [executionIsActive] using ih
      · simpa [executionIsActive] using ih
    | callFrame _ _ _ =>
      simpa [executionIsActive] using ih

private theorem runsTo_skip_inactive_ctrl (st : VmState) (len : Nat) (inner inner' base : List ControlEntry)
    (he : st.error = none) (hbase : executionIsActive base = false)
    (hc : st.controlStack = inner ++ base)
    (hrun : skipCtrlRun st.ops st.ip len inner = some inner') :
    RunsTo len st { st with ip := st.ip + len, controlStack := inner' ++ base } := by
  induction len generalizing st inner with
  | zero =>
    simp only [skipCtrlRun, Option.some.injEq] at hrun
    subst hrun
    have hst : { st with ip := st.ip + 0, controlStack := inner ++ base } = st := by
      cases st; simp at hc ⊢; exact hc.symm
    rw [hst]; exact runsTo_refl st
  | succ k ih =>
    simp only [skipCtrlRun] at hrun
    cases hget : st.ops[st.ip]? with
    | none => rw [hget] at hrun; cases hrun
    | some op =>
      rw [hget] at hrun; dsimp only at hrun
      have hip : st.ip < st.ops.size := by
        rcases Nat.lt_or_ge st.ip st.ops.size with hlt | hge
        · exact hlt
        · have hnone : st.ops[st.ip]? = none := Array.getElem?_eq_none hge
          rw [hnone] at hget; cases hget
      have hop : st.ops[st.ip]'hip = op := by
        have hsome : st.ops[st.ip]? = some (st.ops[st.ip]'hip) := Array.getElem?_eq_getElem hip
        rw [hsome] at hget; exact Option.some.inj hget
      cases hstepOpt : skipCtrlStep op inner with
      | none => rw [hstepOpt] at hrun; cases hrun
      | some innerMid =>
        rw [hstepOpt] at hrun
        have hinact' : executionIsActive (inner ++ base) = false := executionIsActive_append_false inner base hbase
        have hinact : executionIsActive st.controlStack = false := by rw [hc]; exact hinact'
        have h1 : RunsTo 1 st { st with ip := st.ip + 1, controlStack := innerMid ++ base } := by
          apply runsTo_step_eq st _ op he hip hop
          cases op with
          | opUntil =>
            cases inner with
            | nil => simp [skipCtrlStep] at hstepOpt
            | cons e r =>
              cases e with
              | loop s inact =>
                cases inact
                · simp [skipCtrlStep] at hstepOpt
                · simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
                  subst hstepOpt
                  have hrInact : executionIsActive (r ++ base) = false := executionIsActive_append_false r base hbase
                  simp [stepOne, hinact, hinact', hrInact, hc]
              | _ => simp [skipCtrlStep] at hstepOpt
          | opElse =>
            cases inner with
            | nil => simp [skipCtrlStep] at hstepOpt
            | cons e r =>
              cases e with
              | cond b =>
                simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
                subst hstepOpt; simp [stepOne, hc]
              | _ => simp [skipCtrlStep] at hstepOpt
          | opEndIf =>
            cases inner with
            | nil => simp [skipCtrlStep] at hstepOpt
            | cons e r =>
              cases e with
              | cond b =>
                simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
                subst hstepOpt; simp [stepOne, hc]
              | _ => simp [skipCtrlStep] at hstepOpt
          | opIf =>
            simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
          | opNotIf =>
            simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
          | opBegin =>
            simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
          | _ =>
            simp only [skipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
        have hrest := ih { st with ip := st.ip + 1, controlStack := innerMid ++ base } innerMid he rfl hrun
        have hcomb := runsTo_trans h1 hrest
        simpa [Nat.add_comm 1 k, Nat.add_assoc] using hcomb

/-! ### Chunked Opcodes, Decoders, and Lookups for `111`, `112`, `99` -/

-- Function 111 (`SC_DEG8`, 175 B, 153 ops)
private def v2FnOps_111_c0 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]),
  .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2,
  .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 2,
  .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2,
  .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x17]),
  .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap,
  .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum
]
private def v2FnOps_111_c1 : Array Opcode := #[
  .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push .op0 ByteArray.empty,
  .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub,
  .opSplit, .opSwap, .opToAltStack, .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]),
  .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup,
  .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5,
  .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4,
  .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opAdd
]
private def v2FnOps_111_c2 : Array Opcode := #[
  .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap,
  .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd,
  .opSmallInt 4, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll,
  .opSmallInt 11, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll,
  .opSmallInt 5, .opRoll, .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum,
  .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opPick,
  .opSmallInt 4, .opPick, .opSmallInt 4, .opPick
]
private def v2FnOps_111_c3 : Array Opcode := #[
  .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]),
  .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 4, .opInvoke, .opSmallInt 5,
  .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5,
  .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5,
  .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 5,
  .opRoll, .opDrop, .opFromAltStack
]
private def v2FnBytes_111_c0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x02, 0xc0, 0x00, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x29, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x52, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x01, 0x17, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d]
private def v2FnBytes_111_c1 : List UInt8 := [0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x13, 0x8a, 0x93]
private def v2FnBytes_111_c2 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x54, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x58, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79]
private def v2FnBytes_111_c3 : List UInt8 := [0x54, 0x7a, 0x01, 0x13, 0x8a, 0x93, 0x01, 0x13, 0x8a, 0x6c, 0x93, 0x54, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x55, 0x7a, 0x75, 0x6c]

def v2FnOps_111 : Array Opcode :=
  v2FnOps_111_c0 ++ v2FnOps_111_c1 ++ v2FnOps_111_c2 ++ v2FnOps_111_c3

set_option maxRecDepth 4000 in
theorem decode_v2FnBody_111 : decodeBytecode v2FnBody_111 = some v2FnOps_111 :=
  decode_of_chunks_eq v2FnBody_111 v2FnOps_111
    [v2FnBytes_111_c0, v2FnBytes_111_c1, v2FnBytes_111_c2, v2FnBytes_111_c3]
    [v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2, v2FnOps_111_c3]
    (by decide)
    (by simp [v2FnOps_111, Array.toList_append, List.append_assoc])
    ⟨rfl, fun i h1 h2 => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at h1; omega
      rcases hi with rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)⟩
    (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_111 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6f]) = some v2FnBody_111 := rfl

-- Function 112 (`EVAL_SHIFT_T`, 251 B, 235 ops)
private def v2FnOps_112_c0 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit,
  .opToAltStack, .opSwap, .op2Dup, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 2,
  .opInvoke, .opToAltStack, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty,
  .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll,
  .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]),
  .opSplit, .opToAltStack, .opSmallInt 12, .opInvoke, .opSmallInt 3, .opRoll,
  .opSmallInt 12, .opInvoke, .opSmallInt 5, .opPick
]
private def v2FnOps_112_c1 : Array Opcode := #[
  .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
  .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .opInvoke,
  .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
  .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
  .opSmallInt 8, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8,
  .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 5,
  .opPick, .opSmallInt 5, .opPick, .opSmallInt 5
]
private def v2FnOps_112_c2 : Array Opcode := #[
  .opPick, .opSmallInt 8, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack,
  .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
  .opSmallInt 1, .opInvoke, .opRot, .opSmallInt 1, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]),
  .opMod, .opRot, .opRot, .opSmallInt 5, .opRoll, .opSmallInt 5,
  .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 8, .opInvoke, .opSmallInt 5,
  .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 8,
  .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5
]
private def v2FnOps_112_c3 : Array Opcode := #[
  .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opFromAltStack,
  .opFromAltStack, .opFromAltStack, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opRoll,
  .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opFromAltStack, .opFromAltStack,
  .opFromAltStack, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8,
  .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 1, .opInvoke, .opFromAltStack,
  .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop, .opSmallInt 1,
  .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack
]
private def v2FnOps_112_c4 : Array Opcode := #[
  .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke,
  .opSmallInt 7, .opPick, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opPick,
  .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 9, .opPick,
  .opSmallInt 4, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 4, .opInvoke,
  .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opPick,
  .opSmallInt 12, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opPick,
  .opSmallInt 4, .opInvoke, .opSmallInt 9, .opPick
]
private def v2FnOps_112_c5 : Array Opcode := #[
  .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick,
  .opSmallInt 4, .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 4, .opInvoke,
  .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick,
  .opSmallInt 12, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke,
  .opToAltStack, .opToAltStack, .opToAltStack, .op2Drop, .op2Drop, .op2Drop,
  .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack
]
private def v2FnBytes_112_c0 : List UInt8 := [0x01, 0x78, 0x7f, 0x6b, 0x7c, 0x01, 0x78, 0x7f, 0x6b, 0x7c, 0x6e, 0x01, 0x35, 0x8a, 0x52, 0x8a, 0x6b, 0x51, 0x00, 0x00, 0x00, 0x00, 0x00, 0x57, 0x7a, 0x57, 0x7a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x7c, 0x01, 0x18, 0x7f, 0x6b, 0x5c, 0x8a, 0x53, 0x7a, 0x5c, 0x8a, 0x55, 0x79]
private def v2FnBytes_112_c1 : List UInt8 := [0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x00, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x58, 0x8a, 0x6b, 0x6b, 0x6b, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55]
private def v2FnBytes_112_c2 : List UInt8 := [0x79, 0x58, 0x8a, 0x6b, 0x6b, 0x6b, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x51, 0x8a, 0x7b, 0x51, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7b, 0x7b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x58, 0x8a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x58, 0x8a, 0x00, 0x8a, 0x55]
private def v2FnBytes_112_c3 : List UInt8 := [0x79, 0x55, 0x79, 0x55, 0x79, 0x6c, 0x6c, 0x6c, 0x00, 0x8a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x6c, 0x6c, 0x6c, 0x00, 0x8a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x51, 0x8a, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x6d, 0x51, 0x8a, 0x52, 0x8a, 0x6c]
private def v2FnBytes_112_c4 : List UInt8 := [0x6c, 0x01, 0x33, 0x8a, 0x6c, 0x01, 0x33, 0x8a, 0x57, 0x79, 0x54, 0x8a, 0x55, 0x79, 0x54, 0x8a, 0x00, 0x8a, 0x59, 0x79, 0x54, 0x8a, 0x57, 0x79, 0x54, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x5b, 0x79, 0x5c, 0x8a, 0x00, 0x8a, 0x58, 0x79, 0x54, 0x8a, 0x59, 0x79]
private def v2FnBytes_112_c5 : List UInt8 := [0x54, 0x8a, 0x00, 0x8a, 0x5a, 0x79, 0x54, 0x8a, 0x59, 0x79, 0x54, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x5c, 0x8a, 0x00, 0x8a, 0x51, 0x8a, 0x6b, 0x6b, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c]

def v2FnOps_112 : Array Opcode :=
  v2FnOps_112_c0 ++ v2FnOps_112_c1 ++ v2FnOps_112_c2 ++ v2FnOps_112_c3 ++ v2FnOps_112_c4 ++ v2FnOps_112_c5

set_option maxRecDepth 4000 in
theorem decode_v2FnBody_112 : decodeBytecode v2FnBody_112 = some v2FnOps_112 :=
  decode_of_chunks_eq v2FnBody_112 v2FnOps_112
    [v2FnBytes_112_c0, v2FnBytes_112_c1, v2FnBytes_112_c2, v2FnBytes_112_c3, v2FnBytes_112_c4, v2FnBytes_112_c5]
    [v2FnOps_112_c0, v2FnOps_112_c1, v2FnOps_112_c2, v2FnOps_112_c3, v2FnOps_112_c4, v2FnOps_112_c5]
    (by decide)
    (by simp [v2FnOps_112, Array.toList_append, List.append_assoc])
    ⟨rfl, fun i h1 h2 => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at h1; omega
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)⟩
    (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_112 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x70]) = some v2FnBody_112 := rfl

-- Function 99 (`MERKLE_PRUNED`, 311 B, 304 ops)
private def v2FnOps_99_c0 : Array Opcode := #[
  .op1Negate, .opToAltStack, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize,
  .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opGreaterThan, .opIf, .opSize, .opSmallInt 6, .opRShiftNum,
  .opSmallInt 5, .opLShiftNum, .opSplit, .opElse, .opSize, .opIf,
  .opToAltStack, .opElse, .opDrop, .opEndIf, .opEndIf, .opSize,
  .opNot, .opUntil, .opDrop, .opOver, .op1Add, .opRot,
  .opRot, .push .op0 ByteArray.empty, .opBegin, .opSwap, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit,
  .opSize, .opIf, .opDup, .opSmallInt 4
]
private def v2FnOps_99_c1 : Array Opcode := #[
  .opSplit, .opDrop, .opRot, .opSmallInt 4, .opSplit, .opSwap,
  .opDup, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSmallInt 3,
  .opRoll, .opXor, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup,
  .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSwap, .opDup,
  .opSmallInt 16, .opRShiftNum, .opIf, .opSmallInt 16, .opRShiftNum, .opSwap,
  .opSmallInt 16, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 8,
  .opRShiftNum, .opIf, .opSmallInt 8, .opRShiftNum
]
private def v2FnOps_99_c2 : Array Opcode := #[
  .opSwap, .opSmallInt 8, .opAdd, .opSwap, .opEndIf, .opDup,
  .opSmallInt 4, .opRShiftNum, .opIf, .opSmallInt 4, .opRShiftNum, .opSwap,
  .opSmallInt 4, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 2,
  .opRShiftNum, .opIf, .opSmallInt 2, .opRShiftNum, .opSwap, .opSmallInt 2,
  .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 1, .opRShiftNum,
  .opIf, .opSwap, .op1Add, .opSwap, .opEndIf, .opDrop,
  .opElse, .opSwap, .opSmallInt 4, .opSplit
]
private def v2FnOps_99_c3 : Array Opcode := #[
  .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 4, .opPick,
  .opEndIf, .push .op0 ByteArray.empty, .opRot, .opSmallInt 5, .opRoll, .opBegin,
  .opSize, .opSmallInt 4, .opPick, .opSmallInt 5, .opLShiftNum, .opLessThan,
  .opIf, .opFromAltStack, .opSize, .opSmallInt 1, .opGreaterThan, .opIf,
  .opCat, .push .op0 ByteArray.empty, .opElse, .opToAltStack, .opSmallInt 1, .opEndIf,
  .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opSmallInt 4, .opRoll,
  .opSmallInt 4, .opPick, .opSmallInt 4, .opPick
]
private def v2FnOps_99_c4 : Array Opcode := #[
  .opGreaterThan, .opIf, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 8,
  .opPick, .opMin, .opSmallInt 4, .opPick, .opSub, .opDup,
  .opIf, .opDup, .opSmallInt 5, .opRoll, .opAdd, .opSwap,
  .opDup, .opSmallInt 5, .opPick, .opSwap, .opRShiftNum, .opSwap,
  .opSmallInt 1, .opSwap, .opLShiftNum, .opDup, .opSmallInt 6, .opRoll,
  .opSwap, .opMod, .opAdd, .opSmallInt 3, .opRoll, .opSwap,
  .opSmallInt 4, .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20])
]
private def v2FnOps_99_c5 : Array Opcode := #[
  .opSplit, .opSmallInt 3, .opRoll, .opRot, .opSmallInt 3, .opPick,
  .opSmallInt 2, .opMod, .opIf, .opSwap, .opEndIf, .opCat,
  .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opRot, .opOver,
  .op1Sub, .opNot, .opUntil, .opSwap, .opDrop, .opSwap,
  .opElse, .opDrop, .opEndIf, .opSmallInt 3, .opPick, .opSmallInt 8,
  .opPick, .opNumEqual, .opIf, .opSmallInt 7, .opRoll, .opDrop,
  .opSmallInt 7, .opRoll, .opSwap, .opCat
]
private def v2FnOps_99_c6 : Array Opcode := #[
  .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opSmallInt 3, .opRoll,
  .op1Add, .opSwap, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll,
  .opEndIf, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opNumEqual,
  .opUntil, .opEndIf, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2,
  .opRoll, .opDrop, .opSmallInt 3, .opPick, .opSize, .opNip,
  .opIf, .opRot, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll,
  .opSmallInt 4, .opRoll, .push .op0 ByteArray.empty, .opElse
]
private def v2FnOps_99_c7 : Array Opcode := #[
  .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop,
  .opSmallInt 2, .opRoll, .op1Add, .opSmallInt 3, .opRoll, .opNumEqualVerify,
  .opSmallInt 1, .opEndIf, .opUntil, .opSwap, .opSize, .opNip,
  .opNot, .opVerify, .opFromAltStack, .op1Negate, .opNumEqualVerify, .opEqualVerify
]
private def v2FnBytes_99_c0 : List UInt8 := [0x4f, 0x6b, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x80, 0x01, 0xa0, 0x63, 0x82, 0x56, 0x8e, 0x55, 0x8d, 0x7f, 0x67, 0x82, 0x63, 0x6b, 0x67, 0x75, 0x68, 0x68, 0x82, 0x91, 0x66, 0x75, 0x78, 0x8b, 0x7b, 0x7b, 0x00, 0x65, 0x7c, 0x01, 0x24, 0x7f, 0x82, 0x63, 0x76, 0x54]
private def v2FnBytes_99_c1 : List UInt8 := [0x7f, 0x75, 0x7b, 0x54, 0x7f, 0x7c, 0x76, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x53, 0x7a, 0x86, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x00, 0xa0, 0x69, 0x00, 0x7c, 0x76, 0x60, 0x8e, 0x63, 0x60, 0x8e, 0x7c, 0x60, 0x93, 0x7c, 0x68, 0x76, 0x58, 0x8e, 0x63, 0x58, 0x8e]
private def v2FnBytes_99_c2 : List UInt8 := [0x7c, 0x58, 0x93, 0x7c, 0x68, 0x76, 0x54, 0x8e, 0x63, 0x54, 0x8e, 0x7c, 0x54, 0x93, 0x7c, 0x68, 0x76, 0x52, 0x8e, 0x63, 0x52, 0x8e, 0x7c, 0x52, 0x93, 0x7c, 0x68, 0x76, 0x51, 0x8e, 0x63, 0x7c, 0x8b, 0x7c, 0x68, 0x75, 0x67, 0x7c, 0x54, 0x7f]
private def v2FnBytes_99_c3 : List UInt8 := [0x7c, 0x01, 0x00, 0x7e, 0x81, 0x54, 0x79, 0x68, 0x00, 0x7b, 0x55, 0x7a, 0x65, 0x82, 0x54, 0x79, 0x55, 0x8d, 0x9f, 0x63, 0x6c, 0x82, 0x51, 0xa0, 0x63, 0x7e, 0x00, 0x67, 0x6b, 0x51, 0x68, 0x67, 0x51, 0x68, 0x66, 0x54, 0x7a, 0x54, 0x79, 0x54, 0x79]
private def v2FnBytes_99_c4 : List UInt8 := [0xa0, 0x63, 0x65, 0x54, 0x79, 0x58, 0x79, 0xa3, 0x54, 0x79, 0x94, 0x76, 0x63, 0x76, 0x55, 0x7a, 0x93, 0x7c, 0x76, 0x55, 0x79, 0x7c, 0x8e, 0x7c, 0x51, 0x7c, 0x8d, 0x76, 0x56, 0x7a, 0x7c, 0x97, 0x93, 0x53, 0x7a, 0x7c, 0x54, 0x7a, 0x65, 0x01, 0x20]
private def v2FnBytes_99_c5 : List UInt8 := [0x7f, 0x53, 0x7a, 0x7b, 0x53, 0x79, 0x52, 0x97, 0x63, 0x7c, 0x68, 0x7e, 0xa8, 0x7b, 0x51, 0x8e, 0x7b, 0x78, 0x8c, 0x91, 0x66, 0x7c, 0x75, 0x7c, 0x67, 0x75, 0x68, 0x53, 0x79, 0x58, 0x79, 0x9c, 0x63, 0x57, 0x7a, 0x75, 0x57, 0x7a, 0x7c, 0x7e]
private def v2FnBytes_99_c6 : List UInt8 := [0xa8, 0x7b, 0x51, 0x8e, 0x53, 0x7a, 0x8b, 0x7c, 0x53, 0x7a, 0x53, 0x7a, 0x68, 0x54, 0x79, 0x54, 0x79, 0x9c, 0x66, 0x68, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x53, 0x79, 0x82, 0x77, 0x63, 0x7b, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x00, 0x67]
private def v2FnBytes_99_c7 : List UInt8 := [0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x52, 0x7a, 0x8b, 0x53, 0x7a, 0x9d, 0x51, 0x68, 0x66, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x4f, 0x9d, 0x88]

def v2FnOps_99 : Array Opcode :=
  v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2 ++ v2FnOps_99_c3 ++
  v2FnOps_99_c4 ++ v2FnOps_99_c5 ++ v2FnOps_99_c6 ++ v2FnOps_99_c7

set_option maxRecDepth 4000 in
theorem decode_v2FnBody_99 : decodeBytecode v2FnBody_99 = some v2FnOps_99 :=
  decode_of_chunks_eq v2FnBody_99 v2FnOps_99
    [v2FnBytes_99_c0, v2FnBytes_99_c1, v2FnBytes_99_c2, v2FnBytes_99_c3,
     v2FnBytes_99_c4, v2FnBytes_99_c5, v2FnBytes_99_c6, v2FnBytes_99_c7]
    [v2FnOps_99_c0, v2FnOps_99_c1, v2FnOps_99_c2, v2FnOps_99_c3,
     v2FnOps_99_c4, v2FnOps_99_c5, v2FnOps_99_c6, v2FnOps_99_c7]
    (by decide)
    (by simp [v2FnOps_99, Array.toList_append, List.append_assoc])
    ⟨rfl, fun i h1 h2 => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by simp at h1; omega
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)⟩
    (fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_99 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x63]) = some v2FnBody_99 := rfl

/-! ### Shared Encoding, ByteArray, and Kronecker Packing Helpers -/

private theorem encodeNotInt_nat' (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem ofNat_succ_sub_one' (m : Nat) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem ba_size_append'' (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]

private theorem ba_extract_append_left'' (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.take_left]

private theorem ba_extract_append_right'' (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

private theorem encodeScriptNum_120 : encodeScriptNum (Int.ofNat 120) = ByteArray.mk #[0x78] :=
  encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem encodeScriptNum_384 : encodeScriptNum (Int.ofNat 384) = ByteArray.mk #[0x80, 0x01] :=
  encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem encodeScriptNum_36 : encodeScriptNum (Int.ofNat 36) = ByteArray.mk #[0x24] :=
  encodeScriptNum_of_pos_bytes 36 [0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem encodeScriptNum_32 : encodeScriptNum (Int.ofNat 32) = ByteArray.mk #[0x20] :=
  encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem packedBound_zero : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩

private theorem unpack17_zero : unpack17 0 = EF3.zero := by
  unfold unpack17 EF3.zero; decide

private theorem packedBound_add {M1 M2 : Nat} {v1 v2 : Int}
    (h1 : PackedBound M1 v1) (h2 : PackedBound M2 v2) :
    PackedBound (M1 + M2) (v1 + v2) := by
  rcases h1 with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases h2 with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  refine ⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, ?_⟩
  have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by
    simp only [Nat.mul_add]; omega
  exact congrArg Int.ofNat hnat

private theorem unpack17_canonical' (v : Int) : (unpack17 v).canonical := by
  unfold unpack17 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem unpack17_pack17' (a : EF3) (ha : a.canonical) : unpack17 (pack17 a) = a := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hlt : PNat < 256 ^ 17 := by decide
  have ha0 : a.c0.toNat < 256 ^ 17 := by have := fpCanon_toNat_lt ha.1; omega
  have ha1 : a.c1.toNat < 256 ^ 17 := by have := fpCanon_toNat_lt ha.2.1; omega
  have ha2 : a.c2.toNat < 256 ^ 17 := by have := fpCanon_toNat_lt ha.2.2; omega
  have heq2 : pack17 a = Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat)) := by
    unfold pack17; rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1, hB1, hB2]
    change Int.ofNat (a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17)) = _
    congr 1
    have c1 : a.c1.toNat * 256 ^ 17 = 256 ^ 17 * a.c1.toNat := Nat.mul_comm _ _
    have c2 : a.c2.toNat * (256 ^ 17 * 256 ^ 17) = 256 ^ 17 * (256 ^ 17 * a.c2.toNat) := by
      rw [Nat.mul_comm, Nat.mul_assoc]
    rw [c1, c2, Nat.mul_add, Nat.add_assoc]; rfl
  rw [heq2, unpack17_of_packed ha0 ha1 ha2,
      ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
      Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem unpack17_add' {M1 M2 : Nat} {v1 v2 : Int} (hM : M1 + M2 ≤ 256 ^ 17)
    (h1 : PackedBound M1 v1) (h2 : PackedBound M2 v2) :
    unpack17 (v1 + v2) = EF3.add (unpack17 v1) (unpack17 v2) := by
  rcases h1 with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases h2 with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hsum : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) +
              Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
              Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hn : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
              (x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2)) := by
      simp only [Nat.mul_add]; omega
    exact congrArg Int.ofNat hn
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    change (Int.ofNat a + Int.ofNat b) % P = _; rw [Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

private theorem mulCol17Pk_packedBound (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  let t0 := b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n
  let t1 := b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n
  let t2 := b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat
  have h3pp : 3 * PNat * PNat = PNat * PNat + PNat * PNat + PNat * PNat := by decide
  have ht0 : t0 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.1)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt hw2)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw1)
    dsimp only [t0, w1n, w2n]; rw [h3pp]; omega
  have ht1 : t1 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.1)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.1)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw2)
    dsimp only [t1, w2n]; rw [h3pp]; omega
  have ht2 : t2 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.2)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.2.1)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt ha.1)
    dsimp only [t2]; rw [h3pp]; omega
  refine ⟨t0, t1, t2, ht0, ht1, ht2, ?_⟩
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  simp only [mulCol17Pk, colsk, pack17, t0, t1, t2, w1n, w2n, hB1, hB2]
  rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
      ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
  have h71 : (7 * Int.ofNat a.c1.toNat) % P = Int.ofNat ((7 * a.c1) % P).toNat := by
    rw [ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq hw1.1]
  have h72 : (7 * Int.ofNat a.c2.toNat) % P = Int.ofNat ((7 * a.c2) % P).toNat := by
    rw [ofNat_toNat_eq ha.2.2.1, ofNat_toNat_eq hw2.1]
  rw [h71, h72]
  generalize (256 ^ 17 : Nat) = B
  generalize a.c0.toNat = a0; generalize a.c1.toNat = a1; generalize a.c2.toNat = a2
  generalize ((7 * a.c1) % P).toNat = u1; generalize ((7 * a.c2) % P).toNat = u2
  generalize b.c0.toNat = y0; generalize b.c1.toNat = y1; generalize b.c2.toNat = y2
  have hnat :
      y0 * (a0 + a1 * B + a2 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y2 * (u1 + u2 * B + a0 * (B * B)) =
      (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
    have c1 : ∀ p q r : Nat, p * (q * r) = r * (p * q) := fun p q r => by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c2 : ∀ p q r : Nat, p * (q * (r * r)) = r * (r * (p * q)) := fun p q r => by
      rw [← Nat.mul_assoc, Nat.mul_comm _ (r * r), Nat.mul_assoc]
    simp only [Nat.mul_add]
    rw [c1 y0 a1 B, c2 y0 a2 B, c1 y1 a0 B, c2 y1 a1 B, c1 y2 u2 B, c2 y2 a0 B]
    omega
  have hc := congrArg Int.ofNat hnat
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢
  exact hc

private theorem ef3_add_comm' (a b : EF3) : EF3.add a b = EF3.add b a := by
  cases a; cases b; unfold EF3.add fAdd; simp only [Int.add_comm]

private theorem run_pk17 {ops : Array Opcode} {ip cs : Nat} {a : EF3} {r alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) (ha : a.canonical)
    (hip : ip + 6 ≤ ops.size)
    (h0 : ops[ip]'(by omega) = .push (.direct 2) (ByteArray.mk #[0x88, 0x00]))
    (h1 : ops[ip + 1]'(by omega) = .opLShiftNum)
    (h2 : ops[ip + 2]'(by omega) = .opAdd)
    (h3 : ops[ip + 3]'(by omega) = .push (.direct 2) (ByteArray.mk #[0x88, 0x00]))
    (h4 : ops[ip + 4]'(by omega) = .opLShiftNum)
    (h5 : ops[ip + 5]'(by omega) = .opAdd) :
    RunsTo 6
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 6, codeSep := cs,
        stack := encodeScriptNum (pack17 a) :: r,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf136 := fitsNum_small 136 (by decide)
  have hf0 : FitsNum a.c0 := fitsNum_of_nonneg_lt (bound := P) ha.1.1 ha.1.2 (by decide)
  have hf1 : FitsNum a.c1 := fitsNum_of_nonneg_lt (bound := P) ha.2.1.1 ha.2.1.2 (by decide)
  have hf2 : FitsNum a.c2 := fitsNum_of_nonneg_lt (bound := P) ha.2.2.1 ha.2.2.2 (by decide)
  have hB1 : Int.ofNat (2 ^ 136) = B136 := by decide
  have hB2 : B136 * B136 = B272 := by decide
  have hf2b : FitsNum (a.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg ha.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have hf12 : FitsNum (a.c1 + a.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P + P * B136)
      (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide)))
      (by have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); have := ha.2.1.2; omega) (by decide)
  have hfhor : FitsNum ((a.c1 + a.c2 * B136) * B136) :=
    fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
      (Int.mul_nonneg (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide))) (by decide))
      (Int.mul_lt_mul_of_pos_right
        (by have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < B136); have := ha.2.1.2; omega) (by decide))
      (by decide)
  have hpkEq : a.c0 + (a.c1 + a.c2 * B136) * B136 = pack17 a := by
    unfold pack17; rw [Int.add_mul, Int.mul_assoc, hB2]; omega
  have hfpk : FitsNum (pack17 a) := packedBound_fitsNum (by decide) (pack17_packedBound a ha)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by omega) h0 (by decide) (by decide)
  rw [← encodeScriptNum_136]
  apply rt_lshift hcfg hact (by omega) h1 hf2 hf136 (by decide) (by rw [hB1]; exact hf2b)
  rw [hB1]
  apply rt_add hcfg hact (by omega) h2 hf1 hf2b hf12
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by omega) h3 (by decide) (by decide)
  rw [← encodeScriptNum_136]
  apply rt_lshift hcfg hact (by omega) h4 hf12 hf136 (by decide) (by rw [hB1]; exact hfhor)
  rw [hB1]
  apply rt_add hcfg hact (by omega) h5 hf0 hfhor (by rw [hpkEq]; exact hfpk)
  rw [hpkEq]
  exact runsTo_refl _

/-! ## Section 1: `v2FnBody_111` (`SC_DEG8`, 175 B, 153 ops) -/

private theorem v2FnOps_111_size : v2FnOps_111.size = 153 := by
  simp [v2FnOps_111, Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2, v2FnOps_111_c3]

private theorem ops111_c0 (i : Nat) (hi : i < 40) :
    v2FnOps_111[i]'(by rw [v2FnOps_111_size]; omega) = v2FnOps_111_c0[i]'hi := by
  unfold v2FnOps_111
  rw [Array.getElem_append_left (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2]; omega)]
  rw [Array.getElem_append_left (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1]; omega)]
  rw [Array.getElem_append_left (by simp [v2FnOps_111_c0]; omega)]; rfl

private theorem ops111_c1 (i : Nat) (hi : i < 40) :
    v2FnOps_111[40 + i]'(by rw [v2FnOps_111_size]; omega) = v2FnOps_111_c1[i]'hi := by
  unfold v2FnOps_111
  rw [Array.getElem_append_left (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2]; omega)]
  rw [Array.getElem_append_left (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1]; omega)]
  rw [Array.getElem_append_right (by simp [v2FnOps_111_c0])]
  simp only [show v2FnOps_111_c0.size = 40 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem ops111_c2 (i : Nat) (hi : i < 40) :
    v2FnOps_111[80 + i]'(by rw [v2FnOps_111_size]; omega) = v2FnOps_111_c2[i]'hi := by
  unfold v2FnOps_111
  rw [Array.getElem_append_left (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2]; omega)]
  rw [Array.getElem_append_right (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1])]
  simp only [show (v2FnOps_111_c0 ++ v2FnOps_111_c1).size = 80 from by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1], Nat.add_sub_cancel_left]; rfl

private theorem ops111_c3 (i : Nat) (hi : i < 33) :
    v2FnOps_111[120 + i]'(by rw [v2FnOps_111_size]; omega) = v2FnOps_111_c3[i]'hi := by
  unfold v2FnOps_111
  rw [Array.getElem_append_right (by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2])]
  simp only [show (v2FnOps_111_c0 ++ v2FnOps_111_c1 ++ v2FnOps_111_c2).size = 120 from by simp [Array.size_append, v2FnOps_111_c0, v2FnOps_111_c1, v2FnOps_111_c2], Nat.add_sub_cancel_left]; rfl

private def hornerEF3From (r : EF3) : List EF3 → EF3 → EF3
  | [], acc => acc
  | c :: cs, acc => EF3.add c (EF3.mul r (hornerEF3From r cs acc))

private def sumEF3From : List EF3 → EF3 → EF3
  | [], acc => acc
  | c :: cs, acc => EF3.add c (sumEF3From cs acc)

private theorem hornerEF3From_append_singleton (r : EF3) (cs : List EF3) (e acc : EF3) :
    hornerEF3From r (cs ++ [e]) acc = hornerEF3From r cs (EF3.add e (EF3.mul r acc)) := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp only [List.cons_append, hornerEF3From, ih]

private theorem sumEF3From_append_singleton (cs : List EF3) (e acc : EF3) :
    sumEF3From (cs ++ [e]) acc = sumEF3From cs (EF3.add e acc) := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp only [List.cons_append, sumEF3From, ih]

private theorem hornerEF3From_zero (r : EF3) (cs : List EF3) :
    hornerEF3From r cs EF3.zero = hornerEF3 r cs := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp only [hornerEF3From, hornerEF3, ih]

private theorem sumEF3From_zero (cs : List EF3) :
    sumEF3From cs EF3.zero = sumEF3 cs := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp only [sumEF3From, sumEF3, ih]

private theorem decodeEF3List_prefix (bs : ByteArray) (n k : Nat) (hkn : k ≤ n) (_hsz : 24 * n ≤ bs.size) :
    decodeEF3List (bs.extract 0 (24 * n)) k = decodeEF3List bs k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [decodeEF3List]
    rw [ih (by omega)]
    have h1 : (bs.extract 0 (24 * n)).extract (24 * m) (24 * (m + 1)) = bs.extract (24 * m) (24 * (m + 1)) := by
      have h := ba_extract_extract bs 0 (24 * n) (24 * m) 24 (by omega) (by omega)
      have ha1 : 24 * m + 24 = 24 * (m + 1) := by omega
      have ha2 : 0 + 24 * m = 24 * m := by omega
      rw [ha1, ha2] at h; exact h
    rw [h1]

private theorem fn111_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (st0 ch0 msg192 streamRem : ByteArray) (cl0 : EF3) (sqzK : Nat) (rounds : Nat)
    (rest altRest : List ByteArray)
    (hstSz : st0.size ≤ 64) (hmSz : msg192.size = 192)
    (hsqz : SqzAcceptsAt sqzK (obsSpec st0 msg192))
    (hchSz : (ch0 ++ encodeEF3_24 (sqzEfIter sqzK (obsSpec st0 msg192)).2).size ≤ 10000) :
    let stObs := obsSpec st0 msg192
    let st1 := (sqzEfIter sqzK stObs).1
    let r := (sqzEfIter sqzK stObs).2
    let ch1 := ch0 ++ encodeEF3_24 r
    RunsTo (114 + 39 * (sqzK + 1))
      { ops := v2FnOps_111, ip := 3, codeSep := cs,
        stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 st0 :: (msg192 ++ streamRem) :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 31, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: msg192 ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch1 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro stObs st1 r ch1
  have hrC : r.canonical := sqzEfIter_canonical sqzK stObs hsqz
  have hstObsSz : stObs.size = 32 := sha256_size _
  have hlk41 := v2FnLookup_of_hasTable htbl v2FnLookup_41
  have hlk2  := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk23 := v2FnLookup_of_hasTable htbl v2FnLookup_23
  have hf2 := fitsNum_small 2 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf192 := fitsNum_small 192 (by decide)
  have hA : RunsTo 12
      { ops := v2FnOps_111, ip := 3, codeSep := cs,
        stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 st0 :: (msg192 ++ streamRem) :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 15, codeSep := cs,
        stack := stObs :: streamRem :: msg192 ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 3 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 4 (by decide)]; rfl) hf4 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 5 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_192]
    apply rt_split hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 6 (by decide)]; rfl) hf192 (by rw [ba_size_append'']; omega)
    rw [show (msg192 ++ streamRem).extract 0 192 = msg192 by rw [← hmSz]; exact ba_extract_append_left'' _ _]
    rw [show (msg192 ++ streamRem).extract 192 (msg192 ++ streamRem).size = streamRem by rw [← hmSz]; exact ba_extract_append_right'' _ _]
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 7 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 8 (by decide)]; rfl) hf5 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_cat hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 10 (by decide)]; rfl) (by change (st0 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [ba_size_append'']; change st0.size + 1 ≤ 10000; omega)
    apply rt_smallInt 2 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 11 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 12 (by decide)]; rfl) hf2 rfl
    apply rt_cat hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 13 (by decide)]; rfl) (by change ((st0 ++ ByteArray.mk #[0x00]) ++ msg192).size ≤ 10000; rw [ba_size_append'', ba_size_append'']; change st0.size + 1 + msg192.size ≤ 10000; omega)
    apply rt_sha256 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 14 (by decide)]; rfl)
    exact runsTo_refl _
  have hB : RunsTo (102 + 39 * (sqzK + 1))
      { ops := v2FnOps_111, ip := 15, codeSep := cs,
        stack := stObs :: streamRem :: msg192 ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 31, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: msg192 ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := ch1 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 39 * (sqzK + 1)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 65 + 0)))))))))))))))) (by omega)
    apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn41_SQZ_EF hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 16 (by decide)]; rfl) hlk41 decode_v2FnBody_41
      ⟨hcfg, rfl, rfl, sqzK, stObs, _, by omega, hsqz, rfl, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 17 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 18 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 19 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 20 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 21 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 22 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 23 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 24 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 25 (by decide)]; rfl)
    apply rt_swap hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 26 (by decide)]; rfl)
    apply rt_cat hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 27 (by decide)]; rfl) hchSz
    apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 28 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 29 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn23_COLSK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 30 (by decide)]; rfl) hlk23 decode_v2FnBody_23
      ⟨hcfg, htbl, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hA hB)

private theorem fn111_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (r : EF3) (st1 streamRem msg192 : ByteArray) (tailStk altStk : List ByteArray)
    (hmSz : msg192.size = 192)
    (hp0C : (decodeEF3_24 (msg192.extract 0 24)).canonical) :
    let p0 := decodeEF3_24 (msg192.extract 0 24)
    let pRest := msg192.extract 24 192
    RunsTo 42
      { ops := v2FnOps_111, ip := 31, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: msg192 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 49, codeSep := cs,
        stack := pRest :: encodeScriptNum 0 :: encodeScriptNum 0 ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: tailStk,
        altStack := encodeScriptNum (pack17 p0) :: altStk,
        controlStack := .loop 48 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro p0 pRest
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hf5 := fitsNum_small 5 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  have hp0Sz : (msg192.extract 0 24).size = 24 := by rw [ba_size_extract msg192 0 24 (by decide), hmSz]; decide
  have hA : RunsTo 31
      { ops := v2FnOps_111, ip := 31, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: msg192 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 38, codeSep := cs,
        stack := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                 pRest :: encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + 0))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 31 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 32 (by decide)]; rfl) hf5 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 33 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_24]
    apply rt_split hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 34 (by decide)]; rfl) hf24 (by omega)
    rw [hmSz]
    apply rt_swap hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 35 (by decide)]; rfl)
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 36 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 37 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, msg192.extract 0 24, _, hp0Sz, hp0C, rfl, rfl⟩
    exact runsTo_refl _
  have hB := run_pk17 (ops := v2FnOps_111) (ip := 38) (cs := cs) (a := p0)
    (r := pRest :: encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: st1 :: streamRem :: tailStk)
    (alt := altStk) (ctrl := ctrl) (fn := fn) (tx := tx) (idx := idx) (cfg := cfg)
    hcfg hact hp0C (by rw [v2FnOps_111_size]; omega)
    (by rw [ops111_c0 38 (by decide)]; rfl) (by rw [ops111_c0 39 (by decide)]; rfl)
    (by rw [ops111_c1 0 (by decide)]; rfl) (by rw [ops111_c1 1 (by decide)]; rfl)
    (by rw [ops111_c1 2 (by decide)]; rfl) (by rw [ops111_c1 3 (by decide)]; rfl)
  have hC : RunsTo 5
      { ops := v2FnOps_111, ip := 44, codeSep := cs,
        stack := encodeScriptNum (pack17 p0) :: pRest ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 49, codeSep := cs,
        stack := pRest :: encodeScriptNum 0 :: encodeScriptNum 0 ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: tailStk,
        altStack := encodeScriptNum (pack17 p0) :: altStk,
        controlStack := .loop 48 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
    apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 4 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 5 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 6 (by decide)]; rfl) (by decide) (by decide)
    apply rt_rot hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 7 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c1 8 (by decide)]; rfl)
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hA hB) hC)

private theorem fn111_inner_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (r : EF3) (hrC : r.canonical) (k S : Nat) (hk1 : 1 ≤ k) (hSk : S + k ≤ 7)
    (buf : ByteArray) (hAcc sAcc : Int) (tailStk altStk : List ByteArray)
    (hbufSz : buf.size = 24 * k)
    (heC : (decodeEF3_24 (buf.extract (24 * (k - 1)) (24 * k))).canonical)
    (hhB : PackedBound (4 * PNat * PNat) hAcc) (hsB : PackedBound (S * PNat + 1) sAcc) :
    let bufRem := buf.extract 0 (24 * (k - 1))
    let e := decodeEF3_24 (buf.extract (24 * (k - 1)) (24 * k))
    let sAcc' := pack17 e + sAcc
    let hAcc' := pack17 e + mulCol17Pk (colsk r) (unpack17 hAcc)
    RunsTo 85
      { ops := v2FnOps_111, ip := 49, codeSep := cs,
        stack := buf :: encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 83, codeSep := cs,
        stack := encodeBool (bufRem.size == 0) :: bufRem ::
                 encodeScriptNum hAcc' :: encodeScriptNum sAcc' ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro bufRem e sAcc' hAcc'
  have hlk5  := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk19 := v2FnLookup_of_hasTable htbl v2FnLookup_19
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  let e24 := buf.extract (24 * (k - 1)) (24 * k)
  have he24Sz : e24.size = 24 := by rw [ba_size_extract buf (24 * (k - 1)) (24 * k) (by omega), hbufSz]; omega
  have hbufRemSz : bufRem.size = 24 * (k - 1) := by rw [ba_size_extract buf 0 (24 * (k - 1)) (by omega), hbufSz]; omega
  have hsubEq : Int.ofNat buf.size - Int.ofNat 24 = Int.ofNat (24 * (k - 1)) := by
    rw [hbufSz]; simp only [Int.ofNat_eq_natCast]; omega
  have hA : RunsTo 32
      { ops := v2FnOps_111, ip := 49, codeSep := cs,
        stack := buf :: encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 57, codeSep := cs,
        stack := encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
                 encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := bufRem :: altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + 0)))))))) (by decide)
    apply rt_size hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 9 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 10 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_24]
    apply rt_sub hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 11 (by decide)]; rfl)
      (fitsNum_small buf.size (by omega)) hf24 (by change FitsNum (Int.ofNat buf.size - Int.ofNat 24); rw [hsubEq]; exact fitsNum_small _ (by omega))
    rw [hsubEq]
    apply rt_split hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 12 (by decide)]; rfl)
      (fitsNum_small _ (by omega)) (by omega)
    rw [hbufSz]
    apply rt_swap hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 13 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 14 (by decide)]; rfl)
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 15 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 16 (by decide)]; rfl) hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, e24, _, he24Sz, heC, rfl, rfl⟩
    exact runsTo_refl _
  have hB := run_pk17 (ops := v2FnOps_111) (ip := 57) (cs := cs) (a := e)
    (r := encodeScriptNum hAcc :: encodeScriptNum sAcc ::
          encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk)
    (alt := bufRem :: altStk) (ctrl := ctrl) (fn := fn) (tx := tx) (idx := idx) (cfg := cfg)
    hcfg hact heC (by rw [v2FnOps_111_size]; omega)
    (by rw [ops111_c1 17 (by decide)]; rfl) (by rw [ops111_c1 18 (by decide)]; rfl)
    (by rw [ops111_c1 19 (by decide)]; rfl) (by rw [ops111_c1 20 (by decide)]; rfl)
    (by rw [ops111_c1 21 (by decide)]; rfl) (by rw [ops111_c1 22 (by decide)]; rfl)
  have heB : PackedBound PNat (pack17 e) := pack17_packedBound e heC
  have hsB' : PackedBound ((S + 1) * PNat + 1) sAcc' :=
    packedBound_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (packedBound_add heB hsB)
  have hprodB : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 hAcc)) :=
    mulCol17Pk_packedBound r (unpack17 hAcc) hrC (unpack17_canonical' hAcc)
  have hhB' : PackedBound (4 * PNat * PNat) hAcc' :=
    packedBound_mono (by decide : PNat + 3 * PNat * PNat ≤ 4 * PNat * PNat) (packedBound_add heB hprodB)
  have h4ppLt : 4 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have h7pLt : 8 * PNat + 1 ≤ 128 * 256 ^ 16 := by decide
  have hSP : S * PNat ≤ 7 * PNat := Nat.mul_le_mul_right PNat (by omega)
  have hSP1 : (S + 1) * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat (by omega)
  have hfe : FitsNum (pack17 e) := packedBound_fitsNum (by decide) heB
  have hfs : FitsNum sAcc := packedBound_fitsNum (by omega) hsB
  have hfs' : FitsNum sAcc' := packedBound_fitsNum (by omega) hsB'
  have hfprod : FitsNum (mulCol17Pk (colsk r) (unpack17 hAcc)) :=
    packedBound_fitsNum (by decide) hprodB
  have hfh' : FitsNum hAcc' := packedBound_fitsNum h4ppLt hhB'
  rcases hhB with ⟨x0, x1, x2, hx0, hx1, hx2, hhEq⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have huEq : unpack17 hAcc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hhEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hC : RunsTo 47
      { ops := v2FnOps_111, ip := 63, codeSep := cs,
        stack := encodeScriptNum (pack17 e) :: encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := bufRem :: altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 83, codeSep := cs,
        stack := encodeBool (bufRem.size == 0) :: bufRem ::
                 encodeScriptNum hAcc' :: encodeScriptNum sAcc' ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) (by decide)
    apply rt_dup hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 23 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 24 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 25 (by decide)]; rfl) hf3 rfl
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 26 (by decide)]; rfl) hfe hfs hfs'
    apply rt_rot hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 27 (by decide)]; rfl)
    apply rt_rot hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 28 (by decide)]; rfl)
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 29 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 30 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 31 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 32 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 33 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 34 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 35 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 36 (by decide)]; rfl) hf4 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 37 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn19_MUL_COL17_PK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 38 (by decide)]; rfl) hlk19 decode_v2FnBody_19
      ⟨hcfg, rfl, rfl, rfl, r, x0, x1, x2,
       encodeScriptNum (pack17 e) :: encodeScriptNum sAcc' ::
       encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
       hrC, by omega, by omega, by omega, by rw [hhEq], rfl⟩
    rw [← huEq]
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c1 39 (by decide)]; rfl) hfe hfprod hfh'
    apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 0 (by decide)]; rfl)
    apply rt_size hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 1 (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 2 (by decide)]; rfl) (fitsNum_small bufRem.size (by omega))
    rw [encodeNotInt_nat']
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hA hB) hC)

private theorem fn111_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (r : EF3) (hrC : r.canonical) (k S : Nat) (hk1 : 1 ≤ k) (hSk : S + k ≤ 7)
    (buf : ByteArray) (hAcc sAcc : Int) (tailStk altStk : List ByteArray)
    (hbufSz : buf.size = 24 * k)
    (hbufC : ∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hhB : PackedBound (4 * PNat * PNat) hAcc) (hsB : PackedBound (S * PNat + 1) sAcc) :
    ∃ hOut sOut : Int,
      PackedBound (4 * PNat * PNat) hOut ∧
      PackedBound ((S + k) * PNat + 1) sOut ∧
      unpack17 hOut = hornerEF3From r (decodeEF3List buf k) (unpack17 hAcc) ∧
      unpack17 sOut = sumEF3From (decodeEF3List buf k) (unpack17 sAcc) ∧
      RunsTo (86 * k)
        { ops := v2FnOps_111, ip := 49, codeSep := cs,
          stack := buf :: encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
          altStack := altStk, controlStack := .loop 48 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_111, ip := 84, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum hOut :: encodeScriptNum sOut ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
          altStack := altStk, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 48 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction k generalizing S buf hAcc sAcc with
  | zero => omega
  | succ m ih =>
    have heC : (decodeEF3_24 (buf.extract (24 * (m + 1 - 1)) (24 * (m + 1)))).canonical := by
      have h := hbufC m (by omega); simpa using h
    let bufRem := buf.extract 0 (24 * m)
    let e := decodeEF3_24 (buf.extract (24 * m) (24 * (m + 1)))
    let sAcc' := pack17 e + sAcc
    let hAcc' := pack17 e + mulCol17Pk (colsk r) (unpack17 hAcc)
    have hstep := fn111_inner_step tx idx cfg hcfg fn htbl cs (.loop 48 false :: ctrl) hactL
      r hrC (m + 1) S (by omega) hSk buf hAcc sAcc tailStk altStk hbufSz heC hhB hsB
    have hbufRemSz : bufRem.size = 24 * m := by rw [ba_size_extract buf 0 (24 * m) (by omega), hbufSz]; omega
    have heB : PackedBound PNat (pack17 e) := pack17_packedBound e heC
    have hsB' : PackedBound ((S + 1) * PNat + 1) sAcc' :=
      packedBound_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (packedBound_add heB hsB)
    have hprodB : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk r) (unpack17 hAcc)) :=
      mulCol17Pk_packedBound r (unpack17 hAcc) hrC (unpack17_canonical' hAcc)
    have hhB' : PackedBound (4 * PNat * PNat) hAcc' :=
      packedBound_mono (by decide : PNat + 3 * PNat * PNat ≤ 4 * PNat * PNat) (packedBound_add heB hprodB)
    have huH' : unpack17 hAcc' = EF3.add e (EF3.mul r (unpack17 hAcc)) := by
      have hM : PNat + 3 * PNat * PNat ≤ 256 ^ 17 := by decide
      rw [unpack17_add' hM heB hprodB, unpack17_pack17' e heC,
          unpack17_mulCol17Pk r (unpack17 hAcc) hrC (unpack17_canonical' hAcc)]
    have huS' : unpack17 sAcc' = EF3.add e (unpack17 sAcc) := by
      have hM : PNat + (S * PNat + 1) ≤ 256 ^ 17 := by
        have h1 : 8 * PNat + 1 ≤ 256 ^ 17 := by decide
        have h2 : S * PNat ≤ 7 * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega
      rw [unpack17_add' hM heB hsB, unpack17_pack17' e heC]
    have hstep' : RunsTo 85
        { ops := v2FnOps_111, ip := 49, codeSep := cs,
          stack := buf :: encodeScriptNum hAcc :: encodeScriptNum sAcc ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
          altStack := altStk, controlStack := .loop 48 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_111, ip := 83, codeSep := cs,
          stack := encodeBool (bufRem.size == 0) :: bufRem ::
                   encodeScriptNum hAcc' :: encodeScriptNum sAcc' ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 :: tailStk,
          altStack := altStk, controlStack := .loop 48 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      simpa only [Nat.add_sub_cancel] using hstep
    cases m with
    | zero =>
      have hEmpty : bufRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change bufRem.size = 0; exact hbufRemSz
        · intro i hi; change i < bufRem.size at hi; omega
      have hbeq : (bufRem.size == 0) = true := by rw [hbufRemSz]; rfl
      rw [hbeq, hEmpty] at hstep'
      refine ⟨hAcc', sAcc', hhB', hsB', ?_, ?_, ?_⟩
      · simp only [decodeEF3List, List.nil_append, hornerEF3From]; exact huH'
      · simp only [decodeEF3List, List.nil_append, sumEF3From]; exact huS'
      · refine rt_cast_cost (c1 := 85 + 1) (by omega) (runsTo_trans hstep' ?_)
        exact runsTo_until_exit _ 48 ctrl (encodeBool true) _ rfl hact
          (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c2 3 (by decide)]; rfl) rfl rfl (by decide)
    | succ m' =>
      have hbeq : (bufRem.size == 0) = false := by rw [hbufRemSz]; simp [BEq.beq]
      rw [hbeq] at hstep'
      have hremC : ∀ i < m' + 1, (decodeEF3_24 (bufRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex : bufRem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * i) (24 * (i + 1)) := by
          have h := ba_extract_extract buf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
          have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
          have ha2 : 0 + 24 * i = 24 * i := by omega
          rw [ha1, ha2] at h; exact h
        rw [hex]; exact hbufC i (by omega)
      obtain ⟨hOut, sOut, hhOut, hsOut, huHOut, huSOut, hrec⟩ :=
        ih (S + 1) (by omega) (by omega) bufRem hAcc' sAcc' hbufRemSz hremC hhB' hsB'
      have hlist : decodeEF3List buf (m' + 1 + 1) = decodeEF3List bufRem (m' + 1) ++ [e] := by
        change decodeEF3List buf (m' + 1) ++ [e] = decodeEF3List bufRem (m' + 1) ++ [e]
        congr 1
        exact (decodeEF3List_prefix buf (m' + 1) (m' + 1) (Nat.le_refl _) (by omega)).symm
      refine ⟨hOut, sOut, hhOut, by rwa [show S + 1 + (m' + 1) = S + (m' + 1 + 1) by omega] at hsOut, ?_, ?_, ?_⟩
      · rw [hlist, hornerEF3From_append_singleton, ← huH']; exact huHOut
      · rw [hlist, sumEF3From_append_singleton, ← huS']; exact huSOut
      · refine rt_cast_cost (c1 := 85 + 1 + 86 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hstep' ?_) hrec)
        exact runsTo_until_continue _ 48 ctrl (encodeBool false) _ rfl hact
          (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c2 3 (by decide)]; rfl) rfl rfl (by decide)

private theorem fn111_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (r cl0 p0 : EF3) (pTail : List EF3) (hOut sOut : Int)
    (st1 streamRem : ByteArray) (rounds : Nat) (rest altRest : List ByteArray)
    (hrC : r.canonical) (hclC : cl0.canonical) (hp0C : p0.canonical)
    (hhB : PackedBound (4 * PNat * PNat) hOut) (hsB : PackedBound (7 * PNat + 1) sOut)
    (huH : unpack17 hOut = hornerEF3 r pTail) (huS : unpack17 sOut = sumEF3 pTail) :
    let cl1 := scDeg8RoundSpec cl0 p0 pTail r
    RunsTo 163
      { ops := v2FnOps_111, ip := 84, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum hOut :: encodeScriptNum sOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum (pack17 p0) :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 131, codeSep := cs,
        stack := encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cl1
  have hlk4  := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk8  := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk19 := v2FnLookup_of_hasTable htbl v2FnLookup_19
  have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf11 := fitsNum_small 11 (by decide)
  let pk0 := pack17 p0
  let twoPk0 := pk0 + pk0
  let sumPk := sOut + twoPk0
  have hpk0B : PackedBound PNat pk0 := pack17_packedBound p0 hp0C
  have h2pk0B : PackedBound (2 * PNat) twoPk0 := packedBound_mono (by omega) (packedBound_add hpk0B hpk0B)
  have hsumB : PackedBound (9 * PNat + 1) sumPk := packedBound_mono (by omega) (packedBound_add hsB h2pk0B)
  have hsumUnp : unpack17 sumPk = EF3.add (sumEF3 pTail) (EF3.add p0 p0) := by
    have hM1 : PNat + PNat ≤ 256 ^ 17 := by decide
    have hM2 : (7 * PNat + 1) + 2 * PNat ≤ 256 ^ 17 := by decide
    rw [unpack17_add' hM2 hsB h2pk0B, huS, unpack17_add' hM1 hpk0B hpk0B, unpack17_pack17' p0 hp0C]
  let sumOther := EF3.add (sumEF3 pTail) (EF3.add p0 p0)
  let p1 := EF3.sub cl0 sumOther
  have hp1C : p1.canonical := EF3.sub_canonical _ _
  have hsumC : sumOther.canonical := EF3.add_canonical _ _
  have hA : RunsTo 29
      { ops := v2FnOps_111, ip := 84, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum hOut :: encodeScriptNum sOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum pk0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 94, codeSep := cs,
        stack := encodeScriptNum sumOther.c2 :: encodeScriptNum sumOther.c1 :: encodeScriptNum sumOther.c0 ::
                 encodeScriptNum hOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum pk0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h9p : 9 * PNat + 1 ≤ 128 * 256 ^ 16 := by decide
    have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hfpk0 : FitsNum pk0 := packedBound_fitsNum (by decide) hpk0B
    have hf2pk0 : FitsNum twoPk0 := packedBound_fitsNum (by decide) h2pk0B
    have hfsOut : FitsNum sOut := packedBound_fitsNum (by omega) hsB
    have hfsum : FitsNum sumPk := packedBound_fitsNum h9p hsumB
    rcases hsumB with ⟨u0, u1, u2, hu0, hu1, hu2, hsumEq⟩
    have hsumU : (⟨Int.ofNat u0 % P, Int.ofNat u1 % P, Int.ofNat u2 % P⟩ : EF3) = sumOther := by
      dsimp only [sumOther]; rw [← hsumUnp, hsumEq]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
    have hc0 : Int.ofNat u0 % P = sumOther.c0 := congrArg EF3.c0 hsumU
    have hc1 : Int.ofNat u1 % P = sumOther.c1 := congrArg EF3.c1 hsumU
    have hc2 : Int.ofNat u2 % P = sumOther.c2 := congrArg EF3.c2 hsumU
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 19 + 0)))))))))) (by decide)
    apply rt_drop hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 4 (by decide)]; rfl)
    apply rt_swap hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 5 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 6 (by decide)]; rfl)
    apply rt_dup hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 7 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 8 (by decide)]; rfl)
    apply rt_dup hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 9 (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 10 (by decide)]; rfl) hfpk0 hfpk0 hf2pk0
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 11 (by decide)]; rfl) hfsOut hf2pk0 hfsum
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 12 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 13 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, u0, u1, u2, _, by omega, by omega, by omega, by change encodeScriptNum sumPk :: _ = _; rw [hsumEq], by rw [hc0, hc1, hc2]⟩
    exact runsTo_refl _
  have hB1 : RunsTo 38
      { ops := v2FnOps_111, ip := 94, codeSep := cs,
        stack := encodeScriptNum sumOther.c2 :: encodeScriptNum sumOther.c1 :: encodeScriptNum sumOther.c0 ::
                 encodeScriptNum hOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem ::
                 encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum pk0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 108, codeSep := cs,
        stack := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
                 encodeScriptNum hOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum pk0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + 0)))))))))))))) (by decide)
    apply rt_smallInt 11 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 14 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 15 (by decide)]; rfl) hf11 rfl
    apply rt_smallInt 11 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 16 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 17 (by decide)]; rfl) hf11 rfl
    apply rt_smallInt 11 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 18 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 19 (by decide)]; rfl) hf11 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 20 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 21 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 22 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 23 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 24 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 25 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 26 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 27 (by decide)]; rfl) hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, cl0, sumOther, _, hclC, hsumC, rfl, rfl⟩
    exact runsTo_refl _
  have hB2 := run_pk17 (ops := v2FnOps_111) (ip := 108) (cs := cs) (a := p1)
    (r := encodeScriptNum hOut ::
          encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
          st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest)
    (alt := encodeScriptNum pk0 :: altRest) (ctrl := ctrl) (fn := fn) (tx := tx) (idx := idx) (cfg := cfg)
    hcfg hact hp1C (by rw [v2FnOps_111_size]; omega)
    (by rw [ops111_c2 28 (by decide)]; rfl) (by rw [ops111_c2 29 (by decide)]; rfl)
    (by rw [ops111_c2 30 (by decide)]; rfl) (by rw [ops111_c2 31 (by decide)]; rfl)
    (by rw [ops111_c2 32 (by decide)]; rfl) (by rw [ops111_c2 33 (by decide)]; rfl)
  let prod1 := mulCol17Pk (colsk r) (unpack17 hOut)
  let h1 := pack17 p1 + prod1
  let prod0 := mulCol17Pk (colsk r) (unpack17 h1)
  let h0 := prod0 + pk0
  have h4ppLt : 4 * PNat * PNat ≤ 128 * 256 ^ 16 := by decide
  have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hp1B : PackedBound PNat (pack17 p1) := pack17_packedBound p1 hp1C
  have hprod1B : PackedBound (3 * PNat * PNat) prod1 := mulCol17Pk_packedBound r (unpack17 hOut) hrC (unpack17_canonical' hOut)
  have hh1B : PackedBound (4 * PNat * PNat) h1 :=
    packedBound_mono (by decide : PNat + 3 * PNat * PNat ≤ 4 * PNat * PNat) (packedBound_add hp1B hprod1B)
  have hprod0B : PackedBound (3 * PNat * PNat) prod0 := mulCol17Pk_packedBound r (unpack17 h1) hrC (unpack17_canonical' h1)
  have hh0B : PackedBound (4 * PNat * PNat) h0 :=
    packedBound_mono (by decide : 3 * PNat * PNat + PNat ≤ 4 * PNat * PNat) (packedBound_add hprod0B hpk0B)
  have huH1 : unpack17 h1 = EF3.add p1 (EF3.mul r (hornerEF3 r pTail)) := by
    have hM : PNat + 3 * PNat * PNat ≤ 256 ^ 17 := by decide
    rw [unpack17_add' hM hp1B hprod1B, unpack17_pack17' p1 hp1C,
        unpack17_mulCol17Pk r (unpack17 hOut) hrC (unpack17_canonical' hOut), huH]
  have huH0 : unpack17 h0 = cl1 := by
    have hM : 3 * PNat * PNat + PNat ≤ 256 ^ 17 := by decide
    rw [unpack17_add' hM hprod0B hpk0B, unpack17_mulCol17Pk r (unpack17 h1) hrC (unpack17_canonical' h1),
        unpack17_pack17' p0 hp0C, huH1, ef3_add_comm']
    rfl
  have hC : RunsTo 90
      { ops := v2FnOps_111, ip := 114, codeSep := cs,
        stack := encodeScriptNum (pack17 p1) :: encodeScriptNum hOut ::
                 encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := encodeScriptNum pk0 :: altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 131, codeSep := cs,
        stack := encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hfp1 : FitsNum (pack17 p1) := packedBound_fitsNum (by decide) hp1B
    have hfprod1 : FitsNum prod1 := packedBound_fitsNum (by decide) hprod1B
    have hfh1 : FitsNum h1 := packedBound_fitsNum h4ppLt hh1B
    have hfprod0 : FitsNum prod0 := packedBound_fitsNum (by decide) hprod0B
    have hfpk0 : FitsNum pk0 := packedBound_fitsNum (by decide) hpk0B
    have hfh0 : FitsNum h0 := packedBound_fitsNum h4ppLt hh0B
    rcases hhB with ⟨x0, x1, x2, hx0, hx1, hx2, hhEq⟩
    have huOutEq : unpack17 hOut = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [hhEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    rcases hh1B with ⟨y0, y1, y2, hy0, hy1, hy2, hh1Eq⟩
    have hu1Eq : unpack17 h1 = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
      rw [hh1Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    rcases hh0B with ⟨z0, z1, z2, hz0, hz1, hz2, hh0Eq⟩
    have hu0Eq : (⟨Int.ofNat z0 % P, Int.ofNat z1 % P, Int.ofNat z2 % P⟩ : EF3) = cl1 := by
      rw [← huH0, hh0Eq]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
    have hcl0' : Int.ofNat z0 % P = cl1.c0 := congrArg EF3.c0 hu0Eq
    have hcl1' : Int.ofNat z1 % P = cl1.c1 := congrArg EF3.c1 hu0Eq
    have hcl2' : Int.ofNat z2 % P = cl1.c2 := congrArg EF3.c2 hu0Eq
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + 19 + 0))))))))))))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 34 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 35 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 36 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 37 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 38 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c2 39 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 0 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 1 (by decide)]; rfl) hf4 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn19_MUL_COL17_PK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 3 (by decide)]; rfl) hlk19 decode_v2FnBody_19
      ⟨hcfg, rfl, rfl, rfl, r, x0, x1, x2,
       encodeScriptNum (pack17 p1) ::
       encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
       st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
       hrC, by omega, by omega, by omega, by rw [hhEq], rfl⟩
    rw [← huOutEq]
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 4 (by decide)]; rfl) hfp1 hfprod1 hfh1
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 5 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn19_MUL_COL17_PK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 6 (by decide)]; rfl) hlk19 decode_v2FnBody_19
      ⟨hcfg, rfl, rfl, rfl, r, y0, y1, y2,
       st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
       hrC, by omega, by omega, by omega, by change encodeScriptNum h1 :: _ = _; rw [hh1Eq], rfl⟩
    rw [← hu1Eq]
    apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 7 (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 8 (by decide)]; rfl) hfprod0 hfpk0 hfh0
    apply rt_smallInt 4 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 9 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 10 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, z0, z1, z2,
       st1 :: streamRem :: encodeScriptNum (Int.ofNat rounds) :: rest,
       by omega, by omega, by omega, by change encodeScriptNum h0 :: _ = _; rw [hh0Eq], by rw [hcl0', hcl1', hcl2']⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hA hB1) hB2) hC)

private theorem fn111_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (cl1 : EF3) (st1 streamRem : ByteArray) (remLen : Nat) (hrem64 : remLen ≤ 64)
    (rest altStk : List ByteArray) :
    RunsTo 17
      { ops := v2FnOps_111, ip := 131, codeSep := cs,
        stack := encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat (remLen + 1)) :: rest,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 148, codeSep := cs,
        stack := encodeBool (remLen == 0) ::
                 encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                 st1 :: streamRem :: encodeScriptNum (Int.ofNat remLen) :: rest,
        altStack := altStk, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf5 := fitsNum_small 5 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 11 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 12 (by decide)]; rfl) hf5 rfl
  apply rt_1sub hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 13 (by decide)]; rfl)
    (fitsNum_small (remLen + 1) (by omega)) (by rw [ofNat_succ_sub_one']; exact fitsNum_small remLen (by omega))
  rw [ofNat_succ_sub_one']
  apply rt_dup hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 14 (by decide)]; rfl)
  apply rt_not hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 15 (by decide)]; rfl) (fitsNum_small remLen (by omega))
  rw [encodeNotInt_nat']
  apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 16 (by decide)]; rfl)
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 17 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 18 (by decide)]; rfl) hf5 rfl
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 19 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 20 (by decide)]; rfl) hf5 rfl
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 21 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 22 (by decide)]; rfl) hf5 rfl
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 23 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 24 (by decide)]; rfl) hf5 rfl
  apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 25 (by decide)]; rfl)
  apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 26 (by decide)]; rfl) hf5 rfl
  apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 27 (by decide)]; rfl)
  exact runsTo_refl _

private theorem fn111_one_round (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fnOut)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (w : ScDeg8RoundWitness) (remLen : Nat) (hrem64 : remLen ≤ 64)
    (st0 ch0 streamRem : ByteArray) (cl0 : EF3) (rest altOut : List ByteArray)
    (hst0Sz : st0.size ≤ 64) (hcl0C : cl0.canonical)
    (hok1 : (scDeg8Step st0 cl0 ch0 w).1) :
    let res := (scDeg8Step st0 cl0 ch0 w).2
    RunsTo (938 + 39 * (w.sqzK + 1))
      { ops := v2FnOps_111, ip := 3, codeSep := cs,
        stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 st0 :: (w.msg192 ++ streamRem) :: encodeScriptNum (Int.ofNat (remLen + 1)) :: rest,
        altStack := ch0 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 148, codeSep := cs,
        stack := encodeBool (remLen == 0) ::
                 encodeScriptNum res.2.1.c2 :: encodeScriptNum res.2.1.c1 :: encodeScriptNum res.2.1.c0 ::
                 res.1 :: streamRem :: encodeScriptNum (Int.ofNat remLen) :: rest,
        altStack := res.2.2 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro res
  rcases hok1 with ⟨hm192, hp0C, hpTailC, hsqz, hchSz⟩
  let stObs := obsSpec st0 w.msg192
  let st1 := (sqzEfIter w.sqzK stObs).1
  let r := (sqzEfIter w.sqzK stObs).2
  let ch1 := ch0 ++ encodeEF3_24 r
  let p0 := decodeEF3_24 (w.msg192.extract 0 24)
  let pRest := w.msg192.extract 24 192
  let pTail := decodeEF3List pRest 7
  let cl1 := scDeg8RoundSpec cl0 p0 pTail r
  have hrC : r.canonical := sqzEfIter_canonical w.sqzK stObs hsqz
  have hP1 := fn111_phase1 tx idx cfg hcfg fnOut htbl cs ctrl hact
    st0 ch0 w.msg192 streamRem cl0 w.sqzK (remLen + 1) rest altOut hst0Sz hm192 hsqz hchSz
  have hP2 := fn111_phase2 tx idx cfg hcfg fnOut htbl cs ctrl hact
    r st1 streamRem w.msg192
    (encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
     encodeScriptNum (Int.ofNat (remLen + 1)) :: rest)
    (ch1 :: altOut) hm192 hp0C
  have hpRestSz : pRest.size = 24 * 7 := by rw [ba_size_extract w.msg192 24 192 (by decide), hm192]; decide
  have hpRestC : ∀ i < 7, (decodeEF3_24 (pRest.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex : pRest.extract (24 * i) (24 * (i + 1)) = w.msg192.extract (24 * (i + 1)) (24 * (i + 2)) := by
      have h := ba_extract_extract w.msg192 24 192 (24 * i) 24 (by omega) (by omega)
      have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
      have ha2 : 24 + 24 * i = 24 * (i + 1) := by omega
      rw [ha1, ha2] at h; rw [show 24 * (i + 1) + 24 = 24 * (i + 2) by omega] at h; exact h
    rw [hex]; exact hpTailC i hi
  obtain ⟨hOut, sOut, hhOut, hsOut, huHOut, huSOut, hInner⟩ :=
    fn111_inner_loop tx idx cfg hcfg fnOut htbl cs ctrl hact
      r hrC 7 0 (by decide) (by decide) pRest 0 0
      (st1 :: streamRem ::
       encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
       encodeScriptNum (Int.ofNat (remLen + 1)) :: rest)
      (encodeScriptNum (pack17 p0) :: ch1 :: altOut)
      hpRestSz hpRestC (packedBound_mono (by decide) packedBound_zero) packedBound_zero
  rw [unpack17_zero, hornerEF3From_zero] at huHOut
  rw [unpack17_zero, sumEF3From_zero] at huSOut
  have hP3 := fn111_phase3 tx idx cfg hcfg fnOut htbl cs ctrl hact
    r cl0 p0 pTail hOut sOut st1 streamRem (remLen + 1) rest (ch1 :: altOut)
    hrC hcl0C hp0C hhOut (by simpa using hsOut) huHOut huSOut
  have hP4 := fn111_phase4 tx idx cfg hcfg fnOut cs ctrl hact
    cl1 st1 streamRem remLen hrem64 rest (ch1 :: altOut)
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hInner) hP3) hP4)

private theorem fn111_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fnOut)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (tailMsg : ByteArray) (rest altOut : List ByteArray)
    (ws : List ScDeg8RoundWitness) (st0 ch0 : ByteArray) (cl0 : EF3)
    (hlen1 : 1 ≤ ws.length) (hlen64 : ws.length ≤ 64)
    (hst0Sz : st0.size ≤ 64) (hcl0C : cl0.canonical)
    (hok : (scDeg8Spec ws st0 cl0 ch0).1) :
    let r := scDeg8Spec ws st0 cl0 ch0
    RunsTo r.2.2
      { ops := v2FnOps_111, ip := 3, codeSep := cs,
        stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                 st0 :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 149, codeSep := cs,
        stack := encodeScriptNum r.2.1.2.1.c2 :: encodeScriptNum r.2.1.2.1.c1 :: encodeScriptNum r.2.1.2.1.c0 ::
                 r.2.1.1 :: tailMsg :: encodeScriptNum 0 :: rest,
        altStack := r.2.1.2.2 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction ws generalizing st0 ch0 cl0 with
  | nil => simp at hlen1
  | cons w rem ih =>
    rcases hok with ⟨hok1, hokRem⟩
    have hstreamEq : scDeg8Stream (w :: rem) ++ tailMsg = w.msg192 ++ (scDeg8Stream rem ++ tailMsg) := by
      apply ba_ext; simp [scDeg8Stream, ba_data_append, Array.append_assoc]
    have hRound := fn111_one_round tx idx cfg hcfg fnOut htbl cs (.loop 2 false :: ctrl) hactL
      w rem.length (by simp at hlen64; omega) st0 ch0 (scDeg8Stream rem ++ tailMsg) cl0 rest altOut hst0Sz hcl0C hok1
    let step1 := (scDeg8Step st0 cl0 ch0 w).2
    have hst1Sz : step1.1.size ≤ 64 := by
      have hsqzSz : ∀ (k : Nat) (s : ByteArray), (sqzEfIter k s).1.size = 32 := by
        intro k; induction k with | zero => intro s; exact sha256_size _ | succ m ihs => intro s; exact ihs _
      have h := hsqzSz w.sqzK (obsSpec st0 w.msg192)
      change (sqzEfIter w.sqzK (obsSpec st0 w.msg192)).1.size ≤ 64; omega
    have hcl1C : step1.2.1.canonical := EF3.add_canonical _ _
    cases rem with
    | nil =>
      have hemptyTail : scDeg8Stream [] ++ tailMsg = tailMsg := by
        apply ba_ext; simp [scDeg8Stream, ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      rw [hemptyTail] at hRound
      rw [hstreamEq, hemptyTail]
      have hExit := runsTo_until_exit
        { ops := v2FnOps_111, ip := 148, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum step1.2.1.c2 :: encodeScriptNum step1.2.1.c1 ::
                   encodeScriptNum step1.2.1.c0 :: step1.1 :: tailMsg :: encodeScriptNum 0 :: rest,
          altStack := step1.2.2 :: altOut, controlStack := .loop 2 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 ctrl (encodeBool true) _ rfl hact
        (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c3 28 (by decide)]; rfl) rfl rfl (by decide)
      dsimp only
      have hEq1 : (scDeg8Spec [w] st0 cl0 ch0).2.1 = step1 := rfl
      have hEq2 : (scDeg8Spec [w] st0 cl0 ch0).2.2 = (939 + 39 * (w.sqzK + 1)) + 0 := rfl
      rw [hEq1, hEq2]
      exact rt_cast_cost (by omega) (runsTo_trans hRound hExit)
    | cons w2 rem2 =>
      have hbeq : ((w2 :: rem2).length == 0) = false := rfl
      rw [hbeq] at hRound
      have hrec := ih step1.1 step1.2.2 step1.2.1 (by simp) (by simp at hlen64 ⊢; omega) hst1Sz hcl1C hokRem
      dsimp only at hrec
      have hCont := runsTo_until_continue
        { ops := v2FnOps_111, ip := 148, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum step1.2.1.c2 :: encodeScriptNum step1.2.1.c1 ::
                   encodeScriptNum step1.2.1.c0 :: step1.1 :: (scDeg8Stream (w2 :: rem2) ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat (w2 :: rem2).length) :: rest,
          altStack := step1.2.2 :: altOut, controlStack := .loop 2 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 ctrl (encodeBool false) _ rfl hact
        (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c3 28 (by decide)]; rfl) rfl rfl (by decide)
      have hEq1 : (scDeg8Spec (w :: w2 :: rem2) st0 cl0 ch0).2.1 = (scDeg8Spec (w2 :: rem2) step1.1 step1.2.1 step1.2.2).2.1 := rfl
      have hEq2 : (scDeg8Spec (w :: w2 :: rem2) st0 cl0 ch0).2.2 =
          (939 + 39 * (w.sqzK + 1)) + (scDeg8Spec (w2 :: rem2) step1.1 step1.2.1 step1.2.2).2.2 := rfl
      dsimp only
      rw [hstreamEq, hEq1, hEq2]
      generalize (scDeg8Spec (w2 :: rem2) step1.1 step1.2.1 step1.2.2).2.2 = cRest at hrec ⊢
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hRound hCont) hrec)

/-- **Certified `v2FnBody_111` (`SC_DEG8`, 175 B, 153 ops):** full multi-round degree-8
    zero-check sumcheck loop with Fiat-Shamir observe, canonical `SQZ_EF` (`fn 41`),
    challenge accumulation, and 17B-slot `COLSK`/`MUL_COL17_PK` Horner evaluation
    proved equal to pure `F_{p^3}` `scDeg8RoundSpec`! -/
theorem cert_v2_fn111_SC_DEG8 :
    FnSpec v2FnOps_111 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ws : List ScDeg8RoundWitness) (st tailMsg : ByteArray) (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := scDeg8Spec ws st claim ByteArray.empty
        ok ∧ cost = 7 + runCost ∧
        sin = encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest ∧
        sout = chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, ws, st, tailMsg, claim, rest, hlen1, hlen64, hstSz, hclC, hok, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hPre : RunsTo 3
      { ops := v2FnOps_111, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 3, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := .loop 2 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 0 (by decide)]; rfl) (by decide) (by decide)
    apply rt_toAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c0 1 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp; rw [v2FnOps_111_size]; omega) (by dsimp; rw [ops111_c0 2 (by decide)]; rfl)
  have hMain := fn111_outer_loop tx idx cfg hcfg fnOut htbl cs ctrl hact tailMsg rest altOut ws st ByteArray.empty claim hlen1 hlen64 hstSz hclC hok
  have hf5 := fitsNum_small 5 (by decide)
  have hPost : RunsTo 4
      { ops := v2FnOps_111, ip := 149, codeSep := cs,
        stack := encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c2 ::
                 encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c1 ::
                 encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c0 ::
                 (scDeg8Spec ws st claim ByteArray.empty).2.1.1 :: tailMsg ::
                 encodeScriptNum 0 :: rest,
        altStack := (scDeg8Spec ws st claim ByteArray.empty).2.1.2.2 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_111, ip := 153, codeSep := cs,
        stack := (scDeg8Spec ws st claim ByteArray.empty).2.1.2.2 ::
                 encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c2 ::
                 encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c1 ::
                 encodeScriptNum (scDeg8Spec ws st claim ByteArray.empty).2.1.2.1.c0 ::
                 (scDeg8Spec ws st claim ByteArray.empty).2.1.1 :: tailMsg :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 29 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 30 (by decide)]; rfl) hf5 rfl
    apply rt_drop hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 31 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_111_size]; omega) (by rw [ops111_c3 32 (by decide)]; rfl)
    exact runsTo_refl _
  have hTot := runsTo_trans (runsTo_trans hPre hMain) hPost
  have hcEq : 3 + (scDeg8Spec ws st claim ByteArray.empty).2.2 + 4 =
              7 + (scDeg8Spec ws st claim ByteArray.empty).2.2 := by
    generalize (scDeg8Spec ws st claim ByteArray.empty).2.2 = rc; omega
  exact rt_cast_cost hcEq hTot

/-! ## Section 2: `v2FnBody_112` (`EVAL_SHIFT_T`, 251 B, 235 ops) -/

private theorem v2FnOps_112_c0_size : v2FnOps_112_c0.size = 40 := rfl
private theorem v2FnOps_112_c1_size : v2FnOps_112_c1.size = 40 := rfl
private theorem v2FnOps_112_c2_size : v2FnOps_112_c2.size = 40 := rfl
private theorem v2FnOps_112_c3_size : v2FnOps_112_c3.size = 40 := rfl
private theorem v2FnOps_112_c4_size : v2FnOps_112_c4.size = 40 := rfl
private theorem v2FnOps_112_c5_size : v2FnOps_112_c5.size = 35 := rfl

private theorem v2FnOps_112_size : v2FnOps_112.size = 235 := by
  simp only [v2FnOps_112, Array.size_append,
    v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size,
    v2FnOps_112_c3_size, v2FnOps_112_c4_size, v2FnOps_112_c5_size]

private theorem ops112_c0 (i : Nat) (hi : i < 40) :
    v2FnOps_112[i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c0[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size]; omega)]
  rw [Array.getElem_append_left (by rw [v2FnOps_112_c0_size]; omega)]; rfl

private theorem ops112_c1 (i : Nat) (hi : i < 40) :
    v2FnOps_112[40 + i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c1[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size]; omega)]
  rw [Array.getElem_append_right (by rw [v2FnOps_112_c0_size]; omega)]
  simp only [v2FnOps_112_c0_size, Nat.add_sub_cancel_left]; rfl

private theorem ops112_c2 (i : Nat) (hi : i < 40) :
    v2FnOps_112[80 + i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c2[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size]; omega)]
  simp only [show (v2FnOps_112_c0 ++ v2FnOps_112_c1).size = 80 from by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size], Nat.add_sub_cancel_left]; rfl

private theorem ops112_c3 (i : Nat) (hi : i < 40) :
    v2FnOps_112[120 + i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c3[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size]; omega)]
  simp only [show (v2FnOps_112_c0 ++ v2FnOps_112_c1 ++ v2FnOps_112_c2).size = 120 from by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size], Nat.add_sub_cancel_left]; rfl

private theorem ops112_c4 (i : Nat) (hi : i < 40) :
    v2FnOps_112[160 + i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c4[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size]; omega)]
  simp only [show (v2FnOps_112_c0 ++ v2FnOps_112_c1 ++ v2FnOps_112_c2 ++ v2FnOps_112_c3).size = 160 from by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size], Nat.add_sub_cancel_left]; rfl

private theorem ops112_c5 (i : Nat) (hi : i < 35) :
    v2FnOps_112[200 + i]'(by rw [v2FnOps_112_size]; omega) = v2FnOps_112_c5[i]'hi := by
  unfold v2FnOps_112
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size]; omega)]
  simp only [show (v2FnOps_112_c0 ++ v2FnOps_112_c1 ++ v2FnOps_112_c2 ++ v2FnOps_112_c3 ++ v2FnOps_112_c4).size = 200 from by simp only [Array.size_append, v2FnOps_112_c0_size, v2FnOps_112_c1_size, v2FnOps_112_c2_size, v2FnOps_112_c3_size, v2FnOps_112_c4_size], Nat.add_sub_cancel_left]; rfl

private theorem pack17_sub_add_P_packed' {M : Nat} {w : Int} {p : EF3}
    (hw : PackedBound M w) (hp : p.canonical) :
    PackedBound (M + PNat) (w - pack17 p + P_PACKED) := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hp0 := fpCanon_toNat_lt hp.1
  have hp1 := fpCanon_toNat_lt hp.2.1
  have hp2 := fpCanon_toNat_lt hp.2.2
  refine ⟨x0 + PNat - p.c0.toNat, x1 + PNat - p.c1.toNat, x2 + PNat - p.c2.toNat, by omega, by omega, by omega, ?_⟩
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P = Int.ofNat PNat := by decide
  unfold pack17 P_PACKED
  rw [hB1, hB2, hPeq, ← ofNat_toNat_eq hp.1.1, ← ofNat_toNat_eq hp.2.1.1, ← ofNat_toNat_eq hp.2.2.1]
  have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 ≤ q → b1 ≤ q → b2 ≤ q →
      (a0 + B * (a1 + B * a2)) + (q + q * B + q * (B * B)) =
      (b0 + b1 * B + b2 * (B * B)) + ((a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2))) := by
    intro B a0 a1 a2 b0 b1 b2 q hb0 hb1 hb2
    have e0 : b0 + (a0 + q - b0) = a0 + q := by omega
    have e1 : b1 + (a1 + q - b1) = a1 + q := by omega
    have e2 : b2 + (a2 + q - b2) = a2 + q := by omega
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have c1 : B * a1 = a1 * B := Nat.mul_comm _ _
    have c2 : B * (B * a2) = a2 * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c3 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
    have c4 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [c1, c2, c3, c4]
    have g1 : b1 * B + (a1 + q - b1) * B = a1 * B + q * B := by rw [← Nat.add_mul, e1, Nat.add_mul]
    have g2 : b2 * (B * B) + (a2 + q - b2) * (B * B) = a2 * (B * B) + q * (B * B) := by rw [← Nat.add_mul, e2, Nat.add_mul]
    omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17) x0 x1 x2 p.c0.toNat p.c1.toNat p.c2.toNat PNat (by omega) (by omega) (by omega))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast ⊢
  omega

private theorem expandEqSpec_2_bounds (r0 r1 : EF3) (_hr0 : r0.canonical) (hr1 : r1.canonical) :
    ∃ w3 w2 w1 w0 : Int,
      expandEqSpec [r0, r1] = [w3, w2, w1, w0] ∧
      PackedBound (3 * PNat) w3 ∧ PackedBound (3 * PNat) w2 ∧
      PackedBound (3 * PNat) w1 ∧ PackedBound (3 * PNat) w0 := by
  have h1 : P_PACKED + 1 - pack17 r1 = pack17 EF3.one - pack17 r1 + P_PACKED := by
    unfold pack17 EF3.one; simp; omega
  have hv1B : PackedBound (2 * PNat) (pack17 r1) := packedBound_mono (by omega) (pack17_packedBound r1 hr1)
  have hv0B : PackedBound (2 * PNat) (P_PACKED + 1 - pack17 r1) := by
    rw [h1]
    exact packedBound_mono (by omega)
      (pack17_sub_add_P_packed' (pack17_packedBound EF3.one (by unfold EF3.one EF3.canonical FpCanon P; decide)) hr1)
  unfold expandEqSpec expandEqRounds expandEqStep
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · exact packedBound_mono (by omega) (pack17_packedBound _ (EF3.mul_canonical _ _))
  · exact packedBound_mono (by omega) (pack17_sub_add_P_packed' hv1B (EF3.mul_canonical _ _))
  · exact packedBound_mono (by omega) (pack17_packedBound _ (EF3.mul_canonical _ _))
  · exact packedBound_mono (by omega) (pack17_sub_add_P_packed' hv0B (EF3.mul_canonical _ _))

private theorem ba_extract_split5 (bs : ByteArray) (hsz : bs.size = 120) :
    bs = concatBytes [bs.extract 0 24, bs.extract 24 48, bs.extract 48 72, bs.extract 72 96, bs.extract 96 120] := by
  have hjoin : ∀ (a : ByteArray) (i j k : Nat), i ≤ j → j ≤ k → k ≤ a.size →
      a.extract i j ++ a.extract j k = a.extract i k := fun a i j k hij hjk hk => by
    apply ba_ext
    rw [ba_data_append, ba_data_extract a i j hij, ba_data_extract a j k hjk, ba_data_extract a i k (by omega)]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
    have h1 : (a.data.toList.drop i).take (j - i) ++ (a.data.toList.drop j).take (k - j) =
              (a.data.toList.drop i).take (k - i) := by
      have hd : a.data.toList.drop j = (a.data.toList.drop i).drop (j - i) := by
        rw [List.drop_drop, show i + (j - i) = j by omega]
      rw [hd]
      have hsub : k - i = (j - i) + (k - j) := by omega
      rw [hsub, List.take_add]
    exact h1
  have hfull : bs.extract 0 120 = bs := by
    apply ba_ext; rw [ba_data_extract bs 0 120 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by change bs.size ≤ 120; omega)
  simp only [concatBytes]
  have hempty : ∀ x : ByteArray, x ++ ByteArray.empty = x := fun x => by
    apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  rw [hempty]
  rw [hjoin bs 72 96 120 (by decide) (by decide) (by omega),
      hjoin bs 48 72 120 (by decide) (by decide) (by omega),
      hjoin bs 24 48 120 (by decide) (by decide) (by omega),
      hjoin bs 0 24 120 (by decide) (by decide) (by omega), hfull]

private theorem fn112_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (x y : ByteArray) (rest altOut : List ByteArray)
    (hxSz : x.size = 168) (hySz : y.size = 168)
    (hxC : ∀ i < 5, (decodeEF3_24 (x.extract (24 * i) (24 * (i + 1)))).canonical)
    (hyC : ∀ i < 5, (decodeEF3_24 (y.extract (24 * i) (24 * (i + 1)))).canonical) :
    let xLo := x.extract 0 120; let xHi := x.extract 120 168
    let yLo := y.extract 0 120; let yHi := y.extract 120 168
    let eqLo := eqFoldSpec (EF3.eqFactor (decodeEF3_24 (x.extract 0 24)) (decodeEF3_24 (y.extract 0 24)))
      [(x.extract 24 48, y.extract 24 48), (x.extract 48 72, y.extract 48 72),
       (x.extract 72 96, y.extract 72 96), (x.extract 96 120, y.extract 96 120)]
    RunsTo 1056
      { ops := v2FnOps_112, ip := 0, codeSep := cs, stack := y :: x :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 25, codeSep := cs,
        stack := yLo :: xLo ::
                 encodeScriptNum EF3.zero.c2 :: encodeScriptNum EF3.zero.c1 :: encodeScriptNum EF3.zero.c0 ::
                 encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 :: rest,
        altStack := encodeEF3_24 eqLo :: xHi :: yHi :: altOut,
        controlStack := .loop 24 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro xLo xHi yLo yHi eqLo
  have hlk53 := v2FnLookup_of_hasTable htbl v2FnLookup_53
  have hlk2  := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hf120 := fitsNum_small 120 (by decide)
  have hf7 := fitsNum_small 7 (by decide)
  have hxLoSz : xLo.size = 120 := by rw [ba_size_extract x 0 120 (by decide), hxSz]; decide
  have hyLoSz : yLo.size = 120 := by rw [ba_size_extract y 0 120 (by decide), hySz]; decide
  have hexX : ∀ i < 5, xLo.extract (24 * i) (24 * (i + 1)) = x.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract x 0 120 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 0 + 24 * i = 24 * i := by omega
    rw [ha1, ha2] at h; exact h
  have hexY : ∀ i < 5, yLo.extract (24 * i) (24 * (i + 1)) = y.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract y 0 120 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 0 + 24 * i = 24 * i := by omega
    rw [ha1, ha2] at h; exact h
  have hxSplit : xLo = concatBytes [x.extract 0 24, x.extract 24 48, x.extract 48 72, x.extract 72 96, x.extract 96 120] := by
    have h := ba_extract_split5 xLo hxLoSz
    rw [hexX 0 (by decide), hexX 1 (by decide), hexX 2 (by decide), hexX 3 (by decide), hexX 4 (by decide)] at h
    exact h
  have hySplit : yLo = concatBytes [y.extract 0 24, y.extract 24 48, y.extract 48 72, y.extract 72 96, y.extract 96 120] := by
    have h := ba_extract_split5 yLo hyLoSz
    rw [hexY 0 (by decide), hexY 1 (by decide), hexY 2 (by decide), hexY 3 (by decide), hexY 4 (by decide)] at h
    exact h
  have heqLoC : eqLo.canonical := by
    dsimp only [eqLo, eqFoldSpec]; exact EF3.mul_canonical _ _
  have hA : RunsTo 1045
      { ops := v2FnOps_112, ip := 0, codeSep := cs, stack := y :: x :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 14, codeSep := cs, stack := yLo :: xLo :: rest,
        altStack := encodeEF3_24 eqLo :: xHi :: yHi :: altOut,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1011 + (1 + (1 + 20 + (1 + 0)))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 0 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_120]
    apply rt_split hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 1 (by decide)]; rfl) hf120 (by omega)
    rw [hySz]
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 2 (by decide)]; rfl)
    apply rt_swap hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 3 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 4 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_120]
    apply rt_split hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 5 (by decide)]; rfl) hf120 (by omega)
    rw [hxSz]
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 6 (by decide)]; rfl)
    apply rt_swap hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 7 (by decide)]; rfl)
    apply rt_2dup hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 8 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn53_EQ_FOLD_LOOP hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 10 (by decide)]; rfl) hlk53 decode_v2FnBody_53
      ⟨hcfg, htbl, rfl, rfl, (x.extract 0 24, y.extract 0 24),
       [(x.extract 24 48, y.extract 24 48), (x.extract 48 72, y.extract 48 72),
        (x.extract 72 96, y.extract 72 96), (x.extract 96 120, y.extract 96 120)],
       yLo :: xLo :: rest, by simp, by simp,
       by rw [ba_size_extract x 0 24 (by decide), hxSz]; decide,
       by rw [ba_size_extract y 0 24 (by decide), hySz]; decide,
       hxC 0 (by decide), hyC 0 (by decide),
       fun p hp => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with rfl | rfl | rfl | rfl
         · exact ⟨by rw [ba_size_extract x 24 48 (by decide), hxSz]; decide, by rw [ba_size_extract y 24 48 (by decide), hySz]; decide, hxC 1 (by decide), hyC 1 (by decide)⟩
         · exact ⟨by rw [ba_size_extract x 48 72 (by decide), hxSz]; decide, by rw [ba_size_extract y 48 72 (by decide), hySz]; decide, hxC 2 (by decide), hyC 2 (by decide)⟩
         · exact ⟨by rw [ba_size_extract x 72 96 (by decide), hxSz]; decide, by rw [ba_size_extract y 72 96 (by decide), hySz]; decide, hxC 3 (by decide), hyC 3 (by decide)⟩
         · exact ⟨by rw [ba_size_extract x 96 120 (by decide), hxSz]; decide, by rw [ba_size_extract y 96 120 (by decide), hySz]; decide, hxC 4 (by decide), hyC 4 (by decide)⟩,
       by simp, by change yLo :: xLo :: yLo :: xLo :: rest = _; rw [hxSplit, hySplit]; simp only [concatBytes, List.map_cons, List.map_nil], rfl⟩
    apply rt_smallInt 2 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 11 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 12 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, eqLo, yLo :: xLo :: rest, heqLoC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 13 (by decide)]; rfl)
    exact runsTo_refl _
  have hB : RunsTo 11
      { ops := v2FnOps_112, ip := 14, codeSep := cs, stack := yLo :: xLo :: rest,
        altStack := encodeEF3_24 eqLo :: xHi :: yHi :: altOut,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 25, codeSep := cs,
        stack := yLo :: xLo ::
                 encodeScriptNum EF3.zero.c2 :: encodeScriptNum EF3.zero.c1 :: encodeScriptNum EF3.zero.c0 ::
                 encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 :: rest,
        altStack := encodeEF3_24 eqLo :: xHi :: yHi :: altOut,
        controlStack := .loop 24 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))) (by decide)
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 14 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 15 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 16 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 17 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 18 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 7 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 20 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 21 (by decide)]; rfl) hf7 rfl
    apply rt_smallInt 7 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 22 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 23 (by decide)]; rfl) hf7 rfl
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_112_size]; omega) (by dsimp only; rw [ops112_c0 24 (by decide)]; rfl)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_loop_p1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (xBuf yBuf : ByteArray) (a b : EF3) (rest altBase : List ByteArray)
    (hxGe : 24 ≤ xBuf.size) (hyGe : 24 ≤ yBuf.size)
    (hxC : (decodeEF3_24 (xBuf.extract 0 24)).canonical)
    (hyC : (decodeEF3_24 (yBuf.extract 0 24)).canonical) :
    let xi := decodeEF3_24 (xBuf.extract 0 24)
    let yi := decodeEF3_24 (yBuf.extract 0 24)
    let xy := EF3.mul xi yi
    let xRem := xBuf.extract 24 xBuf.size
    let yRem := yBuf.extract 24 yBuf.size
    RunsTo 117
      { ops := v2FnOps_112, ip := 25, codeSep := cs,
        stack := yBuf :: xBuf ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 52, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := xRem :: yRem :: altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro xi yi xy xRem yRem
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hlk0  := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  have hx0Sz : (xBuf.extract 0 24).size = 24 := by rw [ba_size_extract xBuf 0 24 (by decide)]; omega
  have hy0Sz : (yBuf.extract 0 24).size = 24 := by rw [ba_size_extract yBuf 0 24 (by decide)]; omega
  have hA : RunsTo 57
      { ops := v2FnOps_112, ip := 25, codeSep := cs,
        stack := yBuf :: xBuf ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 38, codeSep := cs,
        stack := encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := xRem :: yRem :: altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + 0))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 25 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_24]
    apply rt_split hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 26 (by decide)]; rfl) hf24 hyGe
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 27 (by decide)]; rfl)
    apply rt_swap hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 28 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 29 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_24]
    apply rt_split hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 30 (by decide)]; rfl) hf24 hxGe
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 31 (by decide)]; rfl)
    apply rt_smallInt 12 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 32 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn12_UNPF_FAST hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 33 (by decide)]; rfl) hlk12 decode_v2FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, xBuf.extract 0 24, _, hx0Sz, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 34 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 35 (by decide)]; rfl) hf3 rfl
    apply rt_smallInt 12 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 36 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn12_UNPF_FAST hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 37 (by decide)]; rfl) hlk12 decode_v2FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, yBuf.extract 0 24, _, hy0Sz, rfl, rfl⟩
    exact runsTo_refl _
  have hB : RunsTo 60
      { ops := v2FnOps_112, ip := 38, codeSep := cs,
        stack := encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := xRem :: yRem :: altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 52, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := xRem :: yRem :: altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + 0)))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 38 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c0 39 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 0 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 1 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 2 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 3 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 4 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 5 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 7 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 8 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 9 (by decide)]; rfl) hf5 rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 10 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 11 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, xi, yi, _, hxC, hyC, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_loop_p2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (xi yi xy : EF3) (tailStk altStk : List ByteArray)
    (hxC : xi.canonical) (hyC : yi.canonical) (hxyC : xy.canonical) :
    let t1 := EF3.sub yi xy
    let t2 := EF3.sub xi xy
    RunsTo 82
      { ops := v2FnOps_112, ip := 52, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 86, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := encodeScriptNum t2.c0 :: encodeScriptNum t2.c1 :: encodeScriptNum t2.c2 ::
                    encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 :: altStk,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro t1 t2
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hf5 := fitsNum_small 5 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  have hA : RunsTo 41
      { ops := v2FnOps_112, ip := 52, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 69, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 :: altStk,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 13 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 14 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 15 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 16 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 17 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 18 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 19 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 20 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 21 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 22 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 23 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 24 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 25 (by decide)]; rfl) hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, yi, xy, _, hyC, hxyC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 26 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 27 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 28 (by decide)]; rfl)
    exact runsTo_refl _
  have hB : RunsTo 41
      { ops := v2FnOps_112, ip := 69, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 :: altStk,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 86, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 :: tailStk,
        altStack := encodeScriptNum t2.c0 :: encodeScriptNum t2.c1 :: encodeScriptNum t2.c2 ::
                    encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 :: altStk,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 29 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 30 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 31 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 32 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 33 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 34 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 35 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 36 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 37 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 38 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c1 39 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 0 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 1 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 2 (by decide)]; rfl) hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, xi, xy, _, hxC, hxyC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 3 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 4 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 5 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_loop_p3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (xi yi xy b : EF3) (tailStk altStk : List ByteArray)
    (hxC : xi.canonical) (hyC : yi.canonical) (hxyC : xy.canonical) (hbC : b.canonical) :
    let twoXY := EF3.add xy xy
    let onePlus2XY : EF3 := ⟨(twoXY.c0 + 1) % P, twoXY.c1, twoXY.c2⟩
    let eqi := EF3.sub (EF3.sub onePlus2XY yi) xi
    let bEq := EF3.mul b eqi
    RunsTo 143
      { ops := v2FnOps_112, ip := 86, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 119, codeSep := cs,
        stack := encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro twoXY onePlus2XY eqi bEq
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hf2 := fitsNum_small 2 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have h2C : twoXY.canonical := EF3.add_canonical _ _
  have h1pC : onePlus2XY.canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩, h2C.2.1, h2C.2.2⟩
  have htm : Int.tmod (twoXY.c0 + 1) P = (twoXY.c0 + 1) % P :=
    tmod_eq_emod_of_nonneg _ _ (by have := h2C.1.1; omega) (by decide)
  have hf2c0 : FitsNum twoXY.c0 := fitsNum_canon h2C.1
  have hf2c01 : FitsNum (twoXY.c0 + 1) :=
    fitsNum_of_nonneg_lt (bound := P + 1) (by have := h2C.1.1; omega) (by have := h2C.1.2; omega) (by decide)
  have hfMod : FitsNum (Int.tmod (twoXY.c0 + 1) P) := by rw [htm]; exact fitsNum_canon h1pC.1
  have hA : RunsTo 31
      { ops := v2FnOps_112, ip := 86, codeSep := cs,
        stack := encodeScriptNum xy.c2 :: encodeScriptNum xy.c1 :: encodeScriptNum xy.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 101, codeSep := cs,
        stack := encodeScriptNum onePlus2XY.c2 :: encodeScriptNum onePlus2XY.c1 :: encodeScriptNum onePlus2XY.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_smallInt 2 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 7 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 8 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 9 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 2 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 10 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 11 (by decide)]; rfl) hf2 rfl
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 12 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 13 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, xy, xy, _, hxyC, hxyC, rfl, rfl⟩
    apply rt_rot hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 14 (by decide)]; rfl)
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 15 (by decide)]; rfl)
    apply rt_add hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 16 (by decide)]; rfl) hf2c0 (fitsNum_small 1 (by decide)) hf2c01
    apply rt_push (.direct 9) pGoldilocksBytes hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 17 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks]
    apply rt_mod hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 18 (by decide)]; rfl) hf2c01 fitsNum_P pGoldilocks_ne_zero hfMod
    rw [htm]
    apply rt_rot hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 19 (by decide)]; rfl)
    apply rt_rot hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 20 (by decide)]; rfl)
    exact runsTo_refl _
  have hB : RunsTo 112
      { ops := v2FnOps_112, ip := 101, codeSep := cs,
        stack := encodeScriptNum onePlus2XY.c2 :: encodeScriptNum onePlus2XY.c1 :: encodeScriptNum onePlus2XY.c0 ::
                 encodeScriptNum yi.c2 :: encodeScriptNum yi.c1 :: encodeScriptNum yi.c0 ::
                 encodeScriptNum xi.c2 :: encodeScriptNum xi.c1 :: encodeScriptNum xi.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 119, codeSep := cs,
        stack := encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 :: tailStk,
        altStack := altStk, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + 0)))))))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 21 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 22 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 23 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 24 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 25 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 26 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 27 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 28 (by decide)]; rfl) hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, onePlus2XY, yi, _, h1pC, hyC, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 29 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 30 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 31 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 32 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 33 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 34 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 35 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 36 (by decide)]; rfl) hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, EF3.sub onePlus2XY yi, xi, _, EF3.sub_canonical _ _, hxC, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 37 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 38 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, b, eqi, _, hbC, EF3.sub_canonical _ _, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_loop_p4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (a bEq t1 t2 : EF3) (xRem yRem : ByteArray) (rest altBase : List ByteArray)
    (haC : a.canonical) (hbEqC : bEq.canonical) (ht1C : t1.canonical) (ht2C : t2.canonical)
    (hyRemSz : yRem.size ≤ 120) :
    let a' := EF3.mul a t2
    let b' := EF3.add (EF3.mul a t1) bEq
    RunsTo 142
      { ops := v2FnOps_112, ip := 119, codeSep := cs,
        stack := encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := encodeScriptNum t2.c0 :: encodeScriptNum t2.c1 :: encodeScriptNum t2.c2 ::
                    encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 ::
                    xRem :: yRem :: altBase,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 153, codeSep := cs,
        stack := encodeBool (yRem.size == 0) :: yRem :: xRem ::
                 encodeScriptNum b'.c2 :: encodeScriptNum b'.c1 :: encodeScriptNum b'.c0 ::
                 encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 :: rest,
        altStack := altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro a' b'
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hf5 := fitsNum_small 5 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  let aT1 := EF3.mul a t1
  have hA : RunsTo 57
      { ops := v2FnOps_112, ip := 119, codeSep := cs,
        stack := encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := encodeScriptNum t2.c0 :: encodeScriptNum t2.c1 :: encodeScriptNum t2.c2 ::
                    encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 ::
                    xRem :: yRem :: altBase,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 130, codeSep := cs,
        stack := encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 ::
                 encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 ::
                    xRem :: yRem :: altBase,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + 0))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c2 39 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 0 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 2 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 3 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 4 (by decide)]; rfl) hf5 rfl
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 5 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 6 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 7 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 8 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 9 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, a, t2, _, haC, ht2C, rfl, rfl⟩
    exact runsTo_refl _
  have hB : RunsTo 85
      { ops := v2FnOps_112, ip := 130, codeSep := cs,
        stack := encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 ::
                 encodeScriptNum bEq.c2 :: encodeScriptNum bEq.c1 :: encodeScriptNum bEq.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 ::
                    xRem :: yRem :: altBase,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 153, codeSep := cs,
        stack := encodeBool (yRem.size == 0) :: yRem :: xRem ::
                 encodeScriptNum b'.c2 :: encodeScriptNum b'.c1 :: encodeScriptNum b'.c0 ::
                 encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 :: rest,
        altStack := altBase, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 10 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 11 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 12 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 13 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 14 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 15 (by decide)]; rfl) hf8 rfl
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 16 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 17 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 18 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 20 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, a, t1, _, haC, ht1C, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 21 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 22 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 23 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 24 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 25 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 26 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 27 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 28 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, aT1, bEq, _, EF3.mul_canonical _ _, hbEqC, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 29 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 30 (by decide)]; rfl)
    apply rt_size hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 31 (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 32 (by decide)]; rfl) (fitsNum_small yRem.size (by omega))
    rw [encodeNotInt_nat']
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ps : List (ByteArray × ByteArray)) (a b : EF3) (rest altBase : List ByteArray)
    (hne : 1 ≤ ps.length) (hle : ps.length ≤ 5)
    (haC : a.canonical) (hbC : b.canonical)
    (hps : ∀ p ∈ ps, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical) :
    let res := shiftIncLoop (ps.map (fun p => (decodeEF3_24 p.1, decodeEF3_24 p.2))) (a, b)
    RunsTo (485 * ps.length)
      { ops := v2FnOps_112, ip := 25, codeSep := cs,
        stack := concatBytes (ps.map Prod.snd) :: concatBytes (ps.map Prod.fst) ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := altBase, controlStack := .loop 24 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 154, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty ::
                 encodeScriptNum res.2.c2 :: encodeScriptNum res.2.c1 :: encodeScriptNum res.2.c0 ::
                 encodeScriptNum res.1.c2 :: encodeScriptNum res.1.c1 :: encodeScriptNum res.1.c0 :: rest,
        altStack := altBase, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 24 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hconcatSz : ∀ (l : List ByteArray), (∀ c ∈ l, c.size = 24) → (concatBytes l).size = 24 * l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c tl ih =>
      intro hc
      simp only [concatBytes, List.length_cons]
      rw [ba_size_append'', hc c (List.Mem.head _), ih (fun u hu => hc u (List.Mem.tail _ hu))]
      omega
  induction ps generalizing a b with
  | nil => simp at hne
  | cons p tl ih =>
    obtain ⟨hp1Sz, hp2Sz, hp1C, hp2C⟩ := hps p (List.Mem.head _)
    have htl : ∀ q ∈ tl, q.1.size = 24 ∧ q.2.size = 24 ∧ (decodeEF3_24 q.1).canonical ∧ (decodeEF3_24 q.2).canonical :=
      fun q hq => hps q (List.Mem.tail _ hq)
    let xBuf := concatBytes ((p :: tl).map Prod.fst)
    let yBuf := concatBytes ((p :: tl).map Prod.snd)
    let xRem := concatBytes (tl.map Prod.fst)
    let yRem := concatBytes (tl.map Prod.snd)
    have hxEq : xBuf = p.1 ++ xRem := rfl
    have hyEq : yBuf = p.2 ++ yRem := rfl
    have hxEx0 : xBuf.extract 0 24 = p.1 := by rw [hxEq, ← hp1Sz]; exact ba_extract_append_left'' _ _
    have hyEx0 : yBuf.extract 0 24 = p.2 := by rw [hyEq, ← hp2Sz]; exact ba_extract_append_left'' _ _
    have hxExR : xBuf.extract 24 xBuf.size = xRem := by rw [hxEq, ← hp1Sz]; exact ba_extract_append_right'' _ _
    have hyExR : yBuf.extract 24 yBuf.size = yRem := by rw [hyEq, ← hp2Sz]; exact ba_extract_append_right'' _ _
    have hxGe : 24 ≤ xBuf.size := by rw [hxEq, ba_size_append'', hp1Sz]; omega
    have hyGe : 24 ≤ yBuf.size := by rw [hyEq, ba_size_append'', hp2Sz]; omega
    have hyRemSz : yRem.size = 24 * tl.length := by
      have h := hconcatSz (tl.map Prod.snd) (fun c hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩; exact (htl q hq).2.1)
      simpa [yRem] using h
    let xi := decodeEF3_24 p.1; let yi := decodeEF3_24 p.2
    let xy := EF3.mul xi yi
    let t1 := EF3.sub yi xy; let t2 := EF3.sub xi xy
    let twoXY := EF3.add xy xy
    let onePlus2XY : EF3 := ⟨(twoXY.c0 + 1) % P, twoXY.c1, twoXY.c2⟩
    let eqi := EF3.sub (EF3.sub onePlus2XY yi) xi
    let bEq := EF3.mul b eqi
    let a' := EF3.mul a t2
    let b' := EF3.add (EF3.mul a t1) bEq
    have hP1 := fn112_loop_p1 tx idx cfg hcfg fn htbl cs (.loop 24 false :: ctrl) hactL
      xBuf yBuf a b rest altBase hxGe hyGe (by rw [hxEx0]; exact hp1C) (by rw [hyEx0]; exact hp2C)
    dsimp only at hP1; rw [hxEx0, hyEx0, hxExR, hyExR] at hP1
    have hP2 := fn112_loop_p2 tx idx cfg hcfg fn htbl cs (.loop 24 false :: ctrl) hactL
      xi yi xy (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      (xRem :: yRem :: altBase) hp1C hp2C (EF3.mul_canonical _ _)
    have hP3 := fn112_loop_p3 tx idx cfg hcfg fn htbl cs (.loop 24 false :: ctrl) hactL
      xi yi xy b (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      (encodeScriptNum t2.c0 :: encodeScriptNum t2.c1 :: encodeScriptNum t2.c2 ::
       encodeScriptNum t1.c0 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c2 :: xRem :: yRem :: altBase)
      hp1C hp2C (EF3.mul_canonical _ _) hbC
    have hP4 := fn112_loop_p4 tx idx cfg hcfg fn htbl cs (.loop 24 false :: ctrl) hactL
      a bEq t1 t2 xRem yRem rest altBase haC (EF3.mul_canonical _ _) (EF3.sub_canonical _ _) (EF3.sub_canonical _ _)
      (by simp at hle; omega)
    have hIter := runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4
    cases tl with
    | nil =>
      have hbeq : (yRem.size == 0) = true := by rw [hyRemSz]; rfl
      rw [hbeq] at hIter
      have hExit := runsTo_until_exit
        { ops := v2FnOps_112, ip := 153, codeSep := cs,
          stack := encodeBool true :: ByteArray.empty :: ByteArray.empty ::
                   encodeScriptNum b'.c2 :: encodeScriptNum b'.c1 :: encodeScriptNum b'.c0 ::
                   encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 :: rest,
          altStack := altBase, controlStack := .loop 24 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        24 ctrl (encodeBool true) _ rfl hact
        (by dsimp only; rw [v2FnOps_112_size]; omega) (by dsimp only; rw [ops112_c3 33 (by decide)]; rfl) rfl rfl (by decide)
      exact rt_cast_cost (by simp only [List.length_cons, List.length_nil]) (runsTo_trans hIter hExit)
    | cons p2 tl2 =>
      have hbeq : (yRem.size == 0) = false := by rw [hyRemSz]; simp [BEq.beq]
      rw [hbeq] at hIter
      have hCont := runsTo_until_continue
        { ops := v2FnOps_112, ip := 153, codeSep := cs,
          stack := encodeBool false :: concatBytes ((p2 :: tl2).map Prod.snd) :: concatBytes ((p2 :: tl2).map Prod.fst) ::
                   encodeScriptNum b'.c2 :: encodeScriptNum b'.c1 :: encodeScriptNum b'.c0 ::
                   encodeScriptNum a'.c2 :: encodeScriptNum a'.c1 :: encodeScriptNum a'.c0 :: rest,
          altStack := altBase, controlStack := .loop 24 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        24 ctrl (encodeBool false) _ rfl hact
        (by dsimp only; rw [v2FnOps_112_size]; omega) (by dsimp only; rw [ops112_c3 33 (by decide)]; rfl) rfl rfl (by decide)
      have hrec := ih a' b' (by simp) (by simp at hle ⊢; omega) (EF3.mul_canonical _ _) (EF3.add_canonical _ _) htl
      have hStep : shiftIncStep (decodeEF3_24 p.1) (decodeEF3_24 p.2) (a, b) = (a', b') := rfl
      have hLoopEq : shiftIncLoop ((p :: p2 :: tl2).map fun p => (decodeEF3_24 p.1, decodeEF3_24 p.2)) (a, b) =
          shiftIncLoop ((p2 :: tl2).map fun p => (decodeEF3_24 p.1, decodeEF3_24 p.2)) (a', b') := by
        simp only [List.map_cons, shiftIncLoop, hStep]
      rw [hLoopEq]
      exact rt_cast_cost (by simp only [List.length_cons]; omega) (runsTo_trans (runsTo_trans hIter hCont) hrec)

private theorem fn112_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (aF bF eqLo : EF3) (xHi yHi : ByteArray) (rest altOut : List ByteArray)
    (haC : aF.canonical) (hbC : bF.canonical)
    (hxHiSz : xHi.size = 48) (hyHiSz : yHi.size = 48)
    (hxHiC : ∀ i < 2, (decodeEF3_24 (xHi.extract (24 * i) (24 * (i + 1)))).canonical)
    (hyHiC : ∀ i < 2, (decodeEF3_24 (yHi.extract (24 * i) (24 * (i + 1)))).canonical) :
    let cyc5 := EF3.add aF bF
    let exW := expandEqSpec (decodeEF3List xHi 2)
    let eyW := expandEqSpec (decodeEF3List yHi 2)
    RunsTo 744
      { ops := v2FnOps_112, ip := 154, codeSep := cs,
        stack := ByteArray.empty :: ByteArray.empty ::
                 encodeScriptNum bF.c2 :: encodeScriptNum bF.c1 :: encodeScriptNum bF.c0 ::
                 encodeScriptNum aF.c2 :: encodeScriptNum aF.c1 :: encodeScriptNum aF.c0 :: rest,
        altStack := encodeEF3_24 eqLo :: xHi :: yHi :: altOut,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 166, codeSep := cs,
        stack := eyW.map encodeScriptNum ++ exW.map encodeScriptNum ++
                 encodeEF3_24 eqLo :: encodeEF3_24 cyc5 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cyc5 exW eyW
  have hlk1  := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk2  := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hlk51 := v2FnLookup_of_hasTable htbl v2FnLookup_51
  apply rt_cast_cost (c1 := 1 + (1 + (1 + 16 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + 348 + (1 + (1 + (1 + 348 + 0)))))))))))) (by decide)
  apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 34 (by decide)]; rfl)
  apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 35 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 36 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, aF, bF, rest, haC, hbC, rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 37 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 38 (by decide)]; rfl) hlk2 decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, cyc5, rest, EF3.add_canonical _ _, rfl, rfl⟩
  apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c3 39 (by decide)]; rfl)
  apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 0 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 1 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn51_EXPAND_EQ hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 2 (by decide)]; rfl) hlk51 decode_v2FnBody_51
    ⟨hcfg, htbl, rfl, rfl, 2, xHi, encodeEF3_24 eqLo :: encodeEF3_24 cyc5 :: rest, by decide, by decide, hxHiSz, hxHiC, by decide, rfl, rfl⟩
  apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 3 (by decide)]; rfl)
  apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 4 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn51_EXPAND_EQ hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 5 (by decide)]; rfl) hlk51 decode_v2FnBody_51
    ⟨hcfg, htbl, rfl, rfl, 2, yHi, exW.map encodeScriptNum ++ encodeEF3_24 eqLo :: encodeEF3_24 cyc5 :: rest, by decide, by decide, hyHiSz, hyHiC, by decide, rfl, rfl⟩
  rw [List.append_assoc]
  exact runsTo_refl _

private theorem fn112_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (wx3 wx2 wx1 wx0 wy3 wy2 wy1 wy0 : Int) (eqLo cyc5 : EF3) (rest altOut : List ByteArray)
    (hbx1 : PackedBound (3 * PNat) wx1) (hbx0 : PackedBound (3 * PNat) wx0)
    (hby2 : PackedBound (3 * PNat) wy2) (hby1 : PackedBound (3 * PNat) wy1)
    (heqLoC : eqLo.canonical) :
    let ex1 := unpack17 wx1; let ex0 := unpack17 wx0
    let ey2 := unpack17 wy2; let ey1 := unpack17 wy1
    let sameSlot := EF3.mul (EF3.add (EF3.mul ex0 ey1) (EF3.mul ex1 ey2)) eqLo
    let frame10 := encodeScriptNum wy3 :: encodeScriptNum wy2 :: encodeScriptNum wy1 :: encodeScriptNum wy0 ::
                   encodeScriptNum wx3 :: encodeScriptNum wx2 :: encodeScriptNum wx1 :: encodeScriptNum wx0 ::
                   encodeEF3_24 eqLo :: encodeEF3_24 cyc5 :: rest
    RunsTo 280
      { ops := v2FnOps_112, ip := 166, codeSep := cs, stack := frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 194, codeSep := cs,
        stack := encodeScriptNum sameSlot.c2 :: encodeScriptNum sameSlot.c1 :: encodeScriptNum sameSlot.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro ex1 ex0 ey2 ey1 sameSlot frame10
  have hlk4  := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk0  := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk1  := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hf5 := fitsNum_small 5 (by decide); have hf7 := fitsNum_small 7 (by decide)
  have hf9 := fitsNum_small 9 (by decide); have hf11 := fitsNum_small 11 (by decide)
  have h3p : 3 * PNat ≤ 128 * 256 ^ 16 := by decide
  have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rcases hbx0 with ⟨a0, a1, a2, ha0, ha1, ha2, hwx0⟩
  rcases hby1 with ⟨b0, b1, b2, hb0, hb1, hb2, hwy1⟩
  rcases hbx1 with ⟨c0, c1, c2, hc0, hc1, hc2, hwx1⟩
  rcases hby2 with ⟨d0, d1, d2, hd0, hd1, hd2, hwy2⟩
  have hex0Eq : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = ex0 := by
    dsimp only [ex0]; rw [hwx0]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hey1Eq : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = ey1 := by
    dsimp only [ey1]; rw [hwy1]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hex1Eq : (⟨Int.ofNat c0 % P, Int.ofNat c1 % P, Int.ofNat c2 % P⟩ : EF3) = ex1 := by
    dsimp only [ex1]; rw [hwx1]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hey2Eq : (⟨Int.ofNat d0 % P, Int.ofNat d1 % P, Int.ofNat d2 % P⟩ : EF3) = ey2 := by
    dsimp only [ey2]; rw [hwy2]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  let tA := EF3.mul ex0 ey1
  let tB := EF3.mul ex1 ey2
  have hA : RunsTo 94
      { ops := v2FnOps_112, ip := 166, codeSep := cs, stack := frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 176, codeSep := cs,
        stack := encodeScriptNum tA.c2 :: encodeScriptNum tA.c1 :: encodeScriptNum tA.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + 46 + 0)))))))))) (by decide)
    apply rt_smallInt 7 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 7 (by decide)]; rfl) hf7 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 8 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 9 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, frame10, by omega, by omega, by omega, by rw [hwx0], rfl⟩
    rw [show Int.ofNat a2 % P = ex0.c2 from congrArg EF3.c2 hex0Eq,
        show Int.ofNat a1 % P = ex0.c1 from congrArg EF3.c1 hex0Eq,
        show Int.ofNat a0 % P = ex0.c0 from congrArg EF3.c0 hex0Eq]
    apply rt_smallInt 5 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 10 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 11 (by decide)]; rfl) hf5 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 12 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 13 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, b0, b1, b2, _, by omega, by omega, by omega, by rw [hwy1], rfl⟩
    rw [show Int.ofNat b2 % P = ey1.c2 from congrArg EF3.c2 hey1Eq,
        show Int.ofNat b1 % P = ey1.c1 from congrArg EF3.c1 hey1Eq,
        show Int.ofNat b0 % P = ey1.c0 from congrArg EF3.c0 hey1Eq]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 14 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 15 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, ex0, ey1, frame10, unpack17_canonical' _, unpack17_canonical' _, rfl, rfl⟩
    exact runsTo_refl _
  have hB : RunsTo 186
      { ops := v2FnOps_112, ip := 176, codeSep := cs,
        stack := encodeScriptNum tA.c2 :: encodeScriptNum tA.c1 :: encodeScriptNum tA.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 194, codeSep := cs,
        stack := encodeScriptNum sameSlot.c2 :: encodeScriptNum sameSlot.c1 :: encodeScriptNum sameSlot.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + 0)))))))))))))))))) (by decide)
    apply rt_smallInt 9 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 16 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 17 (by decide)]; rfl) hf9 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 18 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 19 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, c0, c1, c2, _, by omega, by omega, by omega, by rw [hwx1], rfl⟩
    rw [show Int.ofNat c2 % P = ex1.c2 from congrArg EF3.c2 hex1Eq,
        show Int.ofNat c1 % P = ex1.c1 from congrArg EF3.c1 hex1Eq,
        show Int.ofNat c0 % P = ex1.c0 from congrArg EF3.c0 hex1Eq]
    apply rt_smallInt 7 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 20 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 21 (by decide)]; rfl) hf7 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 22 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 23 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, d0, d1, d2, _, by omega, by omega, by omega, by rw [hwy2], rfl⟩
    rw [show Int.ofNat d2 % P = ey2.c2 from congrArg EF3.c2 hey2Eq,
        show Int.ofNat d1 % P = ey2.c1 from congrArg EF3.c1 hey2Eq,
        show Int.ofNat d0 % P = ey2.c0 from congrArg EF3.c0 hey2Eq]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 24 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 25 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, ex1, ey2, _, unpack17_canonical' _, unpack17_canonical' _, rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 26 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 27 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, tA, tB, frame10, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 28 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 29 (by decide)]; rfl) hf11 rfl
    apply rt_smallInt 12 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 30 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn12_UNPF_FAST hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 31 (by decide)]; rfl) hlk12 decode_v2FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 eqLo, _, encodeEF3_24_size eqLo, rfl, rfl⟩
    rw [decodeEF3_24_encodeEF3_24 eqLo heqLoC]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 32 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 33 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add tA tB, eqLo, frame10, EF3.add_canonical _ _, heqLoC, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn112_phase5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (wx3 wx2 wx1 wx0 wy3 wy2 wy1 wy0 : Int) (eqLo cyc5 sameSlot : EF3) (rest altOut : List ByteArray)
    (hbx3 : PackedBound (3 * PNat) wx3) (hbx2 : PackedBound (3 * PNat) wx2)
    (hby3 : PackedBound (3 * PNat) wy3) (hby0 : PackedBound (3 * PNat) wy0)
    (hcycC : cyc5.canonical) (hsameC : sameSlot.canonical) :
    let ex3 := unpack17 wx3; let ex2 := unpack17 wx2
    let ey3 := unpack17 wy3; let ey0 := unpack17 wy0
    let nextSlot := EF3.mul (EF3.add (EF3.mul ex2 ey0) (EF3.mul ex3 ey3)) cyc5
    let out := EF3.add sameSlot nextSlot
    let frame10 := encodeScriptNum wy3 :: encodeScriptNum wy2 :: encodeScriptNum wy1 :: encodeScriptNum wy0 ::
                   encodeScriptNum wx3 :: encodeScriptNum wx2 :: encodeScriptNum wx1 :: encodeScriptNum wx0 ::
                   encodeEF3_24 eqLo :: encodeEF3_24 cyc5 :: rest
    RunsTo 309
      { ops := v2FnOps_112, ip := 194, codeSep := cs,
        stack := encodeScriptNum sameSlot.c2 :: encodeScriptNum sameSlot.c1 :: encodeScriptNum sameSlot.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 235, codeSep := cs,
        stack := encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro ex3 ex2 ey3 ey0 nextSlot out frame10
  have hlk4  := v2FnLookup_of_hasTable htbl v2FnLookup_4
  have hlk0  := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk1  := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk12 := v2FnLookup_of_hasTable htbl v2FnLookup_12
  have hf8 := fitsNum_small 8 (by decide); have hf9 := fitsNum_small 9 (by decide)
  have hf10 := fitsNum_small 10 (by decide); have hf15 := fitsNum_small 15 (by decide)
  have h3p : 3 * PNat ≤ 128 * 256 ^ 16 := by decide
  have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rcases hbx2 with ⟨a0, a1, a2, ha0, ha1, ha2, hwx2⟩
  rcases hby0 with ⟨b0, b1, b2, hb0, hb1, hb2, hwy0⟩
  rcases hbx3 with ⟨c0, c1, c2, hc0, hc1, hc2, hwx3⟩
  rcases hby3 with ⟨d0, d1, d2, hd0, hd1, hd2, hwy3⟩
  have hex2Eq : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = ex2 := by
    dsimp only [ex2]; rw [hwx2]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hey0Eq : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = ey0 := by
    dsimp only [ey0]; rw [hwy0]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hex3Eq : (⟨Int.ofNat c0 % P, Int.ofNat c1 % P, Int.ofNat c2 % P⟩ : EF3) = ex3 := by
    dsimp only [ex3]; rw [hwx3]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  have hey3Eq : (⟨Int.ofNat d0 % P, Int.ofNat d1 % P, Int.ofNat d2 % P⟩ : EF3) = ey3 := by
    dsimp only [ey3]; rw [hwy3]; exact (unpack17_of_packed (by omega) (by omega) (by omega)).symm
  let tC := EF3.mul ex2 ey0
  let tD := EF3.mul ex3 ey3
  let sameStk := encodeScriptNum sameSlot.c2 :: encodeScriptNum sameSlot.c1 :: encodeScriptNum sameSlot.c0 :: frame10
  have hA : RunsTo 94
      { ops := v2FnOps_112, ip := 194, codeSep := cs, stack := sameStk,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 204, codeSep := cs,
        stack := encodeScriptNum tC.c2 :: encodeScriptNum tC.c1 :: encodeScriptNum tC.c0 :: sameStk,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + 46 + 0)))))))))) (by decide)
    apply rt_smallInt 8 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 34 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 35 (by decide)]; rfl) hf8 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 36 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 37 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, sameStk, by omega, by omega, by omega, by rw [hwx2], rfl⟩
    rw [show Int.ofNat a2 % P = ex2.c2 from congrArg EF3.c2 hex2Eq,
        show Int.ofNat a1 % P = ex2.c1 from congrArg EF3.c1 hex2Eq,
        show Int.ofNat a0 % P = ex2.c0 from congrArg EF3.c0 hex2Eq]
    apply rt_smallInt 9 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 38 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c4 39 (by decide)]; rfl) hf9 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 0 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 1 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, b0, b1, b2, _, by omega, by omega, by omega, by rw [hwy0], rfl⟩
    rw [show Int.ofNat b2 % P = ey0.c2 from congrArg EF3.c2 hey0Eq,
        show Int.ofNat b1 % P = ey0.c1 from congrArg EF3.c1 hey0Eq,
        show Int.ofNat b0 % P = ey0.c0 from congrArg EF3.c0 hey0Eq]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 3 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, ex2, ey0, sameStk, unpack17_canonical' _, unpack17_canonical' _, rfl, rfl⟩
    exact runsTo_refl _
  have hB : RunsTo 204
      { ops := v2FnOps_112, ip := 204, codeSep := cs,
        stack := encodeScriptNum tC.c2 :: encodeScriptNum tC.c1 :: encodeScriptNum tC.c0 :: sameStk,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 224, codeSep := cs,
        stack := encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + 16 + 0)))))))))))))))))))) (by decide)
    apply rt_smallInt 10 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 4 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 5 (by decide)]; rfl) hf10 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 6 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 7 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, c0, c1, c2, _, by omega, by omega, by omega, by rw [hwx3], rfl⟩
    rw [show Int.ofNat c2 % P = ex3.c2 from congrArg EF3.c2 hex3Eq,
        show Int.ofNat c1 % P = ex3.c1 from congrArg EF3.c1 hex3Eq,
        show Int.ofNat c0 % P = ex3.c0 from congrArg EF3.c0 hex3Eq]
    apply rt_smallInt 9 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 8 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 9 (by decide)]; rfl) hf9 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 10 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn4_UNPK_SK hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 11 (by decide)]; rfl) hlk4 decode_v2FnBody_4
      ⟨hcfg, rfl, rfl, rfl, d0, d1, d2, _, by omega, by omega, by omega, by rw [hwy3], rfl⟩
    rw [show Int.ofNat d2 % P = ey3.c2 from congrArg EF3.c2 hey3Eq,
        show Int.ofNat d1 % P = ey3.c1 from congrArg EF3.c1 hey3Eq,
        show Int.ofNat d0 % P = ey3.c0 from congrArg EF3.c0 hey3Eq]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 12 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 13 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, ex3, ey3, _, unpack17_canonical' _, unpack17_canonical' _, rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 14 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 15 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, tC, tD, sameStk, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 16 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 17 (by decide)]; rfl) hf15 rfl
    apply rt_smallInt 12 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 18 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn12_UNPF_FAST hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 19 (by decide)]; rfl) hlk12 decode_v2FnBody_12
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 cyc5, _, encodeEF3_24_size cyc5, rfl, rfl⟩
    rw [decodeEF3_24_encodeEF3_24 cyc5 hcycC]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 20 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 21 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add tC tD, cyc5, sameStk, EF3.add_canonical _ _, hcycC, rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 22 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 23 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, sameSlot, nextSlot, frame10, hsameC, EF3.mul_canonical _ _, rfl, rfl⟩
    exact runsTo_refl _
  have hC : RunsTo 11
      { ops := v2FnOps_112, ip := 224, codeSep := cs,
        stack := encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_112, ip := 235, codeSep := cs,
        stack := encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 24 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 25 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 26 (by decide)]; rfl)
    apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 27 (by decide)]; rfl)
    apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 28 (by decide)]; rfl)
    apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 29 (by decide)]; rfl)
    apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 30 (by decide)]; rfl)
    apply rt_2drop hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 31 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 32 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 33 (by decide)]; rfl)
    apply rt_fromAlt hact (by rw [v2FnOps_112_size]; omega) (by rw [ops112_c5 34 (by decide)]; rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hA hB) hC)

/-- **Certified `v2FnBody_112` (`EVAL_SHIFT_T`, 251 B, 235 ops):** evaluates the 128-row
    3+1-phase cyclic shift bijection `T(x, y) ∈ F_{p^3}` over 7-variable points `x, y` (`168 B` each),
    composing `EQ_FOLD_LOOP` (`53`), the 5-bit binary-increment automaton loop, and
    `EXPAND_EQ` (`51`) for both 2-bit phase selectors! -/
theorem cert_v2_fn112_EVAL_SHIFT_T :
    FnSpec v2FnOps_112 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 4814 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : ByteArray) (rest : List ByteArray),
        x.size = 168 ∧ y.size = 168 ∧
        (∀ i < 7, (decodeEF3_24 (x.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (y.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let t := WhirD13V2Spec.evalShiftTSpec x y
        sin = y :: x :: rest ∧
        sout = encodeScriptNum t.c2 :: encodeScriptNum t.c1 :: encodeScriptNum t.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x, y, rest, hxSz, hySz, hxC, hyC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let xLo := x.extract 0 120; let xHi := x.extract 120 168
  let yLo := y.extract 0 120; let yHi := y.extract 120 168
  let ps : List (ByteArray × ByteArray) :=
    [(x.extract 0 24, y.extract 0 24), (x.extract 24 48, y.extract 24 48),
     (x.extract 48 72, y.extract 48 72), (x.extract 72 96, y.extract 72 96),
     (x.extract 96 120, y.extract 96 120)]
  let eqLo := eqFoldSpec (EF3.eqFactor (decodeEF3_24 (x.extract 0 24)) (decodeEF3_24 (y.extract 0 24)))
    [(x.extract 24 48, y.extract 24 48), (x.extract 48 72, y.extract 48 72),
     (x.extract 72 96, y.extract 72 96), (x.extract 96 120, y.extract 96 120)]
  have hxLoSz : xLo.size = 120 := by rw [ba_size_extract x 0 120 (by decide), hxSz]; decide
  have hyLoSz : yLo.size = 120 := by rw [ba_size_extract y 0 120 (by decide), hySz]; decide
  have hxHiSz : xHi.size = 48 := by rw [ba_size_extract x 120 168 (by decide), hxSz]; decide
  have hyHiSz : yHi.size = 48 := by rw [ba_size_extract y 120 168 (by decide), hySz]; decide
  have hexX : ∀ i < 5, xLo.extract (24 * i) (24 * (i + 1)) = x.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract x 0 120 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 0 + 24 * i = 24 * i := by omega
    rw [ha1, ha2] at h; exact h
  have hexY : ∀ i < 5, yLo.extract (24 * i) (24 * (i + 1)) = y.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract y 0 120 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 0 + 24 * i = 24 * i := by omega
    rw [ha1, ha2] at h; exact h
  have hxLoEq : xLo = concatBytes (ps.map Prod.fst) := by
    have h := ba_extract_split5 xLo hxLoSz
    rw [hexX 0 (by decide), hexX 1 (by decide), hexX 2 (by decide), hexX 3 (by decide), hexX 4 (by decide)] at h
    exact h
  have hyLoEq : yLo = concatBytes (ps.map Prod.snd) := by
    have h := ba_extract_split5 yLo hyLoSz
    rw [hexY 0 (by decide), hexY 1 (by decide), hexY 2 (by decide), hexY 3 (by decide), hexY 4 (by decide)] at h
    exact h
  have hxHiC : ∀ i < 2, (decodeEF3_24 (xHi.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract x 120 168 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 120 + 24 * i = 24 * (5 + i) := by omega
    have ha3 : 24 * (5 + i) + 24 = 24 * (5 + i + 1) := by omega
    rw [ha1, ha2, ha3] at h; rw [h]; exact hxC (5 + i) (by omega)
  have hyHiC : ∀ i < 2, (decodeEF3_24 (yHi.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract y 120 168 (24 * i) 24 (by omega) (by omega)
    have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
    have ha2 : 120 + 24 * i = 24 * (5 + i) := by omega
    have ha3 : 24 * (5 + i) + 24 = 24 * (5 + i + 1) := by omega
    rw [ha1, ha2, ha3] at h; rw [h]; exact hyC (5 + i) (by omega)
  have hP1 := fn112_phase1 tx idx cfg hcfg fnOut htbl cs ctrl hact x y rest altOut hxSz hySz
    (fun i hi => hxC i (by omega)) (fun i hi => hyC i (by omega))
  have honeC : EF3.one.canonical := by unfold EF3.one EF3.canonical FpCanon P; decide
  have hzeroC : EF3.zero.canonical := by unfold EF3.zero EF3.canonical FpCanon P; decide
  have hP2 := fn112_loop tx idx cfg hcfg fnOut htbl cs ctrl hact ps EF3.one EF3.zero rest
    (encodeEF3_24 eqLo :: xHi :: yHi :: altOut) (by simp [ps]) (by simp [ps]) honeC hzeroC
    (fun p hp => by
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [ba_size_extract x 0 24 (by decide), hxSz]; decide, by rw [ba_size_extract y 0 24 (by decide), hySz]; decide, hxC 0 (by decide), hyC 0 (by decide)⟩
      · exact ⟨by rw [ba_size_extract x 24 48 (by decide), hxSz]; decide, by rw [ba_size_extract y 24 48 (by decide), hySz]; decide, hxC 1 (by decide), hyC 1 (by decide)⟩
      · exact ⟨by rw [ba_size_extract x 48 72 (by decide), hxSz]; decide, by rw [ba_size_extract y 48 72 (by decide), hySz]; decide, hxC 2 (by decide), hyC 2 (by decide)⟩
      · exact ⟨by rw [ba_size_extract x 72 96 (by decide), hxSz]; decide, by rw [ba_size_extract y 72 96 (by decide), hySz]; decide, hxC 3 (by decide), hyC 3 (by decide)⟩
      · exact ⟨by rw [ba_size_extract x 96 120 (by decide), hxSz]; decide, by rw [ba_size_extract y 96 120 (by decide), hySz]; decide, hxC 4 (by decide), hyC 4 (by decide)⟩)
  rw [← hxLoEq, ← hyLoEq] at hP2
  let ab := shiftIncLoop (ps.map (fun p => (decodeEF3_24 p.1, decodeEF3_24 p.2))) (EF3.one, EF3.zero)
  have habC : ab.1.canonical ∧ ab.2.canonical := by
    dsimp only [ab, ps, List.map, shiftIncLoop, shiftIncStep]
    exact ⟨EF3.mul_canonical _ _, EF3.add_canonical _ _⟩
  have hP3 := fn112_phase3 tx idx cfg hcfg fnOut htbl cs ctrl hact ab.1 ab.2 eqLo xHi yHi rest altOut
    habC.1 habC.2 hxHiSz hyHiSz hxHiC hyHiC
  have hdecX2 : decodeEF3List xHi 2 = [decodeEF3_24 (xHi.extract 0 24), decodeEF3_24 (xHi.extract 24 48)] := by
    simp [decodeEF3List]
  have hdecY2 : decodeEF3List yHi 2 = [decodeEF3_24 (yHi.extract 0 24), decodeEF3_24 (yHi.extract 24 48)] := by
    simp [decodeEF3List]
  obtain ⟨wx3, wx2, wx1, wx0, hwxEq, hbx3, hbx2, hbx1, hbx0⟩ :=
    expandEqSpec_2_bounds _ _ (hxHiC 0 (by decide)) (hxHiC 1 (by decide))
  obtain ⟨wy3, wy2, wy1, wy0, hwyEq, hby3, hby2, hby1, hby0⟩ :=
    expandEqSpec_2_bounds _ _ (hyHiC 0 (by decide)) (hyHiC 1 (by decide))
  rw [← hdecX2] at hwxEq; rw [← hdecY2] at hwyEq
  dsimp only at hP3
  rw [hwxEq, hwyEq] at hP3
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hP3
  have heqLoC : eqLo.canonical := by dsimp only [eqLo, eqFoldSpec]; exact EF3.mul_canonical _ _
  have hcycC : (EF3.add ab.1 ab.2).canonical := EF3.add_canonical _ _
  have hP4 := fn112_phase4 tx idx cfg hcfg fnOut htbl cs ctrl hact
    wx3 wx2 wx1 wx0 wy3 wy2 wy1 wy0 eqLo (EF3.add ab.1 ab.2) rest altOut
    hbx1 hbx0 hby2 hby1 heqLoC
  let sameSlot := EF3.mul (EF3.add (EF3.mul (unpack17 wx0) (unpack17 wy1)) (EF3.mul (unpack17 wx1) (unpack17 wy2))) eqLo
  have hP5 := fn112_phase5 tx idx cfg hcfg fnOut htbl cs ctrl hact
    wx3 wx2 wx1 wx0 wy3 wy2 wy1 wy0 eqLo (EF3.add ab.1 ab.2) sameSlot rest altOut
    hbx3 hbx2 hby3 hby0 hcycC (EF3.mul_canonical _ _)
  have hSpecEq : WhirD13V2Spec.evalShiftTSpec x y =
      EF3.add sameSlot (EF3.mul (EF3.add (EF3.mul (unpack17 wx2) (unpack17 wy0)) (EF3.mul (unpack17 wx3) (unpack17 wy3))) (EF3.add ab.1 ab.2)) := by
    unfold WhirD13V2Spec.evalShiftTSpec
    dsimp only [sameSlot, eqLo, ab, ps, List.map]
    change EF3.add _ _ = EF3.add _ _
    rw [show expandEqSpec (decodeEF3List (x.extract 120 168) 2) = [wx3, wx2, wx1, wx0] from hwxEq,
        show expandEqSpec (decodeEF3List (y.extract 120 168) 2) = [wy3, wy2, wy1, wy0] from hwyEq]
    rfl
  rw [hSpecEq, v2FnOps_112_size]
  have hCost : 1056 + 485 * ps.length + 744 + 280 + 309 = 4814 := by simp only [ps, List.length_cons, List.length_nil]
  exact rt_cast_cost hCost (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hP2) hP3) hP4) hP5)

/-! ## Section 3: `v2FnBody_99` (`MERKLE_PRUNED`, 311 B, 304 ops) -/

private theorem v2FnOps_99_c0_size : v2FnOps_99_c0.size = 40 := rfl
private theorem v2FnOps_99_c1_size : v2FnOps_99_c1.size = 40 := rfl
private theorem v2FnOps_99_c2_size : v2FnOps_99_c2.size = 40 := rfl
private theorem v2FnOps_99_c3_size : v2FnOps_99_c3.size = 40 := rfl
private theorem v2FnOps_99_c4_size : v2FnOps_99_c4.size = 40 := rfl
private theorem v2FnOps_99_c5_size : v2FnOps_99_c5.size = 40 := rfl
private theorem v2FnOps_99_c6_size : v2FnOps_99_c6.size = 40 := rfl
private theorem v2FnOps_99_c7_size : v2FnOps_99_c7.size = 24 := rfl

private theorem v2FnOps_99_size : v2FnOps_99.size = 304 := by
  simp only [v2FnOps_99, Array.size_append,
    v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size,
    v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size, v2FnOps_99_c7_size]

private theorem ops99_c0 (i : Nat) (hi : i < 40) :
    v2FnOps_99[i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c0[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size]; omega)]
  rw [Array.getElem_append_left (by rw [v2FnOps_99_c0_size]; omega)]; rfl

private theorem ops99_c1 (i : Nat) (hi : i < 40) :
    v2FnOps_99[40 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c1[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size]; omega)]
  rw [Array.getElem_append_right (by rw [v2FnOps_99_c0_size]; omega)]
  simp only [v2FnOps_99_c0_size, Nat.add_sub_cancel_left]; rfl

private theorem ops99_c2 (i : Nat) (hi : i < 40) :
    v2FnOps_99[80 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c2[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1).size = 80 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size], Nat.add_sub_cancel_left]; rfl

private theorem ops99_c3 (i : Nat) (hi : i < 40) :
    v2FnOps_99[120 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c3[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2).size = 120 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size], Nat.add_sub_cancel_left]; rfl

private theorem ops99_c4 (i : Nat) (hi : i < 40) :
    v2FnOps_99[160 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c4[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2 ++ v2FnOps_99_c3).size = 160 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size], Nat.add_sub_cancel_left]; rfl

private theorem ops99_c5 (i : Nat) (hi : i < 40) :
    v2FnOps_99[200 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c5[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2 ++ v2FnOps_99_c3 ++ v2FnOps_99_c4).size = 200 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size], Nat.add_sub_cancel_left]; rfl

private theorem ops99_c6 (i : Nat) (hi : i < 40) :
    v2FnOps_99[240 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c6[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_left (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2 ++ v2FnOps_99_c3 ++ v2FnOps_99_c4 ++ v2FnOps_99_c5).size = 240 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size], Nat.add_sub_cancel_left]; rfl

private theorem ops99_c7 (i : Nat) (hi : i < 24) :
    v2FnOps_99[280 + i]'(by rw [v2FnOps_99_size]; omega) = v2FnOps_99_c7[i]'hi := by
  unfold v2FnOps_99
  rw [Array.getElem_append_right (by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size]; omega)]
  simp only [show (v2FnOps_99_c0 ++ v2FnOps_99_c1 ++ v2FnOps_99_c2 ++ v2FnOps_99_c3 ++ v2FnOps_99_c4 ++ v2FnOps_99_c5 ++ v2FnOps_99_c6).size = 280 from by simp only [Array.size_append, v2FnOps_99_c0_size, v2FnOps_99_c1_size, v2FnOps_99_c2_size, v2FnOps_99_c3_size, v2FnOps_99_c4_size, v2FnOps_99_c5_size, v2FnOps_99_c6_size], Nat.add_sub_cancel_left]; rfl

/-! ### Pure Helpers for `MERKLE_PRUNED` (`fn 99`) -/

private theorem toBool_encodeScriptNum_nat (n : Nat) :
    toBool (encodeScriptNum (Int.ofNat n)) = decide (n ≠ 0) := by
  cases h : toBool (encodeScriptNum (Int.ofNat n))
  · have h0 : Int.ofNat n = 0 := by
      by_cases hne : Int.ofNat n = 0
      · exact hne
      · exact absurd ((toBool_encode_iff (Int.ofNat n)).mpr hne) (by rw [h]; decide)
    have hn0 : n = 0 := by simp only [Int.ofNat_eq_natCast] at h0; omega
    subst hn0; rfl
  · have hne : Int.ofNat n ≠ 0 := (toBool_encode_iff (Int.ofNat n)).mp h
    have hn : n ≠ 0 := by intro h0; subst h0; exact hne rfl
    simp [hn]

private theorem concatBytes_append' (xs ys : List ByteArray) :
    concatBytes (xs ++ ys) = concatBytes xs ++ concatBytes ys := by
  induction xs with
  | nil =>
    apply ba_ext; simp [concatBytes, ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  | cons a r ih =>
    apply ba_ext; simp [concatBytes, ih, ba_data_append, Array.append_assoc]

private theorem ba_append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl

private theorem ba_append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ba_ext; simp [ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl

private theorem ba_append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp [ba_data_append, Array.append_assoc]

private theorem ba_split_rejoin (a : ByteArray) (k : Nat) (hk : k ≤ a.size) :
    a.extract 0 k ++ a.extract k a.size = a := by
  have hk' : k ≤ a.data.size := hk
  apply ba_ext
  have h1 := ba_data_extract a 0 k (Nat.zero_le k)
  have h2 := ba_data_extract a k a.size hk
  rw [ba_data_append, h1, h2]
  apply Array.ext
  · simp only [Array.size_append, Array.size_extract]; change min k a.data.size - 0 + (min a.data.size a.data.size - k) = a.data.size; omega
  · intro i hi1 hi2
    rw [Array.getElem_append]
    split
    · next hlt =>
      rw [Array.getElem_extract]; simp
    · next hge =>
      rw [Array.getElem_extract]
      have hsz1 : (a.data.extract 0 k).size = k := by simp only [Array.size_extract]; omega
      simp only [hsz1, Nat.add_sub_cancel' (by omega : k ≤ i)]

private theorem fdiv_nat_eq (a d : Nat) : Int.fdiv (Int.ofNat a) (Int.ofNat d) = Int.ofNat (a / d) := by
  cases a with | zero => simp [Int.fdiv] | succ m => cases d with | zero => rfl | succ k => rfl

private theorem tmod_nat_eq (a d : Nat) : Int.tmod (Int.ofNat a) (Int.ofNat d) = Int.ofNat (a % d) := rfl

private theorem encodeU32_size (n : Nat) : (ByteArray.mk (encodeNatFixed 4 n).toArray).size = 4 := by
  change (encodeNatFixed 4 n).toArray.size = 4; simp [encodeNatFixed]

private theorem ofNat_add_eq (a b : Nat) : Int.ofNat a + Int.ofNat b = Int.ofNat (a + b) := rfl
private theorem ofNat_add1_eq (a : Nat) : Int.ofNat a + 1 = Int.ofNat (a + 1) := rfl

private theorem decodeScriptNum_u32_zero (n : Nat) (hn : n < 2 ^ 32) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 4 n).toArray ++ ByteArray.mk #[0x00]) = Int.ofNat n := by
  change decodeScriptNum (ByteArray.mk (encodeNatFixed 4 n).toArray ++ zeroByte) = Int.ofNat n
  rw [decodeScriptNum_append_zero]
  congr 1
  simp only [encodeNatFixed, decodeNatLE, List.toList_toArray, uint8_ofNat_toNat_mod]
  omega

private theorem uint8_xor_ofNat_div (a b k : Nat) :
    UInt8.ofNat ((a / 2 ^ k) % 256) ^^^ UInt8.ofNat ((b / 2 ^ k) % 256) =
    UInt8.ofNat (((a ^^^ b) / 2 ^ k) % 256) := by
  apply UInt8.toNat_inj.mp
  change ((a / 2 ^ k) % 256 % 256) ^^^ ((b / 2 ^ k) % 256 % 256) = ((a ^^^ b) / 2 ^ k) % 256 % 256
  simp only [Nat.mod_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have h256 : 256 = 2 ^ 8 := rfl
  rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi, Nat.testBit_div_two_pow, Nat.testBit_xor]
  · simp [hi]

private theorem zipBytes_4' (f : UInt8 → UInt8 → UInt8) (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    zipBytes f (ByteArray.mk #[a0, a1, a2, a3]) (ByteArray.mk #[b0, b1, b2, b3]) =
      some (ByteArray.mk #[f a0 b0, f a1 b1, f a2 b2, f a3 b3]) := by
  unfold zipBytes
  simp only [ByteArray.size, Array.size, List.length_cons, List.length_nil, bne_self_eq_false,
             Bool.false_eq_true, ↓reduceIte, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
             Nat.add_zero, Nat.sub_zero, Nat.div_one, List.range', List.forIn_cons, List.forIn_nil,
             ByteArray.emptyWithCapacity, ByteArray.push, ByteArray.get!, Array.getD, Array.push,
             bind, pure]
  rfl

private theorem zipBytes_xor_u32 (a b : Nat) :
    zipBytes (· ^^^ ·)
      (ByteArray.mk (encodeNatFixed 4 a).toArray)
      (ByteArray.mk (encodeNatFixed 4 b).toArray) =
    some (ByteArray.mk (encodeNatFixed 4 (a ^^^ b)).toArray) := by
  have h0 : UInt8.ofNat (a % 256) ^^^ UInt8.ofNat (b % 256) = UInt8.ofNat ((a ^^^ b) % 256) := by
    simpa using uint8_xor_ofNat_div a b 0
  have h1 : UInt8.ofNat ((a / 256) % 256) ^^^ UInt8.ofNat ((b / 256) % 256) =
      UInt8.ofNat (((a ^^^ b) / 256) % 256) := by
    simpa using uint8_xor_ofNat_div a b 8
  have h2 : UInt8.ofNat ((a / 256 / 256) % 256) ^^^ UInt8.ofNat ((b / 256 / 256) % 256) =
      UInt8.ofNat (((a ^^^ b) / 256 / 256) % 256) := by
    have := uint8_xor_ofNat_div a b 16
    simpa [Nat.div_div_eq_div_mul] using this
  have h3 : UInt8.ofNat ((a / 256 / 256 / 256) % 256) ^^^ UInt8.ofNat ((b / 256 / 256 / 256) % 256) =
      UInt8.ofNat (((a ^^^ b) / 256 / 256 / 256) % 256) := by
    have := uint8_xor_ofNat_div a b 24
    simpa [Nat.div_div_eq_div_mul] using this
  unfold encodeNatFixed
  change zipBytes (· ^^^ ·)
    (ByteArray.mk #[UInt8.ofNat (a % 256), UInt8.ofNat (a / 256 % 256), UInt8.ofNat (a / 256 / 256 % 256), UInt8.ofNat (a / 256 / 256 / 256 % 256)])
    (ByteArray.mk #[UInt8.ofNat (b % 256), UInt8.ofNat (b / 256 % 256), UInt8.ofNat (b / 256 / 256 % 256), UInt8.ofNat (b / 256 / 256 / 256 % 256)]) =
    some (ByteArray.mk #[UInt8.ofNat ((a ^^^ b) % 256), UInt8.ofNat ((a ^^^ b) / 256 % 256), UInt8.ofNat ((a ^^^ b) / 256 / 256 % 256), UInt8.ofNat ((a ^^^ b) / 256 / 256 / 256 % 256)])
  rw [zipBytes_4', h0, h1, h2, h3]

private theorem encodeScriptNum_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h0 : encodeNatLE 0 = [] := by unfold encodeNatLE; simp
  have h1 : encodeNatLE 1 = [0x01] := by unfold encodeNatLE; simp [h0]
  apply ba_ext
  change (encodeScriptNumBytes (-1)).toArray = #[0x81]
  have hb : encodeScriptNumBytes (-1) = [0x81] := by
    change attachSign true (encodeNatLE 1) = [0x81]
    rw [h1]; decide
  rw [hb]

private theorem merklePrechunkAux_props (fuel : Nat) (stk alt : List ByteArray)
    (hfuel : prechunkMeasure stk ≤ fuel)
    (hstkMod : ∀ c ∈ stk, c.size % 32 = 0 ∧ c.size ≤ 10000)
    (haltSz : ∀ c ∈ alt, 32 ≤ c.size ∧ c.size ≤ 384) :
    let (chunks, _) := merklePrechunkAux fuel stk alt
    concatBytes chunks = concatBytes stk.reverse ++ concatBytes alt ∧
    (∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) := by
  induction fuel generalizing stk alt with
  | zero =>
    cases stk with
    | nil => simp [merklePrechunkAux, concatBytes, ba_append_empty_left]; exact haltSz
    | cons c r => simp [prechunkMeasure] at hfuel
  | succ f ih =>
    cases stk with
    | nil => simp [merklePrechunkAux, concatBytes, ba_append_empty_left]; exact haltSz
    | cons c r =>
      have hcMod := (hstkMod c (List.Mem.head _)).1
      have hcMax := (hstkMod c (List.Mem.head _)).2
      have hrMod : ∀ x ∈ r, x.size % 32 = 0 ∧ x.size ≤ 10000 := fun x hx => hstkMod x (List.Mem.tail _ hx)
      simp only [merklePrechunkAux]
      by_cases hgt : 384 < c.size
      · simp only [hgt, ↓reduceIte]
        let mid := (c.size / 64) * 32
        let left := c.extract 0 mid
        let right := c.extract mid c.size
        have hmidLe : mid ≤ c.size := by dsimp [mid]; omega
        have hlSz : left.size = mid := by dsimp [left]; rw [ba_size_extract c 0 mid (by omega)]; omega
        have hrSz : right.size = c.size - mid := by dsimp [right]; rw [ba_size_extract c mid c.size hmidLe]; omega
        have hlGe : 192 ≤ left.size := by dsimp [mid] at hlSz; omega
        have hrGe : 192 ≤ right.size := by dsimp [mid] at hrSz; omega
        have hmeas : prechunkMeasure (right :: left :: r) ≤ f := by
          simp only [prechunkMeasure] at hfuel ⊢
          have hsum : left.size + right.size = c.size := by omega
          have hsq : c.size * c.size = left.size * left.size + 2 * (left.size * right.size) + right.size * right.size := by
            rw [← hsum]
            have e1 : (left.size + right.size) * (left.size + right.size) =
                left.size * left.size + left.size * right.size + right.size * left.size + right.size * right.size := by
              simp only [Nat.add_mul, Nat.mul_add]; omega
            have e2 : right.size * left.size = left.size * right.size := Nat.mul_comm _ _
            omega
          have hprod : 2 ≤ 2 * (left.size * right.size) := by
            have : 192 * 192 ≤ left.size * right.size := Nat.mul_le_mul hlGe hrGe
            omega
          omega
        have hrlMod : ∀ x ∈ right :: left :: r, x.size % 32 = 0 ∧ x.size ≤ 10000 := by
          intro x hx; simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨by rw [hrSz]; dsimp [mid]; omega, by omega⟩
          · exact ⟨by rw [hlSz]; dsimp [mid]; omega, by omega⟩
          · exact hrMod x hx
        have hih := ih (right :: left :: r) alt hmeas hrlMod haltSz
        rcases hih with ⟨hcat, hsz⟩
        refine ⟨?_, hsz⟩
        rw [hcat]
        have hrev : (right :: left :: r).reverse = r.reverse ++ [left, right] := by simp
        have hrevC : (c :: r).reverse = r.reverse ++ [c] := by simp
        rw [hrev, hrevC, concatBytes_append', concatBytes_append']
        have hjoin : concatBytes [left, right] = concatBytes [c] := by
          simp only [concatBytes, ba_append_empty_right]
          exact ba_split_rejoin c mid hmidLe
        rw [hjoin]
      · simp only [hgt, ↓reduceIte]
        by_cases hpos : 0 < c.size
        · simp only [hpos, ↓reduceIte]
          have hcGe32 : 32 ≤ c.size := by omega
          have hmeas : prechunkMeasure r ≤ f := by simp only [prechunkMeasure] at hfuel; omega
          have halt' : ∀ x ∈ c :: alt, 32 ≤ x.size ∧ x.size ≤ 384 := by
            intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨hcGe32, by omega⟩
            · exact haltSz x hx
          have hih := ih r (c :: alt) hmeas hrMod halt'
          rcases hih with ⟨hcat, hsz⟩
          refine ⟨?_, hsz⟩
          rw [hcat]
          have hrevC : (c :: r).reverse = r.reverse ++ [c] := by simp
          rw [hrevC, concatBytes_append']
          simp only [concatBytes, ba_append_empty_right, ba_append_assoc']
        · simp only [hpos, ↓reduceIte]
          have hc0 : c = ByteArray.empty := by
            apply ba_ext; have : c.data.size = 0 := by change c.size = 0; omega
            simp [ByteArray.empty, ByteArray.emptyWithCapacity, Array.eq_empty_of_size_eq_zero this]; rfl
          have hmeas : prechunkMeasure r ≤ f := by simp only [prechunkMeasure] at hfuel; omega
          have hih := ih r alt hmeas hrMod haltSz
          rcases hih with ⟨hcat, hsz⟩
          refine ⟨?_, hsz⟩
          rw [hcat]
          have hrevC : (c :: r).reverse = r.reverse ++ [c] := by simp
          rw [hrevC, concatBytes_append', hc0]
          simp only [concatBytes, ba_append_empty_right]

private theorem merkleRefillAux_props (target : Nat) (buf : ByteArray) (chunks : List ByteArray)
    (ht : target ≤ 28) (hbuf : buf.size ≤ 10000)
    (hch : ∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) :
    let (buf', chunks', _) := merkleRefillAux target buf chunks
    buf' ++ concatBytes chunks' = buf ++ concatBytes chunks ∧
    (32 * target ≤ buf'.size ∨ chunks' = []) ∧
    buf'.size ≤ 10000 ∧
    (∀ c ∈ chunks', 32 ≤ c.size ∧ c.size ≤ 384) := by
  induction chunks generalizing buf with
  | nil =>
    simp [merkleRefillAux]; exact hbuf
  | cons c cs ih =>
    have hc := hch c (List.Mem.head _)
    have hcs : ∀ x ∈ cs, 32 ≤ x.size ∧ x.size ≤ 384 := fun x hx => hch x (List.Mem.tail _ hx)
    simp only [merkleRefillAux]
    by_cases hlt : buf.size < 32 * target
    · simp only [hlt, ↓reduceIte]
      have hcatSz : (buf ++ c).size ≤ 10000 := by rw [ba_size_append'']; omega
      have hih := ih (buf ++ c) hcatSz hcs
      rcases hih with ⟨hcat, hdone, hsz, hch'⟩
      refine ⟨?_, hdone, hsz, hch'⟩
      rw [hcat]; simp only [concatBytes, ba_append_assoc']
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, Or.inl (by omega), hbuf, hch⟩

private theorem merkleHeapClimb_props (d : Nat) (a b : ByteArray) (nodeIdx : Nat) (cur : ByteArray)
    (ha : 32 * d ≤ a.size) (hcur : cur.size = 32) :
    merkleHeapClimb d (a ++ b) nodeIdx cur =
      ((merkleHeapClimb d a nodeIdx cur).1 ++ b, (merkleHeapClimb d a nodeIdx cur).2) ∧
    (merkleHeapClimb d a nodeIdx cur).1.size = a.size - 32 * d ∧
    (merkleHeapClimb d a nodeIdx cur).2.size = 32 := by
  induction d generalizing a nodeIdx cur with
  | zero =>
    simp [merkleHeapClimb, hcur]
  | succ k ih =>
    have ha32 : 32 ≤ a.size := by omega
    have hs := ba_split_rejoin a 32 ha32
    have h1 : a ++ b = a.extract 0 32 ++ (a.extract 32 a.size ++ b) := by
      rw [← ba_append_assoc', hs]
    have hsz0 : (a.extract 0 32).size = 32 := by rw [ba_size_extract a 0 32 (by decide)]; omega
    have hex0 : (a ++ b).extract 0 32 = a.extract 0 32 := by
      have htmp := ba_extract_append_left'' (a.extract 0 32) (a.extract 32 a.size ++ b)
      rw [hsz0, ← h1] at htmp; exact htmp
    have hexR : (a ++ b).extract 32 (a ++ b).size = a.extract 32 a.size ++ b := by
      have htmp := ba_extract_append_right'' (a.extract 0 32) (a.extract 32 a.size ++ b)
      rw [hsz0, ← h1] at htmp; exact htmp
    have hremSz : (a.extract 32 a.size).size = a.size - 32 := by
      rw [ba_size_extract a 32 a.size ha32]; omega
    have hcur'Sz : (WhirD13Spec.merkleParent nodeIdx cur (a.extract 0 32)).size = 32 := by
      unfold WhirD13Spec.merkleParent
      split <;> exact sha256_size _
    simp only [merkleHeapClimb]
    rw [hex0, hexR]
    have hih := ih (a.extract 32 a.size) (nodeIdx / 2) (WhirD13Spec.merkleParent nodeIdx cur (a.extract 0 32))
      (by omega) hcur'Sz
    rcases hih with ⟨heq, hsz1, hsz2⟩
    refine ⟨heq, ?_, hsz2⟩
    omega

private theorem merkleClimbTo_invariants (target height fuel : Nat)
    (cur0 s0 : ByteArray) (idx0 lvl0 : Nat) (pend0 : List (Nat × ByteArray))
    (curR sR : ByteArray) (pendR : List (Nat × ByteArray)) (cR : Nat)
    (hc0 : cur0.size = 32)
    (hp0 : ∀ p ∈ pend0, p.1 ≤ 28 ∧ p.2.size = 32)
    (hr : merkleClimbTo target height fuel cur0 s0 idx0 lvl0 pend0 = some (curR, sR, pendR, cR)) :
    curR.size = 32 ∧ sR.size ≤ s0.size ∧ (∀ p ∈ pendR, p.1 ≤ 28 ∧ p.2.size = 32) := by
  induction fuel generalizing cur0 s0 idx0 lvl0 pend0 curR sR pendR cR with
  | zero =>
    simp only [merkleClimbTo] at hr
    by_cases heq : lvl0 = target
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hc0, Nat.le_refl _, hp0⟩
    · simp only [heq, ↓reduceIte] at hr; cases hr
  | succ f ihf =>
    simp only [merkleClimbTo] at hr
    by_cases heq : lvl0 = target
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hc0, Nat.le_refl _, hp0⟩
    · simp only [heq, ↓reduceIte] at hr
      by_cases hlt : target < lvl0
      · simp only [hlt, ↓reduceIte] at hr; cases hr
      · simp only [hlt, ↓reduceIte] at hr
        let topPendLvl := match pend0 with | [] => height + 1 | (l, _) :: _ => l
        let stop := min target topPendLvl
        change (if stop < lvl0 then none else _) = some _ at hr
        by_cases hst : stop < lvl0
        · simp only [hst, ↓reduceIte] at hr; cases hr
        · simp only [hst, ↓reduceIte] at hr
          let d := stop - lvl0
          change (if s0.size < 32 * d then none else _) = some _ at hr
          by_cases hsibLt : s0.size < 32 * d
          · simp only [hsibLt, ↓reduceIte] at hr; cases hr
          · simp only [hsibLt, ↓reduceIte] at hr
            let pair1 := if d = 0 then (s0, cur0) else merkleHeapClimb d s0 (2 ^ d + idx0 % 2 ^ d) cur0
            let s1 := pair1.1; let cur1 := pair1.2
            have hs1Le : s1.size ≤ s0.size := by
              dsimp only [s1, pair1]
              by_cases hd0 : d = 0
              · simp [hd0]
              · simp only [hd0, ↓reduceIte]
                have := (merkleHeapClimb_props d s0 ByteArray.empty (2 ^ d + idx0 % 2 ^ d) cur0 (by omega) hc0).2.1
                omega
            have hcur1Sz : cur1.size = 32 := by
              dsimp only [cur1, pair1]
              by_cases hd0 : d = 0
              · simp [hd0, hc0]
              · simp only [hd0, ↓reduceIte]
                exact (merkleHeapClimb_props d s0 ByteArray.empty (2 ^ d + idx0 % 2 ^ d) cur0 (by omega) hc0).2.2
            change (if stop = topPendLvl then _ else _) = some _ at hr
            by_cases hm : stop = topPendLvl
            · simp only [hm, ↓reduceIte] at hr
              cases pend0 with
              | nil => cases hr
              | cons pe pend' =>
                rcases pe with ⟨pLvl, pHash⟩
                dsimp only at hr
                cases hsub : merkleClimbTo target height f (Sha256.sha256 (pHash ++ cur1)) s1 (idx0 / 2 ^ d / 2) (stop + 1) pend' with
                | none => rw [hsub] at hr; cases hr
                | some res =>
                  rw [hsub] at hr; rcases res with ⟨c1, s1', p1, k1⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hr
                  rcases hr with ⟨rfl, rfl, rfl, rfl⟩
                  have ⟨hcR, hsR, hpR⟩ := ihf (Sha256.sha256 (pHash ++ cur1)) s1 (idx0 / 2 ^ d / 2) (stop + 1) pend'
                    c1 s1' p1 k1 (sha256_size _) (fun q hq => hp0 q (List.Mem.tail _ hq)) hsub
                  exact ⟨hcR, by omega, hpR⟩
            · simp only [hm, ↓reduceIte] at hr
              cases hsub : merkleClimbTo target height f cur1 s1 (idx0 / 2 ^ d) stop pend0 with
              | none => rw [hsub] at hr; cases hr
              | some res =>
                rw [hsub] at hr; rcases res with ⟨c1, s1', p1, k1⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hr
                rcases hr with ⟨rfl, rfl, rfl, rfl⟩
                have ⟨hcR, hsR, hpR⟩ := ihf cur1 s1 (idx0 / 2 ^ d) stop pend0 c1 s1' p1 k1 hcur1Sz hp0 hsub
                exact ⟨hcR, by omega, hpR⟩

private theorem merkleClimbTo_append (target height fuel : Nat) (cur a b : ByteArray)
    (idx lvl : Nat) (pend : List (Nat × ByteArray))
    (curF sibsF : ByteArray) (pendF : List (Nat × ByteArray)) (c : Nat)
    (hcur : cur.size = 32)
    (hpend : ∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32)
    (hbuf : 32 * (target - lvl) ≤ a.size ∨ b = ByteArray.empty)
    (hres : merkleClimbTo target height fuel cur (a ++ b) idx lvl pend = some (curF, sibsF, pendF, c)) :
    ∃ aF, merkleClimbTo target height fuel cur a idx lvl pend = some (curF, aF, pendF, c) ∧
          aF ++ b = sibsF ∧ curF.size = 32 ∧ aF.size ≤ a.size ∧ (∀ p ∈ pendF, p.1 ≤ 28 ∧ p.2.size = 32) := by
  rcases hbuf with hge | rfl
  · induction fuel generalizing cur a idx lvl pend curF sibsF pendF c with
    | zero =>
      simp only [merkleClimbTo] at hres ⊢
      by_cases heq : lvl = target
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        simp only [heq, ↓reduceIte]
        rcases hres with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨a, rfl, rfl, hcur, Nat.le_refl _, hpend⟩
      · simp only [heq, ↓reduceIte] at hres; cases hres
    | succ f ih =>
      simp only [merkleClimbTo] at hres ⊢
      by_cases heq : lvl = target
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        simp only [heq, ↓reduceIte]
        rcases hres with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨a, rfl, rfl, hcur, Nat.le_refl _, hpend⟩
      · simp only [heq, ↓reduceIte] at hres ⊢
        by_cases hlt : target < lvl
        · simp only [hlt, ↓reduceIte] at hres; cases hres
        · simp only [hlt, ↓reduceIte] at hres ⊢
          let topPendLvl := match pend with | [] => height + 1 | (l, _) :: _ => l
          let stop := min target topPendLvl
          change (if stop < lvl then none else _) = some _ at hres
          change ∃ aF, (if stop < lvl then none else _) = some _ ∧ _
          by_cases hst : stop < lvl
          · simp only [hst, ↓reduceIte] at hres; cases hres
          · simp only [hst, ↓reduceIte] at hres ⊢
            let d := stop - lvl
            have hdLe : d ≤ target - lvl := by dsimp [d, stop]; omega
            have haGe : 32 * d ≤ a.size := by omega
            have habGe : ¬ (a ++ b).size < 32 * d := by rw [ba_size_append'']; omega
            have haNotLt : ¬ a.size < 32 * d := by omega
            change (if (a ++ b).size < 32 * d then none else _) = some _ at hres
            change ∃ aF, (if a.size < 32 * d then none else _) = some _ ∧ _
            simp only [habGe, ↓reduceIte] at hres
            simp only [haNotLt, ↓reduceIte]
            have hstep : (if d = 0 then (a ++ b, cur) else merkleHeapClimb d (a ++ b) (2 ^ d + idx % 2 ^ d) cur) =
                ((if d = 0 then (a, cur) else merkleHeapClimb d a (2 ^ d + idx % 2 ^ d) cur).1 ++ b,
                 (if d = 0 then (a, cur) else merkleHeapClimb d a (2 ^ d + idx % 2 ^ d) cur).2) := by
              by_cases hd0 : d = 0
              · simp [hd0]
              · simp only [hd0, ↓reduceIte]
                exact (merkleHeapClimb_props d a b (2 ^ d + idx % 2 ^ d) cur haGe hcur).1
            have ha1Sz : (if d = 0 then (a, cur) else merkleHeapClimb d a (2 ^ d + idx % 2 ^ d) cur).1.size = a.size - 32 * d := by
              by_cases hd0 : d = 0
              · simp [hd0]
              · simp only [hd0, ↓reduceIte]
                exact (merkleHeapClimb_props d a b (2 ^ d + idx % 2 ^ d) cur haGe hcur).2.1
            have hcur1Sz : (if d = 0 then (a, cur) else merkleHeapClimb d a (2 ^ d + idx % 2 ^ d) cur).2.size = 32 := by
              by_cases hd0 : d = 0
              · simp [hd0, hcur]
              · simp only [hd0, ↓reduceIte]
                exact (merkleHeapClimb_props d a b (2 ^ d + idx % 2 ^ d) cur haGe hcur).2.2
            let pair1 := if d = 0 then (a, cur) else merkleHeapClimb d a (2 ^ d + idx % 2 ^ d) cur
            let a1 := pair1.1; let cur1 := pair1.2
            rw [hstep] at hres
            change (if stop = topPendLvl then _ else _) = some _ at hres
            change ∃ aF, (if stop = topPendLvl then _ else _) = some _ ∧ _
            by_cases hm : stop = topPendLvl
            · simp only [hm, ↓reduceIte] at hres ⊢
              cases pend with
              | nil => cases hres
              | cons pe pend' =>
                rcases pe with ⟨pLvl, pHash⟩
                dsimp only at hres ⊢
                cases hrec : merkleClimbTo target height f (Sha256.sha256 (pHash ++ cur1)) (a1 ++ b) (idx / 2 ^ d / 2) (stop + 1) pend' with
                | none => rw [hrec] at hres; cases hres
                | some res =>
                  rw [hrec] at hres
                  rcases res with ⟨curR, sibsR, pendR, cR⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hres
                  rcases hres with ⟨rfl, rfl, rfl, rfl⟩
                  have hih := ih (Sha256.sha256 (pHash ++ cur1)) a1 (idx / 2 ^ d / 2) (stop + 1) pend'
                    curR sibsR pendR cR (sha256_size _) (fun q hq => hpend q (List.Mem.tail _ hq))
                    hrec (by change a1.size ≥ _; rw [show a1.size = a.size - 32 * d from ha1Sz]; dsimp [d, stop] at haGe ⊢; omega)
                  rcases hih with ⟨aF, haF, hcatF, hcSzF, haFLe, hpF⟩
                  exact ⟨aF, by rw [haF], hcatF, hcSzF, by rw [show a1.size = a.size - 32 * d from ha1Sz] at haFLe; omega, hpF⟩
            · simp only [hm, ↓reduceIte] at hres ⊢
              cases hrec : merkleClimbTo target height f cur1 (a1 ++ b) (idx / 2 ^ d) stop pend with
              | none => rw [hrec] at hres; cases hres
              | some res =>
                rw [hrec] at hres
                rcases res with ⟨curR, sibsR, pendR, cR⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hres
                rcases hres with ⟨rfl, rfl, rfl, rfl⟩
                have hih := ih cur1 a1 (idx / 2 ^ d) stop pend curR sibsR pendR cR hcur1Sz hpend
                  hrec (by change a1.size ≥ _; rw [show a1.size = a.size - 32 * d from ha1Sz]; dsimp [d, stop] at haGe ⊢; omega)
                rcases hih with ⟨aF, haF, hcatF, hcSzF, haFLe, hpF⟩
                exact ⟨aF, by rw [haF], hcatF, hcSzF, by rw [show a1.size = a.size - 32 * d from ha1Sz] at haFLe; omega, hpF⟩
  · rw [ba_append_empty_right] at hres
    have ⟨hcF, hsF, hpF⟩ := merkleClimbTo_invariants target height fuel cur a idx lvl pend curF sibsF pendF c hcur hpend hres
    exact ⟨sibsF, hres, ba_append_empty_right sibsF, hcF, hsF, hpF⟩

/-! ### `skipCtrlRun` Inactive-Block Skip Lemmas for `fn 99` -/

private theorem skipCtrlRun_add (ops : Array Opcode) (ip k1 k2 : Nat) (s0 s1 s2 : List ControlEntry)
    (h1 : skipCtrlRun ops ip k1 s0 = some s1)
    (h2 : skipCtrlRun ops (ip + k1) k2 s1 = some s2) :
    skipCtrlRun ops ip (k1 + k2) s0 = some s2 := by
  induction k1 generalizing ip s0 with
  | zero =>
    simp only [skipCtrlRun, Option.some.injEq] at h1; subst h1
    simpa [Nat.add_zero] using h2
  | succ m ih =>
    simp only [skipCtrlRun] at h1
    cases hget : ops[ip]? with
    | none => rw [hget] at h1; cases h1
    | some op =>
      rw [hget] at h1; dsimp only at h1
      cases hst : skipCtrlStep op s0 with
      | none => rw [hst] at h1; cases h1
      | some sm =>
        rw [hst] at h1
        rw [show m + 1 + k2 = (m + k2) + 1 by omega]
        simp only [skipCtrlRun, hget, hst]
        exact ih (ip + 1) sm h1 (by simpa [Nat.add_assoc, Nat.add_comm 1 m] using h2)

private theorem skipCtrlRun_one (ops : Array Opcode) (ip : Nat) (op : Opcode) (s0 s1 : List ControlEntry)
    (hip : ip < ops.size) (hop : ops[ip]'hip = op) (hst : skipCtrlStep op s0 = some s1) :
    skipCtrlRun ops ip 1 s0 = some s1 := by
  simp only [skipCtrlRun, Array.getElem?_eq_getElem hip, hop, hst]

private theorem skipCtrlRun_nonctrl (ops : Array Opcode) (ip len : Nat) (s0 : List ControlEntry)
    (h : ∀ j < len, ∃ (hip : ip + j < ops.size), skipCtrlStep (ops[ip + j]'hip) s0 = some s0) :
    skipCtrlRun ops ip len s0 = some s0 := by
  induction len generalizing ip with
  | zero => rfl
  | succ m ih =>
    rcases h 0 (by omega) with ⟨hip0, hst0⟩
    simp only [Nat.add_zero] at hip0 hst0
    have h1 := skipCtrlRun_one ops ip (ops[ip]'hip0) s0 s0 hip0 rfl hst0
    have h2 := ih (ip + 1) (fun j hj => by
      rcases h (j + 1) (by omega) with ⟨hipj, hstj⟩
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hstj⟩)
    rw [show m + 1 = 1 + m by omega]
    exact skipCtrlRun_add ops ip 1 m s0 s0 s0 h1 h2

/-! ### `fn 99` Loop 1: Binary 384B Pre-Chunking (`ip = 5..25`) -/

private theorem fn99_prechunk_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c : ByteArray) (stk rest altBase : List ByteArray)
    (hcMod : c.size % 32 = 0) (hcMax : c.size ≤ 10000)
    (hnextPos : ∀ next ∈ stk, 0 < next.size ∧ next.size ≤ 10000) :
    let st0 : VmState := {
      ops := v2FnOps_99, ip := 5, codeSep := cs,
      stack := c :: (stk ++ ByteArray.empty :: rest),
      altStack := altBase, controlStack := .loop 4 false :: ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    if 384 < c.size then
      let mid := (c.size / 64) * 32
      RunsTo 21 st0 { st0 with
        ip := 5,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest) }
    else if 0 < c.size then
      match stk with
      | [] =>
        RunsTo 21 st0
          { st0 with ip := 26, stack := ByteArray.empty :: rest, altStack := c :: altBase, controlStack := ctrl }
      | n :: stk' =>
        RunsTo 21 st0
          { st0 with ip := 5, stack := n :: (stk' ++ ByteArray.empty :: rest), altStack := c :: altBase }
    else
      match stk with
      | [] =>
        RunsTo 21 st0 { st0 with ip := 26, stack := ByteArray.empty :: rest, controlStack := ctrl }
      | n :: stk' =>
        RunsTo 21 st0 { st0 with ip := 5, stack := n :: (stk' ++ ByteArray.empty :: rest) } := by
  intro st0
  have hactL : executionIsActive (.loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hfC := fitsNum_small c.size (by omega)
  have hf384 := fitsNum_small 384 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have h384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) := encodeScriptNum_384.symm
  -- Ops 5..7: SIZE, PUSH 384, GREATERTHAN (3 steps)
  have h5_7 : RunsTo 3 st0
      { st0 with
        ip := 8,
        stack := encodeBool (decide (Int.ofNat c.size > Int.ofNat 384)) :: c :: (stk ++ ByteArray.empty :: rest) } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_size hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 5 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 6 (by decide)]; rfl) (by decide) (by decide)
    rw [h384]
    apply rt_gt hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 7 (by decide)]; rfl) hfC hf384
    exact runsTo_refl _
  -- Helper for tail ops 23..25 (SIZE, NOT, UNTIL) given top chunk `top` and `htop`
  have hTail : ∀ (top : ByteArray) (r' alt' : List ByteArray) (htop : top.size ≤ 10000),
      RunsTo 3
        { st0 with ip := 23, stack := top :: r', altStack := alt' }
        (if top.size = 0 then
          { st0 with ip := 26, stack := top :: r', altStack := alt', controlStack := ctrl }
         else
          { st0 with ip := 5, stack := top :: r', altStack := alt' }) := by
    intro top r' alt' htop
    have hfT := fitsNum_small top.size (by omega)
    have h23_24 : RunsTo 2
        { st0 with ip := 23, stack := top :: r', altStack := alt' }
        { st0 with ip := 25, stack := encodeBool (top.size == 0) :: top :: r', altStack := alt' } := by
      apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
      apply rt_size hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 23 (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 24 (by decide)]; rfl) hfT
      rw [encodeNotInt_nat']
      exact runsTo_refl _
    by_cases ht0 : top.size = 0
    · simp only [ht0, ↓reduceIte]
      have hbeq : (top.size == 0) = true := by rw [ht0]; rfl
      rw [hbeq] at h23_24
      have h25 := runsTo_until_exit
        { st0 with ip := 25, stack := encodeBool true :: top :: r', altStack := alt' }
        4 ctrl (encodeBool true) _ rfl hact
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 25 (by decide)]; rfl) rfl rfl (by decide)
      exact runsTo_trans h23_24 h25
    · simp only [ht0, ↓reduceIte]
      have hbeq : (top.size == 0) = false := by simp [BEq.beq, ht0]
      rw [hbeq] at h23_24
      have h25 := runsTo_until_continue
        { st0 with ip := 25, stack := encodeBool false :: top :: r', altStack := alt' }
        4 ctrl (encodeBool false) _ rfl hact
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 25 (by decide)]; rfl) rfl rfl (by decide)
      exact runsTo_trans h23_24 h25
  by_cases hgt : 384 < c.size
  · simp only [hgt, ↓reduceIte]
    have hd : decide (Int.ofNat c.size > Int.ofNat 384) = true := by
      simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    rw [hd] at h5_7
    have h8 := runsTo_if_enter
      { st0 with ip := 8, stack := encodeBool true :: c :: (stk ++ ByteArray.empty :: rest) }
      (encodeBool true) _ rfl hactL
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 8 (by decide)]; rfl) rfl
    have hactIf : executionIsActive (.cond true :: .loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
    let mid := (c.size / 64) * 32
    have hmidLe : mid ≤ c.size := by dsimp [mid]; omega
    have h9_14 : RunsTo 6
        { st0 with ip := 9, controlStack := .cond true :: .loop 4 false :: ctrl }
        { st0 with
          ip := 15,
          stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
          controlStack := .cond true :: .loop 4 false :: ctrl } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
      apply rt_size hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 9 (by decide)]; rfl)
      apply rt_smallInt 6 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 10 (by decide)]; rfl)
      apply rt_rshift hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 11 (by decide)]; rfl) hfC hf6 (Int.natCast_nonneg _)
        (by rw [fdiv_nat_eq]; exact fitsNum_small _ (by omega))
      rw [fdiv_nat_eq]
      apply rt_smallInt 5 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 12 (by decide)]; rfl)
      apply rt_lshift hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 13 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) hf5 (by decide)
        (by change FitsNum (Int.ofNat (c.size / 64 * 32)); exact fitsNum_small _ (by omega))
      change RunsTo _ { ops := _, ip := _, codeSep := _, stack := encodeScriptNum (Int.ofNat mid) :: _, altStack := _, controlStack := _, fnTable := _, tx := _, inputIndex := _, cfg := _, error := _ } _
      apply rt_split hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 14 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) hmidLe
      exact runsTo_refl _
    have h15 := runsTo_else
      { st0 with
        ip := 15,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond true :: .loop 4 false :: ctrl }
      true (.loop 4 false :: ctrl) rfl
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 15 (by decide)]; rfl) rfl
    have hskip16_21 : skipCtrlRun v2FnOps_99 16 6 [] = some [] := by
      have h16 := skipCtrlRun_one v2FnOps_99 16 .opSize [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 16 (by decide)]; rfl) rfl
      have h17 := skipCtrlRun_one v2FnOps_99 17 .opIf [] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 17 (by decide)]; rfl) rfl
      have h18 := skipCtrlRun_one v2FnOps_99 18 .opToAltStack [.cond false] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 18 (by decide)]; rfl) rfl
      have h19 := skipCtrlRun_one v2FnOps_99 19 .opElse [.cond false] [.cond true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 19 (by decide)]; rfl) rfl
      have h20 := skipCtrlRun_one v2FnOps_99 20 .opDrop [.cond true] [.cond true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 20 (by decide)]; rfl) rfl
      have h21 := skipCtrlRun_one v2FnOps_99 21 .opEndIf [.cond true] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 21 (by decide)]; rfl) rfl
      exact skipCtrlRun_add _ 16 1 5 _ _ _ h16 (skipCtrlRun_add _ 17 1 4 _ _ _ h17
        (skipCtrlRun_add _ 18 1 3 _ _ _ h18 (skipCtrlRun_add _ 19 1 2 _ _ _ h19
          (skipCtrlRun_add _ 20 1 1 _ _ _ h20 h21))))
    have h16_21 := runsTo_skip_inactive_ctrl
      { st0 with
        ip := 16,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond false :: .loop 4 false :: ctrl }
      6 [] [] (.cond false :: .loop 4 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip16_21
    have h22 := runsTo_endif
      { st0 with
        ip := 22,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond false :: .loop 4 false :: ctrl }
      false (.loop 4 false :: ctrl) rfl
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 22 (by decide)]; rfl) rfl
    have hrSz : (c.extract mid c.size).size = c.size - mid := by rw [ba_size_extract c mid c.size hmidLe]; omega
    have hT := hTail (c.extract mid c.size) (c.extract 0 mid :: (stk ++ ByteArray.empty :: rest)) altBase (by omega)
    have hrNe0 : (c.extract mid c.size).size ≠ 0 := by rw [hrSz]; dsimp [mid]; omega
    simp only [hrNe0, ↓reduceIte] at hT
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h5_7 h8) h9_14) h15) h16_21) h22) hT)
  · simp only [hgt, ↓reduceIte]
    have hd : decide (Int.ofNat c.size > Int.ofNat 384) = false := by
      simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
    rw [hd] at h5_7
    have h8 := runsTo_if_enter
      { st0 with ip := 8, stack := encodeBool false :: c :: (stk ++ ByteArray.empty :: rest) }
      (encodeBool false) _ rfl hactL
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 8 (by decide)]; rfl) rfl
    have hskip9_14 : skipCtrlRun v2FnOps_99 9 6 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 9 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 10 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 11 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 12 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 13 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 14 (by decide)]; rfl⟩
    have h9_14 := runsTo_skip_inactive_ctrl
      { st0 with ip := 9, controlStack := .cond false :: .loop 4 false :: ctrl }
      6 [] [] (.cond false :: .loop 4 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip9_14
    have h15 := runsTo_else
      { st0 with ip := 15, controlStack := .cond false :: .loop 4 false :: ctrl }
      false (.loop 4 false :: ctrl) rfl
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 15 (by decide)]; rfl) rfl
    have hactElse : executionIsActive (.cond true :: .loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h16 : RunsTo 1
        { st0 with ip := 16, controlStack := .cond true :: .loop 4 false :: ctrl }
        { st0 with
          ip := 17,
          stack := encodeScriptNum (Int.ofNat c.size) :: c :: (stk ++ ByteArray.empty :: rest),
          controlStack := .cond true :: .loop 4 false :: ctrl } :=
      step1_size _ c _ rfl hactElse (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 16 (by decide)]; rfl) rfl
    have h17 := runsTo_if_enter
      { st0 with
        ip := 17,
        stack := encodeScriptNum (Int.ofNat c.size) :: c :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond true :: .loop 4 false :: ctrl }
      (encodeScriptNum (Int.ofNat c.size)) _ rfl hactElse
      (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
      (by dsimp only [st0]; rw [ops99_c0 17 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at h17
    have hPre17 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h5_7 h8) h9_14) h15) h16) h17
    by_cases hpos : 0 < c.size
    · simp only [hpos, ↓reduceIte]
      have hd2 : decide (c.size ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd2] at hPre17
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h18 : RunsTo 1
          { st0 with ip := 18, controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl }
          { st0 with
            ip := 19,
            stack := stk ++ ByteArray.empty :: rest,
            altStack := c :: altBase,
            controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl } :=
        step1_toAltStack _ c _ rfl hactIn (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
          (by dsimp only [st0]; rw [ops99_c0 18 (by decide)]; rfl) rfl
      have h19 := runsTo_else
        { st0 with
          ip := 19,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl }
        true (.cond true :: .loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 19 (by decide)]; rfl) rfl
      have h20 := runsTo_skip_inactive_ctrl
        { st0 with
          ip := 20,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond false :: .cond true :: .loop 4 false :: ctrl }
        1 [] [] (.cond false :: .cond true :: .loop 4 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one v2FnOps_99 20 .opDrop [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 20 (by decide)]; rfl) rfl)
      have h21 := runsTo_endif
        { st0 with
          ip := 21,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond false :: .cond true :: .loop 4 false :: ctrl }
        false (.cond true :: .loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 21 (by decide)]; rfl) rfl
      have h22 := runsTo_endif
        { st0 with
          ip := 22,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond true :: .loop 4 false :: ctrl }
        true (.loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 22 (by decide)]; rfl) rfl
      have hMid := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre17 h18) h19) h20) h21) h22
      cases stk with
      | nil =>
        have hT := hTail ByteArray.empty rest (c :: altBase) (by decide)
        have h0 : ByteArray.empty.size = 0 := rfl
        simp only [h0, ↓reduceIte] at hT
        exact rt_cast_cost (by decide) (runsTo_trans hMid hT)
      | cons n stk' =>
        have hnPos := (hnextPos n (List.Mem.head _)).1
        have hnLe := (hnextPos n (List.Mem.head _)).2
        have hT := hTail n (stk' ++ ByteArray.empty :: rest) (c :: altBase) hnLe
        have hnNe0 : n.size ≠ 0 := by omega
        simp only [hnNe0, ↓reduceIte] at hT
        exact rt_cast_cost (by decide) (runsTo_trans hMid hT)
    · simp only [hpos, ↓reduceIte]
      have hd2 : decide (c.size ≠ 0) = false := by
        have h0 : c.size = 0 := by omega
        rw [h0]; decide
      rw [hd2] at hPre17
      have h18 := runsTo_skip_inactive_ctrl
        { st0 with ip := 18, controlStack := .cond false :: .cond true :: .loop 4 false :: ctrl }
        1 [] [] (.cond false :: .cond true :: .loop 4 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one v2FnOps_99 18 .opToAltStack [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 18 (by decide)]; rfl) rfl)
      have h19 := runsTo_else
        { st0 with ip := 19, controlStack := .cond false :: .cond true :: .loop 4 false :: ctrl }
        false (.cond true :: .loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 19 (by decide)]; rfl) rfl
      have hactIn2 : executionIsActive (.cond true :: .cond true :: .loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h20 : RunsTo 1
          { st0 with ip := 20, controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl }
          { st0 with
            ip := 21,
            stack := stk ++ ByteArray.empty :: rest,
            controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl } :=
        step1_drop _ c _ rfl hactIn2 (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
          (by dsimp only [st0]; rw [ops99_c0 20 (by decide)]; rfl) rfl
      have h21 := runsTo_endif
        { st0 with
          ip := 21,
          stack := stk ++ ByteArray.empty :: rest,
          controlStack := .cond true :: .cond true :: .loop 4 false :: ctrl }
        true (.cond true :: .loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 21 (by decide)]; rfl) rfl
      have h22 := runsTo_endif
        { st0 with
          ip := 22,
          stack := stk ++ ByteArray.empty :: rest,
          controlStack := .cond true :: .loop 4 false :: ctrl }
        true (.loop 4 false :: ctrl) rfl
        (by dsimp only [st0]; rw [v2FnOps_99_size]; omega)
        (by dsimp only [st0]; rw [ops99_c0 22 (by decide)]; rfl) rfl
      have hMid := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre17 h18) h19) h20) h21) h22
      cases stk with
      | nil =>
        have hT := hTail ByteArray.empty rest altBase (by decide)
        have h0 : ByteArray.empty.size = 0 := rfl
        simp only [h0, ↓reduceIte] at hT
        exact rt_cast_cost (by decide) (runsTo_trans hMid hT)
      | cons n stk' =>
        have hnPos := (hnextPos n (List.Mem.head _)).1
        have hnLe := (hnextPos n (List.Mem.head _)).2
        have hT := hTail n (stk' ++ ByteArray.empty :: rest) altBase hnLe
        have hnNe0 : n.size ≠ 0 := by omega
        simp only [hnNe0, ↓reduceIte] at hT
        exact rt_cast_cost (by decide) (runsTo_trans hMid hT)

private theorem fn99_prechunk_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest altTail : List ByteArray)
    (fuel : Nat) (c : ByteArray) (stk altAcc : List ByteArray)
    (hfuel : prechunkMeasure (c :: stk) ≤ fuel)
    (hcMod : c.size % 32 = 0) (hcMax : c.size ≤ 10000)
    (hstk : ∀ x ∈ stk, x.size % 32 = 0 ∧ 0 < x.size ∧ x.size ≤ 10000) :
    let (chunks, steps) := merklePrechunkAux fuel (c :: stk) altAcc
    RunsTo steps
      { ops := v2FnOps_99, ip := 5, codeSep := cs,
        stack := c :: (stk ++ ByteArray.empty :: rest),
        altStack := altAcc ++ altTail, controlStack := .loop 4 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 26, codeSep := cs,
        stack := ByteArray.empty :: rest,
        altStack := chunks ++ altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction fuel generalizing c stk altAcc with
  | zero =>
    simp [prechunkMeasure] at hfuel
  | succ f ih =>
    have hstep := fn99_prechunk_step tx idx cfg hcfg fn cs ctrl hact c stk rest (altAcc ++ altTail)
      hcMod hcMax (fun x hx => ⟨(hstk x hx).2.1, (hstk x hx).2.2⟩)
    dsimp only at hstep
    simp only [merklePrechunkAux]
    by_cases hgt : 384 < c.size
    · simp only [hgt, ↓reduceIte] at hstep ⊢
      let mid := (c.size / 64) * 32
      let left := c.extract 0 mid
      let right := c.extract mid c.size
      have hmidLe : mid ≤ c.size := by dsimp [mid]; omega
      have hlSz : left.size = mid := by dsimp [left]; rw [ba_size_extract c 0 mid (by omega)]; omega
      have hrSz : right.size = c.size - mid := by dsimp [right]; rw [ba_size_extract c mid c.size hmidLe]; omega
      have hlGe : 192 ≤ left.size := by dsimp [mid] at hlSz; omega
      have hrGe : 192 ≤ right.size := by dsimp [mid] at hrSz; omega
      have hmeas : prechunkMeasure (right :: left :: stk) ≤ f := by
        simp only [prechunkMeasure] at hfuel ⊢
        have hsum : left.size + right.size = c.size := by omega
        have hsq : c.size * c.size = left.size * left.size + 2 * (left.size * right.size) + right.size * right.size := by
          rw [← hsum]
          have e1 : (left.size + right.size) * (left.size + right.size) =
              left.size * left.size + left.size * right.size + right.size * left.size + right.size * right.size := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          have e2 : right.size * left.size = left.size * right.size := Nat.mul_comm _ _
          omega
        have hprod : 2 ≤ 2 * (left.size * right.size) := by
          have : 192 * 192 ≤ left.size * right.size := Nat.mul_le_mul hlGe hrGe
          omega
        omega
      have hrec := ih right (left :: stk) altAcc hmeas (by rw [hrSz]; dsimp [mid]; omega) (by omega)
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨by rw [hlSz]; dsimp [mid]; omega, by omega, by omega⟩
          · exact hstk x hx)
      exact runsTo_trans hstep hrec
    · simp only [hgt, ↓reduceIte] at hstep ⊢
      by_cases hpos : 0 < c.size
      · simp only [hpos, ↓reduceIte] at hstep ⊢
        cases stk with
        | nil =>
          cases f with
          | zero => simp [merklePrechunkAux]; exact hstep
          | succ f' => simp [merklePrechunkAux]; exact hstep
        | cons n stk' =>
          have hn := hstk n (List.Mem.head _)
          have hstk' : ∀ x ∈ stk', x.size % 32 = 0 ∧ 0 < x.size ∧ x.size ≤ 10000 := fun x hx => hstk x (List.Mem.tail _ hx)
          have hmeas : prechunkMeasure (n :: stk') ≤ f := by simp only [prechunkMeasure] at hfuel ⊢; omega
          have hrec := ih n stk' (c :: altAcc) hmeas hn.1 hn.2.2 hstk'
          exact runsTo_trans hstep hrec
      · simp only [hpos, ↓reduceIte] at hstep ⊢
        cases stk with
        | nil =>
          cases f with
          | zero => simp [merklePrechunkAux]; exact hstep
          | succ f' => simp [merklePrechunkAux]; exact hstep
        | cons n stk' =>
          have hn := hstk n (List.Mem.head _)
          have hstk' : ∀ x ∈ stk', x.size % 32 = 0 ∧ 0 < x.size ∧ x.size ≤ 10000 := fun x hx => hstk x (List.Mem.tail _ hx)
          have hmeas : prechunkMeasure (n :: stk') ≤ f := by simp only [prechunkMeasure] at hfuel ⊢; omega
          have hrec := ih n stk' altAcc hmeas hn.1 hn.2.2 hstk'
          exact runsTo_trans hstep hrec

/-! ### `fn 99` Leaf Dispatch & 5-Step `msb32` (`ip = 33..126`) -/

private theorem fn99_msb32_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (ip0 shift : Nat) (n acc : Nat) (rest alt : List ByteArray)
    (hn : n < 2 ^ 32) (hacc : acc < 32) (hsh : shift ≤ 16)
    (h0 : ip0 + 10 < v2FnOps_99.size)
    (hop0 : v2FnOps_99[ip0]'(by omega) = .opDup)
    (hop1 : v2FnOps_99[ip0 + 1]'(by omega) = .opSmallInt shift)
    (hop2 : v2FnOps_99[ip0 + 2]'(by omega) = .opRShiftNum)
    (hop3 : v2FnOps_99[ip0 + 3]'(by omega) = .opIf)
    (hop4 : v2FnOps_99[ip0 + 4]'(by omega) = .opSmallInt shift)
    (hop5 : v2FnOps_99[ip0 + 5]'(by omega) = .opRShiftNum)
    (hop6 : v2FnOps_99[ip0 + 6]'(by omega) = .opSwap)
    (hop7 : v2FnOps_99[ip0 + 7]'(by omega) = .opSmallInt shift)
    (hop8 : v2FnOps_99[ip0 + 8]'(by omega) = .opAdd)
    (hop9 : v2FnOps_99[ip0 + 9]'(by omega) = .opSwap)
    (hop10 : v2FnOps_99[ip0 + 10]'(by omega) = .opEndIf) :
    let (acc', n') := if 0 < n / 2 ^ shift then (acc + shift, n / 2 ^ shift) else (acc, n)
    RunsTo 11
      { ops := v2FnOps_99, ip := ip0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := ip0 + 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n') :: encodeScriptNum (Int.ofNat acc') :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfN := fitsNum_small n (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfA := fitsNum_small acc (by omega)
  have hfS := fitsNum_small shift (by omega)
  have hfD := fitsNum_small (n / 2 ^ shift) (by
    have hle : n / 2 ^ shift ≤ n := Nat.div_le_self _ _
    have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfAS := fitsNum_small (acc + shift) (by omega)
  have hPre : RunsTo 3
      { ops := v2FnOps_99, ip := ip0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := ip0 + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_dup hact (by omega) hop0
    apply rt_smallInt shift hact (by omega) hop1
    apply rt_rshift hcfg hact (by omega) hop2 hfN hfS (Int.natCast_nonneg _) (by rw [fdiv_nat_eq]; exact hfD)
    rw [fdiv_nat_eq]; exact runsTo_refl _
  have hIf := runsTo_if_enter
    { ops := v2FnOps_99, ip := ip0 + 3, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (encodeScriptNum (Int.ofNat (n / 2 ^ shift))) _ rfl hact (by dsimp only; omega) hop3 rfl
  rw [toBool_encodeScriptNum_nat] at hIf
  by_cases hpos : 0 < n / 2 ^ shift
  · simp only [hpos, ↓reduceIte]
    have hd : decide (n / 2 ^ shift ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
    rw [hd] at hIf
    have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have hBody : RunsTo 6
        { ops := v2FnOps_99, ip := ip0 + 4, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := ip0 + 10, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat (acc + shift)) :: rest,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
      apply rt_smallInt shift hactIf (by omega) hop4
      apply rt_rshift hcfg hactIf (by omega) hop5 hfN hfS (Int.natCast_nonneg _) (by rw [fdiv_nat_eq]; exact hfD)
      rw [fdiv_nat_eq]
      apply rt_swap hactIf (by omega) hop6
      apply rt_smallInt shift hactIf (by omega) hop7
      apply rt_add hcfg hactIf (by omega) hop8 hfA hfS (by rw [ofNat_add_eq]; exact hfAS)
      rw [ofNat_add_eq]
      apply rt_swap hactIf (by omega) hop9
      exact runsTo_refl _
    have hEnd := runsTo_endif
      { ops := v2FnOps_99, ip := ip0 + 10, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat (acc + shift)) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; omega) hop10 rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPre hIf) hBody) hEnd)
  · simp only [hpos, ↓reduceIte]
    have hd : decide (n / 2 ^ shift ≠ 0) = false := by
      have h0 : n / 2 ^ shift = 0 := Nat.eq_zero_of_not_pos hpos
      rw [h0]; decide
    rw [hd] at hIf
    have hskip : skipCtrlRun v2FnOps_99 (ip0 + 4) 6 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 0]'(by omega) = v2FnOps_99[ip0 + 4]'(by omega) := by congr 1
                            rw [heq, hop4]; rfl⟩
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 1]'(by omega) = v2FnOps_99[ip0 + 5]'(by omega) := by congr 1
                            rw [heq, hop5]; rfl⟩
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 2]'(by omega) = v2FnOps_99[ip0 + 6]'(by omega) := by congr 1
                            rw [heq, hop6]; rfl⟩
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 3]'(by omega) = v2FnOps_99[ip0 + 7]'(by omega) := by congr 1
                            rw [heq, hop7]; rfl⟩
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 4]'(by omega) = v2FnOps_99[ip0 + 8]'(by omega) := by congr 1
                            rw [heq, hop8]; rfl⟩
      · exact ⟨by omega, by have heq : v2FnOps_99[ip0 + 4 + 5]'(by omega) = v2FnOps_99[ip0 + 9]'(by omega) := by congr 1
                            rw [heq, hop9]; rfl⟩
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := ip0 + 4, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      6 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip
    have hEnd := runsTo_endif
      { ops := v2FnOps_99, ip := ip0 + 10, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; omega) hop10 rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPre hIf) hSkip) hEnd)

private theorem fn99_msb32 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (rest alt : List ByteArray) (hn : n < 2 ^ 32) :
    RunsTo 53
      { ops := v2FnOps_99, ip := 63, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 116, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 n)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p1 := if 0 < n / 65536 then (16, n / 65536) else (0, n)
  let p2 := if 0 < p1.2 / 256 then (p1.1 + 8, p1.2 / 256) else (p1.1, p1.2)
  let p3 := if 0 < p2.2 / 16 then (p2.1 + 4, p2.2 / 16) else (p2.1, p2.2)
  let p4 := if 0 < p3.2 / 4 then (p3.1 + 2, p3.2 / 4) else (p3.1, p3.2)
  have h1 : p1.2 < 2 ^ 32 ∧ p1.1 < 32 := by
    dsimp only [p1]; split <;> constructor <;> omega
  have h2 : p2.2 < 2 ^ 32 ∧ p2.1 < 32 := by
    dsimp only [p2]; split
    · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
      constructor <;> omega
    · exact h1
  have h3 : p3.2 < 2 ^ 32 ∧ p3.1 < 32 := by
    dsimp only [p3]; split
    · have : p2.1 ≤ 24 := by
        dsimp only [p2]; split
        · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
          omega
        · dsimp only [p1]; split <;> omega
      constructor <;> omega
    · exact h2
  have h4 : p4.2 < 2 ^ 32 ∧ p4.1 ≤ 30 := by
    dsimp only [p4]; split
    · have : p3.1 ≤ 28 := by
        dsimp only [p3]; split
        · have : p2.1 ≤ 24 := by
            dsimp only [p2]; split
            · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
              omega
            · dsimp only [p1]; split <;> omega
          omega
        · dsimp only [p2]; split
          · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
            omega
          · dsimp only [p1]; split <;> omega
      constructor <;> omega
    · constructor
      · exact h3.1
      · dsimp only [p3]; split
        · have : p2.1 ≤ 24 := by
            dsimp only [p2]; split
            · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
              omega
            · dsimp only [p1]; split <;> omega
          omega
        · dsimp only [p2]; split
          · have : p1.1 ≤ 16 := by dsimp only [p1]; split <;> omega
            omega
          · dsimp only [p1]; split <;> omega
  have hS1 := fn99_msb32_step tx idx cfg hcfg fn cs ctrl hact 63 16 n 0 rest alt hn (by decide) (by decide)
    (by rw [v2FnOps_99_size]; omega)
    (by rw [ops99_c1 23 (by decide)]; rfl) (by rw [ops99_c1 24 (by decide)]; rfl)
    (by rw [ops99_c1 25 (by decide)]; rfl) (by rw [ops99_c1 26 (by decide)]; rfl)
    (by rw [ops99_c1 27 (by decide)]; rfl) (by rw [ops99_c1 28 (by decide)]; rfl)
    (by rw [ops99_c1 29 (by decide)]; rfl) (by rw [ops99_c1 30 (by decide)]; rfl)
    (by rw [ops99_c1 31 (by decide)]; rfl) (by rw [ops99_c1 32 (by decide)]; rfl)
    (by rw [ops99_c1 33 (by decide)]; rfl)
  have hS2 := fn99_msb32_step tx idx cfg hcfg fn cs ctrl hact 74 8 p1.2 p1.1 rest alt h1.1 h1.2 (by decide)
    (by rw [v2FnOps_99_size]; omega)
    (by rw [ops99_c1 34 (by decide)]; rfl) (by rw [ops99_c1 35 (by decide)]; rfl)
    (by rw [ops99_c1 36 (by decide)]; rfl) (by rw [ops99_c1 37 (by decide)]; rfl)
    (by rw [ops99_c1 38 (by decide)]; rfl) (by rw [ops99_c1 39 (by decide)]; rfl)
    (by rw [ops99_c2 0 (by decide)]; rfl) (by rw [ops99_c2 1 (by decide)]; rfl)
    (by rw [ops99_c2 2 (by decide)]; rfl) (by rw [ops99_c2 3 (by decide)]; rfl)
    (by rw [ops99_c2 4 (by decide)]; rfl)
  have hS3 := fn99_msb32_step tx idx cfg hcfg fn cs ctrl hact 85 4 p2.2 p2.1 rest alt h2.1 h2.2 (by decide)
    (by rw [v2FnOps_99_size]; omega)
    (by rw [ops99_c2 5 (by decide)]; rfl) (by rw [ops99_c2 6 (by decide)]; rfl)
    (by rw [ops99_c2 7 (by decide)]; rfl) (by rw [ops99_c2 8 (by decide)]; rfl)
    (by rw [ops99_c2 9 (by decide)]; rfl) (by rw [ops99_c2 10 (by decide)]; rfl)
    (by rw [ops99_c2 11 (by decide)]; rfl) (by rw [ops99_c2 12 (by decide)]; rfl)
    (by rw [ops99_c2 13 (by decide)]; rfl) (by rw [ops99_c2 14 (by decide)]; rfl)
    (by rw [ops99_c2 15 (by decide)]; rfl)
  have hS4 := fn99_msb32_step tx idx cfg hcfg fn cs ctrl hact 96 2 p3.2 p3.1 rest alt h3.1 h3.2 (by decide)
    (by rw [v2FnOps_99_size]; omega)
    (by rw [ops99_c2 16 (by decide)]; rfl) (by rw [ops99_c2 17 (by decide)]; rfl)
    (by rw [ops99_c2 18 (by decide)]; rfl) (by rw [ops99_c2 19 (by decide)]; rfl)
    (by rw [ops99_c2 20 (by decide)]; rfl) (by rw [ops99_c2 21 (by decide)]; rfl)
    (by rw [ops99_c2 22 (by decide)]; rfl) (by rw [ops99_c2 23 (by decide)]; rfl)
    (by rw [ops99_c2 24 (by decide)]; rfl) (by rw [ops99_c2 25 (by decide)]; rfl)
    (by rw [ops99_c2 26 (by decide)]; rfl)
  -- Step 5 (ops 107..115, 9 ops): DUP, 1, RSHIFTNUM, IF, SWAP, 1ADD, SWAP, ENDIF, DROP
  have hfP4 := fitsNum_small p4.2 (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfP4D := fitsNum_small (p4.2 / 2) (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfA4 := fitsNum_small p4.1 (by omega)
  have hfA41 := fitsNum_small (p4.1 + 1) (by omega)
  have hS5 : RunsTo 9
      { ops := v2FnOps_99, ip := 107, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 116, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (if 0 < p4.2 / 2 then p4.1 + 1 else p4.1)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hPre5 : RunsTo 3
        { ops := v2FnOps_99, ip := 107, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 110, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (p4.2 / 2)) :: encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_dup hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 27 (by decide)]; rfl)
      apply rt_smallInt 1 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 28 (by decide)]; rfl)
      apply rt_rshift hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 29 (by decide)]; rfl)
        hfP4 (fitsNum_small 1 (by decide)) (Int.natCast_nonneg _) (by rw [fdiv_nat_eq]; exact hfP4D)
      rw [fdiv_nat_eq]; exact runsTo_refl _
    have hIf5 := runsTo_if_enter
      { ops := v2FnOps_99, ip := 110, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (p4.2 / 2)) :: encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (p4.2 / 2))) _ rfl hact
      (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 30 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at hIf5
    by_cases hpos : 0 < p4.2 / 2
    · simp only [hpos, ↓reduceIte]
      have hd : decide (p4.2 / 2 ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd] at hIf5
      have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hB5 : RunsTo 3
          { ops := v2FnOps_99, ip := 111, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 114, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 31 (by decide)]; rfl)
        apply rt_1add hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 32 (by decide)]; rfl) hfA4 hfA41
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 33 (by decide)]; rfl)
        exact runsTo_refl _
      have hE5 := runsTo_endif
        { ops := v2FnOps_99, ip := 114, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 34 (by decide)]; rfl) rfl
      have hD5 : RunsTo 1
          { ops := v2FnOps_99, ip := 115, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 116, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        step1_drop _ _ _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 35 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre5 hIf5) hB5) hE5) hD5)
    · simp only [hpos, ↓reduceIte]
      have hd : decide (p4.2 / 2 ≠ 0) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [hd] at hIf5
      have hskip5 : skipCtrlRun v2FnOps_99 111 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 31 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 32 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 33 (by decide)]; rfl⟩
      have hB5 := runsTo_skip_inactive_ctrl
        { ops := v2FnOps_99, ip := 111, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip5
      have hE5 := runsTo_endif
        { ops := v2FnOps_99, ip := 114, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 34 (by decide)]; rfl) rfl
      have hD5 : RunsTo 1
          { ops := v2FnOps_99, ip := 115, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 116, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        step1_drop _ _ _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 35 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre5 hIf5) hB5) hE5) hD5)
  have hMsbEq : (if 0 < p4.2 / 2 then p4.1 + 1 else p4.1) = msb32 n := rfl
  rw [hMsbEq] at hS5
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hS1 hS2) hS3) hS4) hS5)

private theorem fn99_leaf_dispatch (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sibsBuf : ByteArray) (leafIdx : Nat) (leafHash : ByteArray)
    (rem : List (Nat × ByteArray)) (height : Nat) (pendStk alt : List ByteArray)
    (hH : height ≤ 28) (hidx : leafIdx < 2 ^ height) (hleafSz : leafHash.size = 32)
    (hrem : match rem with
      | [] => True
      | (nextIdx, nextHash) :: _ => nextIdx < 2 ^ height ∧ nextHash.size = 32 ∧ (leafIdx ^^^ nextIdx) ≠ 0) :
    let tailBlob := encodeMerkleLeaves rem
    let target := match rem with | [] => height | (nextIdx, _) :: _ => msb32 (leafIdx ^^^ nextIdx)
    RunsTo 94
      { ops := v2FnOps_99, ip := 33, codeSep := cs,
        stack := sibsBuf :: encodeMerkleLeaves ((leafIdx, leafHash) :: rem) :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 127, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro tailBlob target
  let idx4 := ByteArray.mk (encodeNatFixed 4 leafIdx).toArray
  let leaf36 := idx4 ++ leafHash
  have hidx4Sz : idx4.size = 4 := encodeU32_size leafIdx
  have hleaf36Sz : leaf36.size = 36 := by dsimp [leaf36]; rw [ba_size_append'', hidx4Sz, hleafSz]
  have hlayerEq : encodeMerkleLeaves ((leafIdx, leafHash) :: rem) = leaf36 ++ tailBlob := rfl
  have hlayerGe36 : 36 ≤ (leaf36 ++ tailBlob).size := by rw [ba_size_append'', hleaf36Sz]; omega
  have hexL : (leaf36 ++ tailBlob).extract 0 36 = leaf36 := by rw [← hleaf36Sz]; exact ba_extract_append_left'' _ _
  have hexR : (leaf36 ++ tailBlob).extract 36 (leaf36 ++ tailBlob).size = tailBlob := by rw [← hleaf36Sz]; exact ba_extract_append_right'' _ _
  have hidxExL : leaf36.extract 0 4 = idx4 := by dsimp [leaf36]; rw [← hidx4Sz]; exact ba_extract_append_left'' _ _
  have hidxExR : leaf36.extract 4 leaf36.size = leafHash := by dsimp [leaf36]; rw [← hidx4Sz]; exact ba_extract_append_right'' _ _
  have hidx32 : leafIdx < 2 ^ 32 := by
    have : 2 ^ height ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hH
    have : 2 ^ 28 < 2 ^ 32 := by decide
    omega
  have hdecIdx : decodeScriptNum (idx4 ++ ByteArray.mk #[0x00]) = Int.ofNat leafIdx :=
    decodeScriptNum_u32_zero leafIdx hidx32
  have hidxCatSz : (idx4 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    change (idx4 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [ba_size_append'', hidx4Sz]; decide
  have hfIdx := fitsNum_small leafIdx (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hf36 := fitsNum_small 36 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  -- Ops 33..37: SWAP, PUSH 36, SPLIT, SIZE, IF (5 steps)
  have h33_36 : RunsTo 4
      { ops := v2FnOps_99, ip := 33, codeSep := cs,
        stack := sibsBuf :: encodeMerkleLeaves ((leafIdx, leafHash) :: rem) :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 37, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tailBlob.size) :: tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hlayerEq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_swap hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 33 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 34 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_36]
    apply rt_split hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 35 (by decide)]; rfl) hf36 hlayerGe36
    rw [hexL, hexR]
    apply rt_size hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 36 (by decide)]; rfl)
    exact runsTo_refl _
  have h37 := runsTo_if_enter
    { ops := v2FnOps_99, ip := 37, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat tailBlob.size) :: tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (encodeScriptNum (Int.ofNat tailBlob.size)) _ rfl hact
    (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c0 37 (by decide)]; rfl) rfl
  rw [toBool_encodeScriptNum_nat] at h37
  cases rem with
  | nil =>
    have htb0 : tailBlob.size = 0 := rfl
    have hd : decide (tailBlob.size ≠ 0) = false := by rw [htb0]; decide
    rw [hd] at h37
    -- Skip ops 38..115 (78 ops, balanced 5 IF..ENDIF inside)
    have hskip38_115 : skipCtrlRun v2FnOps_99 38 78 [] = some [] := by
      have h38_65 : skipCtrlRun v2FnOps_99 38 28 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        match j with
        | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 38 (by decide)]; rfl⟩
        | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c0 39 (by decide)]; rfl⟩
        | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 0 (by decide)]; rfl⟩
        | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 1 (by decide)]; rfl⟩
        | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 2 (by decide)]; rfl⟩
        | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 3 (by decide)]; rfl⟩
        | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 4 (by decide)]; rfl⟩
        | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 5 (by decide)]; rfl⟩
        | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 6 (by decide)]; rfl⟩
        | 9 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 7 (by decide)]; rfl⟩
        | 10 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 8 (by decide)]; rfl⟩
        | 11 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 9 (by decide)]; rfl⟩
        | 12 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 10 (by decide)]; rfl⟩
        | 13 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 11 (by decide)]; rfl⟩
        | 14 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 12 (by decide)]; rfl⟩
        | 15 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 13 (by decide)]; rfl⟩
        | 16 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 14 (by decide)]; rfl⟩
        | 17 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 15 (by decide)]; rfl⟩
        | 18 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 16 (by decide)]; rfl⟩
        | 19 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 17 (by decide)]; rfl⟩
        | 20 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 18 (by decide)]; rfl⟩
        | 21 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 19 (by decide)]; rfl⟩
        | 22 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 20 (by decide)]; rfl⟩
        | 23 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 21 (by decide)]; rfl⟩
        | 24 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 22 (by decide)]; rfl⟩
        | 25 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 23 (by decide)]; rfl⟩
        | 26 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 24 (by decide)]; rfl⟩
        | 27 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 25 (by decide)]; rfl⟩
        | _ + 28 => omega
      have hIfBlk : ∀ (ipA : Nat) (hsz : ipA + 7 < v2FnOps_99.size),
          v2FnOps_99[ipA]'(by omega) = .opIf →
          (∀ j (hj : j < 6), skipCtrlStep (v2FnOps_99[ipA + 1 + j]'(by omega)) [.cond false] = some [.cond false]) →
          v2FnOps_99[ipA + 7]'(by omega) = .opEndIf →
          skipCtrlRun v2FnOps_99 ipA 8 [] = some [] := by
        intro ipA hsz hI hM hE
        have s1 := skipCtrlRun_one v2FnOps_99 ipA .opIf [] [.cond false] (by omega) hI rfl
        have s2 := skipCtrlRun_nonctrl v2FnOps_99 (ipA + 1) 6 [.cond false] (fun j hj => ⟨by omega, hM j hj⟩)
        have s3 := skipCtrlRun_one v2FnOps_99 (ipA + 7) .opEndIf [.cond false] [] (by omega) hE rfl
        exact skipCtrlRun_add _ ipA 1 7 _ _ _ s1 (skipCtrlRun_add _ (ipA + 1) 6 1 _ _ _ s2 s3)
      have h66_73 : skipCtrlRun v2FnOps_99 66 8 [] = some [] := hIfBlk 66 (by rw [v2FnOps_99_size]; omega)
        (by rw [ops99_c1 26 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops99_c1 27 (by decide)]; rfl
          · rw [ops99_c1 28 (by decide)]; rfl
          · rw [ops99_c1 29 (by decide)]; rfl
          · rw [ops99_c1 30 (by decide)]; rfl
          · rw [ops99_c1 31 (by decide)]; rfl
          · rw [ops99_c1 32 (by decide)]; rfl)
        (by rw [ops99_c1 33 (by decide)]; rfl)
      have h74_76 : skipCtrlRun v2FnOps_99 74 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 34 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 35 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c1 36 (by decide)]; rfl⟩
      have h77_84 : skipCtrlRun v2FnOps_99 77 8 [] = some [] := hIfBlk 77 (by rw [v2FnOps_99_size]; omega)
        (by rw [ops99_c1 37 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops99_c1 38 (by decide)]; rfl
          · rw [ops99_c1 39 (by decide)]; rfl
          · rw [ops99_c2 0 (by decide)]; rfl
          · rw [ops99_c2 1 (by decide)]; rfl
          · rw [ops99_c2 2 (by decide)]; rfl
          · rw [ops99_c2 3 (by decide)]; rfl)
        (by rw [ops99_c2 4 (by decide)]; rfl)
      have h85_87 : skipCtrlRun v2FnOps_99 85 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 5 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 6 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 7 (by decide)]; rfl⟩
      have h88_95 : skipCtrlRun v2FnOps_99 88 8 [] = some [] := hIfBlk 88 (by rw [v2FnOps_99_size]; omega)
        (by rw [ops99_c2 8 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops99_c2 9 (by decide)]; rfl
          · rw [ops99_c2 10 (by decide)]; rfl
          · rw [ops99_c2 11 (by decide)]; rfl
          · rw [ops99_c2 12 (by decide)]; rfl
          · rw [ops99_c2 13 (by decide)]; rfl
          · rw [ops99_c2 14 (by decide)]; rfl)
        (by rw [ops99_c2 15 (by decide)]; rfl)
      have h96_98 : skipCtrlRun v2FnOps_99 96 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 16 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 17 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 18 (by decide)]; rfl⟩
      have h99_106 : skipCtrlRun v2FnOps_99 99 8 [] = some [] := hIfBlk 99 (by rw [v2FnOps_99_size]; omega)
        (by rw [ops99_c2 19 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops99_c2 20 (by decide)]; rfl
          · rw [ops99_c2 21 (by decide)]; rfl
          · rw [ops99_c2 22 (by decide)]; rfl
          · rw [ops99_c2 23 (by decide)]; rfl
          · rw [ops99_c2 24 (by decide)]; rfl
          · rw [ops99_c2 25 (by decide)]; rfl)
        (by rw [ops99_c2 26 (by decide)]; rfl)
      have h107_109 : skipCtrlRun v2FnOps_99 107 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 27 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 28 (by decide)]; rfl⟩
        · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 29 (by decide)]; rfl⟩
      have h110_114 : skipCtrlRun v2FnOps_99 110 5 [] = some [] := by
        have s1 := skipCtrlRun_one v2FnOps_99 110 .opIf [] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 30 (by decide)]; rfl) rfl
        have s2 := skipCtrlRun_nonctrl v2FnOps_99 111 3 [.cond false] (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hjv with rfl | rfl | rfl
          · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 31 (by decide)]; rfl⟩
          · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 32 (by decide)]; rfl⟩
          · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 33 (by decide)]; rfl⟩)
        have s3 := skipCtrlRun_one v2FnOps_99 114 .opEndIf [.cond false] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 34 (by decide)]; rfl) rfl
        exact skipCtrlRun_add _ 110 1 4 _ _ _ s1 (skipCtrlRun_add _ 111 3 1 _ _ _ s2 s3)
      have h115 := skipCtrlRun_one v2FnOps_99 115 .opDrop [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 35 (by decide)]; rfl) rfl
      exact skipCtrlRun_add _ 38 28 50 _ _ _ h38_65 (skipCtrlRun_add _ 66 8 42 _ _ _ h66_73
        (skipCtrlRun_add _ 74 3 39 _ _ _ h74_76 (skipCtrlRun_add _ 77 8 31 _ _ _ h77_84
          (skipCtrlRun_add _ 85 3 28 _ _ _ h85_87 (skipCtrlRun_add _ 88 8 20 _ _ _ h88_95
            (skipCtrlRun_add _ 96 3 17 _ _ _ h96_98 (skipCtrlRun_add _ 99 8 9 _ _ _ h99_106
              (skipCtrlRun_add _ 107 3 6 _ _ _ h107_109 (skipCtrlRun_add _ 110 5 1 _ _ _ h110_114 h115)))))))))
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 38, codeSep := cs,
        stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      78 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip38_115
    have h116 := runsTo_else
      { ops := v2FnOps_99, ip := 116, codeSep := cs,
        stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 36 (by decide)]; rfl) rfl
    have hactElse : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have h117_125 : RunsTo 9
        { ops := v2FnOps_99, ip := 117, codeSep := cs,
          stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 126, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                   tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
      apply rt_swap hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 37 (by decide)]; rfl)
      apply rt_smallInt 4 hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 38 (by decide)]; rfl)
      apply rt_split hcfg hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c2 39 (by decide)]; rfl) hf4 (by omega)
      rw [hidxExL, hidxExR]
      apply rt_swap hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 0 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 1 (by decide)]; rfl) (by decide) (by decide)
      apply rt_cat hcfg hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 2 (by decide)]; rfl) hidxCatSz
      apply rt_bin2num hcfg hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 3 (by decide)]; rfl) hidxCatSz (by rw [hdecIdx]; exact hfIdx)
      rw [hdecIdx]
      apply rt_smallInt 4 hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 4 (by decide)]; rfl)
      apply rt_pick hcfg hactElse (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 5 (by decide)]; rfl) hf4 rfl
      exact runsTo_refl _
    have h126 := runsTo_endif
      { ops := v2FnOps_99, ip := 126, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 6 (by decide)]; rfl) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h33_36 h37) hSkip) h116) h117_125) h126)
  | cons nxt rem2 =>
    rcases nxt with ⟨nextIdx, nextHash⟩
    rcases hrem with ⟨hnextLt, hnextSz, hdiffNe0⟩
    let nextIdx4 := ByteArray.mk (encodeNatFixed 4 nextIdx).toArray
    have hnextIdx4Sz : nextIdx4.size = 4 := encodeU32_size nextIdx
    have htbEq : tailBlob = nextIdx4 ++ (nextHash ++ encodeMerkleLeaves rem2) := by
      dsimp [tailBlob, encodeMerkleLeaves, nextIdx4]; exact ba_append_assoc' _ _ _
    have htbGe4 : 4 ≤ tailBlob.size := by rw [htbEq, ba_size_append'', hnextIdx4Sz]; omega
    have htbExL : tailBlob.extract 0 4 = nextIdx4 := by rw [htbEq, ← hnextIdx4Sz]; exact ba_extract_append_left'' _ _
    have hd : decide (tailBlob.size ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
    rw [hd] at h37
    have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    let diff := leafIdx ^^^ nextIdx
    have hnext32 : nextIdx < 2 ^ 32 := by
      have : 2 ^ height ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hH
      have : 2 ^ 28 < 2 ^ 32 := by decide
      omega
    have hdiff32 : diff < 2 ^ 32 := Nat.xor_lt_two_pow hidx32 hnext32
    have hdiff4Sz : (ByteArray.mk (encodeNatFixed 4 diff).toArray).size = 4 := encodeU32_size diff
    have hdiffCatSz : (ByteArray.mk (encodeNatFixed 4 diff).toArray ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
      change (ByteArray.mk (encodeNatFixed 4 diff).toArray ++ ByteArray.mk #[0x00]).size ≤ 10000
      rw [ba_size_append'', hdiff4Sz]; decide
    have hdecDiff : decodeScriptNum (ByteArray.mk (encodeNatFixed 4 diff).toArray ++ ByteArray.mk #[0x00]) = Int.ofNat diff :=
      decodeScriptNum_u32_zero diff hdiff32
    have hfDiff := fitsNum_small diff (by have : 2 ^ 32 = 4294967296 := rfl; omega)
    have h38_62 : RunsTo 25
        { ops := v2FnOps_99, ip := 38, codeSep := cs,
          stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 63, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat diff) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat leafIdx) ::
                   leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hA : RunsTo 13
          { ops := v2FnOps_99, ip := 38, codeSep := cs,
            stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 51, codeSep := cs,
            stack := idx4 :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: nextIdx4 ::
                     tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 38 (by decide)]; rfl)
        apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 39 (by decide)]; rfl)
        apply rt_split hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 0 (by decide)]; rfl) hf4 htbGe4
        rw [htbExL]
        apply rt_drop hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 1 (by decide)]; rfl)
        apply rt_rot hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 2 (by decide)]; rfl)
        apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 3 (by decide)]; rfl)
        apply rt_split hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 4 (by decide)]; rfl) hf4 (by omega)
        rw [hidxExL, hidxExR]
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 5 (by decide)]; rfl)
        apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 6 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 7 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 8 (by decide)]; rfl) hidxCatSz
        apply rt_bin2num hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 9 (by decide)]; rfl) hidxCatSz (by rw [hdecIdx]; exact hfIdx)
        rw [hdecIdx]
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 10 (by decide)]; rfl)
        exact runsTo_refl _
      have hB : RunsTo 12
          { ops := v2FnOps_99, ip := 51, codeSep := cs,
            stack := idx4 :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: nextIdx4 ::
                     tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 63, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat diff) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat leafIdx) ::
                     leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
        apply rt_smallInt 3 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 11 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 12 (by decide)]; rfl) hf3 rfl
        apply rt_xor hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 13 (by decide)]; rfl) (zipBytes_xor_u32 leafIdx nextIdx)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 14 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 15 (by decide)]; rfl) hdiffCatSz
        apply rt_bin2num hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 16 (by decide)]; rfl) hdiffCatSz (by rw [hdecDiff]; exact hfDiff)
        rw [hdecDiff]
        apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 17 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 18 (by decide)]; rfl) (by decide) (by decide)
        change RunsTo _ { ops := _, ip := _, codeSep := _, stack := encodeScriptNum 0 :: _, altStack := _, controlStack := _, fnTable := _, tx := _, inputIndex := _, cfg := _, error := _ } _
        apply rt_gt hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 19 (by decide)]; rfl) hfDiff (fitsNum_small 0 (by decide))
        have hgtT : decide (Int.ofNat diff > Int.ofNat 0) = true := by
          simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
        rw [hgtT]
        apply rt_verify hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 20 (by decide)]; rfl) (by decide)
        apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 21 (by decide)]; rfl) (by decide) (by decide)
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c1 22 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans hA hB)
    have hMsb := fn99_msb32 tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf diff
      (encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk)
      alt hdiff32
    have h116 := runsTo_else
      { ops := v2FnOps_99, ip := 116, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c2 36 (by decide)]; rfl) rfl
    have hskip117_125 : skipCtrlRun v2FnOps_99 117 9 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 37 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 38 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c2 39 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 0 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 1 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 2 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 3 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 4 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 5 (by decide)]; rfl⟩
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 117, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      9 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip117_125
    have h126 := runsTo_endif
      { ops := v2FnOps_99, ip := 126, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 6 (by decide)]; rfl) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h33_36 h37) h38_62) hMsb) h116) hSkip) h126)

/-! ### `fn 99` Loop 3: Per-Leaf Sibling Buffer Refill (`ip = 132..153`) -/

private theorem fn99_refill_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (leafIdx target : Nat) (tailStk altOut : List ByteArray)
    (ht : target ≤ 28)
    (chunks : List ByteArray) (buf : ByteArray)
    (hbufSz : buf.size ≤ 10000)
    (hch : ∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) :
    let (buf', chunks', steps) := merkleRefillAux target buf chunks
    RunsTo steps
      { ops := v2FnOps_99, ip := 132, codeSep := cs,
        stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut),
        controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 154, codeSep := cs,
        stack := buf' :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := chunks' ++ (ByteArray.mk #[0x81] :: altOut),
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hfT := fitsNum_small target (by omega)
  have hf32T := fitsNum_small (target * 32) (by omega)
  have hf1 := fitsNum_small 1 (by decide)
  have hskip139_149 : skipCtrlRun v2FnOps_99 139 11 [] = some [] := by
    have s1 := skipCtrlRun_nonctrl v2FnOps_99 139 4 [] (fun j hj => by
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjv with rfl | rfl | rfl | rfl
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 19 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 20 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 21 (by decide)]; rfl⟩
      · exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c3 22 (by decide)]; rfl⟩)
    have s2 := skipCtrlRun_one v2FnOps_99 143 .opIf [] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 23 (by decide)]; rfl) rfl
    have s3 := skipCtrlRun_one v2FnOps_99 144 .opCat [.cond false] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 24 (by decide)]; rfl) rfl
    have s4 := skipCtrlRun_one v2FnOps_99 145 (.push .op0 ByteArray.empty) [.cond false] [.cond false] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 25 (by decide)]; rfl) rfl
    have s5 := skipCtrlRun_one v2FnOps_99 146 .opElse [.cond false] [.cond true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 26 (by decide)]; rfl) rfl
    have s6 := skipCtrlRun_one v2FnOps_99 147 .opToAltStack [.cond true] [.cond true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 27 (by decide)]; rfl) rfl
    have s7 := skipCtrlRun_one v2FnOps_99 148 (.opSmallInt 1) [.cond true] [.cond true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 28 (by decide)]; rfl) rfl
    have s8 := skipCtrlRun_one v2FnOps_99 149 .opEndIf [.cond true] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 29 (by decide)]; rfl) rfl
    exact skipCtrlRun_add _ 139 4 7 _ _ _ s1 (skipCtrlRun_add _ 143 1 6 _ _ _ s2
      (skipCtrlRun_add _ 144 1 5 _ _ _ s3 (skipCtrlRun_add _ 145 1 4 _ _ _ s4
        (skipCtrlRun_add _ 146 1 3 _ _ _ s5 (skipCtrlRun_add _ 147 1 2 _ _ _ s6
          (skipCtrlRun_add _ 148 1 1 _ _ _ s7 s8))))))
  have h1_enc : encodeScriptNum 1 = ByteArray.mk #[0x01] :=
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Helper: ops 132..137 (SIZE, 4, PICK, 5, LSHIFTNUM, LESSTHAN)
  have hCmp : ∀ (b : ByteArray) (altS : List ByteArray) (hb : b.size ≤ 10000),
      RunsTo 6
        { ops := v2FnOps_99, ip := 132, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 138, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat b.size < Int.ofNat (target * 32))) ::
                   b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro b altS hb
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_size hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 12 (by decide)]; rfl)
    apply rt_smallInt 4 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 13 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 14 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 5 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 15 (by decide)]; rfl)
    apply rt_lshift hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 16 (by decide)]; rfl) hfT hf5 (by decide) hf32T
    apply rt_lt hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 17 (by decide)]; rfl) (fitsNum_small b.size (by omega)) hf32T
    exact runsTo_refl _
  -- Helper: false branch of outer IF (ops 138..153, 16 steps) -> exits loop
  have hExitGe : ∀ (b : ByteArray) (altS : List ByteArray),
      RunsTo 16
        { ops := v2FnOps_99, ip := 138, codeSep := cs,
          stack := encodeBool false :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 154, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro b altS
    have h138 := runsTo_if_enter
      { ops := v2FnOps_99, ip := 138, codeSep := cs,
        stack := encodeBool false :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 18 (by decide)]; rfl) rfl
    have hSk := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 139, codeSep := cs,
        stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      11 [] [] (.cond false :: .loop 131 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip139_149
    have h150 := runsTo_else
      { ops := v2FnOps_99, ip := 150, codeSep := cs,
        stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 30 (by decide)]; rfl) rfl
    have hactE : executionIsActive (.cond true :: .loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h151 : RunsTo 1
        { ops := v2FnOps_99, ip := 151, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 152, codeSep := cs,
          stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      step1_smallInt _ 1 rfl hactE (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 31 (by decide)]; rfl)
    have h152 := runsTo_endif
      { ops := v2FnOps_99, ip := 152, codeSep := cs,
        stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 32 (by decide)]; rfl) rfl
    have h153 := runsTo_until_exit
      { ops := v2FnOps_99, ip := 153, codeSep := cs,
        stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      131 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
      (by dsimp only; rw [ops99_c3 33 (by decide)]; rfl) rfl rfl (by rw [h1_enc]; decide)
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h138 hSk) h150) h151) h152) h153)
  induction chunks generalizing buf with
  | nil =>
    simp only [merkleRefillAux, List.nil_append]
    have hC := hCmp buf (ByteArray.mk #[0x81] :: altOut) hbufSz
    by_cases hlt : buf.size < 32 * target
    · have hd : decide (Int.ofNat buf.size < Int.ofNat (target * 32)) = true := by
        simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
      rw [hd] at hC
      have h138 := runsTo_if_enter
        { ops := v2FnOps_99, ip := 138, codeSep := cs,
          stack := encodeBool true :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 18 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: .loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h139_142 : RunsTo 4
          { ops := v2FnOps_99, ip := 139, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 143, codeSep := cs,
            stack := encodeBool false :: ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 19 (by decide)]; rfl)
        apply rt_size hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 20 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 21 (by decide)]; rfl)
        apply rt_gt hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 22 (by decide)]; rfl) hf1 hf1
        exact runsTo_refl _
      have h143 := runsTo_if_enter
        { ops := v2FnOps_99, ip := 143, codeSep := cs,
          stack := encodeBool false :: ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) _ rfl hactIf (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 23 (by decide)]; rfl) rfl
      have h144_145 := runsTo_skip_inactive_ctrl
        { ops := v2FnOps_99, ip := 144, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond false :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 [] [] (.cond false :: .cond true :: .loop 131 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_add _ 144 1 1 _ _ _
          (skipCtrlRun_one v2FnOps_99 144 .opCat [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 24 (by decide)]; rfl) rfl)
          (skipCtrlRun_one v2FnOps_99 145 (.push .op0 ByteArray.empty) [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 25 (by decide)]; rfl) rfl))
      have h146 := runsTo_else
        { ops := v2FnOps_99, ip := 146, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond false :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.cond true :: .loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 26 (by decide)]; rfl) rfl
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h147_148 : RunsTo 2
          { ops := v2FnOps_99, ip := 147, codeSep := cs,
            stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 149, codeSep := cs,
            stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_toAlt hactIn (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 27 (by decide)]; rfl)
        apply rt_smallInt 1 hactIn (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 28 (by decide)]; rfl)
        exact runsTo_refl _
      have h149 := runsTo_endif
        { ops := v2FnOps_99, ip := 149, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.cond true :: .loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 29 (by decide)]; rfl) rfl
      have h150 := runsTo_else
        { ops := v2FnOps_99, ip := 150, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 30 (by decide)]; rfl) rfl
      have h151 := runsTo_skip_inactive_ctrl
        { ops := v2FnOps_99, ip := 151, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 [] [] (.cond false :: .loop 131 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one v2FnOps_99 151 (.opSmallInt 1) [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 31 (by decide)]; rfl) rfl)
      have h152 := runsTo_endif
        { ops := v2FnOps_99, ip := 152, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 32 (by decide)]; rfl) rfl
      have h153 := runsTo_until_exit
        { ops := v2FnOps_99, ip := 153, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        131 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
        (by dsimp only; rw [ops99_c3 33 (by decide)]; rfl) rfl rfl (by rw [h1_enc]; decide)
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hC h138) h139_142) h143) h144_145) h146) h147_148) h149) h150) h151) h152) h153)
    · have hd : decide (Int.ofNat buf.size < Int.ofNat (target * 32)) = false := by
        simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
      rw [hd] at hC
      exact rt_cast_cost (by decide) (runsTo_trans hC (hExitGe buf (ByteArray.mk #[0x81] :: altOut)))
  | cons c cs' ih =>
    have hc := hch c (List.Mem.head _)
    have hcs' : ∀ x ∈ cs', 32 ≤ x.size ∧ x.size ≤ 384 := fun x hx => hch x (List.Mem.tail _ hx)
    simp only [merkleRefillAux, List.cons_append]
    have hC := hCmp buf (c :: (cs' ++ ByteArray.mk #[0x81] :: altOut)) hbufSz
    by_cases hlt : buf.size < 32 * target
    · simp only [hlt, ↓reduceIte]
      have hd : decide (Int.ofNat buf.size < Int.ofNat (target * 32)) = true := by
        simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
      rw [hd] at hC
      have h138 := runsTo_if_enter
        { ops := v2FnOps_99, ip := 138, codeSep := cs,
          stack := encodeBool true :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 18 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: .loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h139_142 : RunsTo 4
          { ops := v2FnOps_99, ip := 139, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 143, codeSep := cs,
            stack := encodeBool true :: c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 19 (by decide)]; rfl)
        apply rt_size hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 20 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 21 (by decide)]; rfl)
        apply rt_gt hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 22 (by decide)]; rfl) (fitsNum_small c.size (by omega)) hf1
        have hgt1 : decide (Int.ofNat c.size > Int.ofNat 1) = true := by
          simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
        rw [hgt1]; exact runsTo_refl _
      have h143 := runsTo_if_enter
        { ops := v2FnOps_99, ip := 143, codeSep := cs,
          stack := encodeBool true :: c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactIf (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 23 (by decide)]; rfl) rfl
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 131 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hcatSz : (buf ++ c).data.size ≤ 10000 := by
        change (buf ++ c).size ≤ 10000; rw [ba_size_append'']; omega
      have h144_145 : RunsTo 2
          { ops := v2FnOps_99, ip := 144, codeSep := cs,
            stack := c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 146, codeSep := cs,
            stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactIn (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 24 (by decide)]; rfl) hcatSz
        apply rt_push .op0 ByteArray.empty hcfg hactIn (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 25 (by decide)]; rfl) (by decide) (by decide)
        exact runsTo_refl _
      have h146 := runsTo_else
        { ops := v2FnOps_99, ip := 146, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.cond true :: .loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 26 (by decide)]; rfl) rfl
      have h147_148 := runsTo_skip_inactive_ctrl
        { ops := v2FnOps_99, ip := 147, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 [] [] (.cond false :: .cond true :: .loop 131 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_add _ 147 1 1 _ _ _
          (skipCtrlRun_one v2FnOps_99 147 .opToAltStack [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 27 (by decide)]; rfl) rfl)
          (skipCtrlRun_one v2FnOps_99 148 (.opSmallInt 1) [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 28 (by decide)]; rfl) rfl))
      have h149 := runsTo_endif
        { ops := v2FnOps_99, ip := 149, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.cond true :: .loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 29 (by decide)]; rfl) rfl
      have h150 := runsTo_else
        { ops := v2FnOps_99, ip := 150, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 30 (by decide)]; rfl) rfl
      have h151 := runsTo_skip_inactive_ctrl
        { ops := v2FnOps_99, ip := 151, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 [] [] (.cond false :: .loop 131 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one v2FnOps_99 151 (.opSmallInt 1) [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 31 (by decide)]; rfl) rfl)
      have h152 := runsTo_endif
        { ops := v2FnOps_99, ip := 152, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.loop 131 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 32 (by decide)]; rfl) rfl
      have h153 := runsTo_until_continue
        { ops := v2FnOps_99, ip := 153, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        131 ctrl ByteArray.empty _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
        (by dsimp only; rw [ops99_c3 33 (by decide)]; rfl) rfl rfl rfl
      have hIter : RunsTo 22
          { ops := v2FnOps_99, ip := 132, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 132, codeSep := cs,
            stack := (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .loop 131 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hC h138) h139_142) h143) h144_145) h146) h147_148) h149) h150) h151) h152) h153)
      have hrec := ih (buf ++ c) hcatSz hcs'
      exact runsTo_trans hIter hrec
    · simp only [hlt, ↓reduceIte]
      have hd : decide (Int.ofNat buf.size < Int.ofNat (target * 32)) = false := by
        simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
      rw [hd] at hC
      exact rt_cast_cost (by decide) (runsTo_trans hC (hExitGe buf (c :: (cs' ++ ByteArray.mk #[0x81] :: altOut))))

/-! ### `fn 99` Pending Stack, Loop 5 (Inner Heap Climb), Loop 4 (Climb/Merge), Main Loop & Final Cert -/

private def pendStack (height : Nat) (root32 : ByteArray) (rest : List ByteArray) :
    List (Nat × ByteArray) → List ByteArray
  | [] => encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest
  | (l, h) :: pend' => encodeScriptNum (Int.ofNat l) :: h :: pendStack height root32 rest pend'

private theorem fitsNum_neg1 : FitsNum (-1) := fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)

private theorem fn99_climb_inner_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sibs cur : ByteArray) (nodeIdx : Nat) (tailStk alt : List ByteArray)
    (hnodeGe2 : 2 ≤ nodeIdx) (hnodeLt : nodeIdx < 2 ^ 30)
    (hsibsGe32 : 32 ≤ sibs.size) (hcurSz : cur.size = 32) :
    let sib := sibs.extract 0 32
    let sibRem := sibs.extract 32 sibs.size
    let cur' := WhirD13Spec.merkleParent nodeIdx cur sib
    let s1 : VmState := {
      ops := v2FnOps_99, ip := 199, codeSep := cs,
      stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: tailStk,
      altStack := alt, controlStack := .loop 198 false :: ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    RunsTo 22 s1
      (if nodeIdx / 2 = 1 then
        { s1 with ip := 221, controlStack := ctrl, stack := sibRem :: encodeScriptNum 1 :: cur' :: tailStk }
      else
        { s1 with ip := 199, stack := sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk }) := by
  intro sib sibRem cur' s1
  have hactL : executionIsActive (.loop 198 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hsibSz : sib.size = 32 := by dsimp [sib]; rw [ba_size_extract sibs 0 32 (by decide)]; omega
  have hfn := fitsNum_small nodeIdx (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfn2 := fitsNum_small (nodeIdx / 2) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfsub := fitsNum_small (nodeIdx / 2 - 1) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hf32 := fitsNum_small 32 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf1 := fitsNum_small 1 (by decide)
  -- 199..207 (9 ops): 32, SPLIT, 3, ROLL, ROT, 3, PICK, 2, MOD
  have hPre : RunsTo 9 s1
      { s1 with
        ip := 208,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 39 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_32]
    apply rt_split hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 0 (by decide)]; rfl) hf32 hsibsGe32
    apply rt_smallInt 3 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 1 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 2 (by decide)]; rfl) hf3 rfl
    apply rt_rot hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 3 (by decide)]; rfl)
    apply rt_smallInt 3 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 4 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 5 (by decide)]; rfl) hf3 rfl
    apply rt_smallInt 2 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 6 (by decide)]; rfl)
    apply rt_mod hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 7 (by decide)]; rfl) hfn hf2 (by decide)
      (by rw [tmod_nat_eq]; exact fitsNum_small (nodeIdx % 2) (by omega))
    rw [tmod_nat_eq]; exact runsTo_refl _
  -- 208..212 (5 ops): IF, SWAP, ENDIF, CAT, SHA256
  have hHash : RunsTo 5
      { s1 with
        ip := 208,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      { s1 with ip := 213, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
    have h208 := runsTo_if_enter
      { s1 with
        ip := 208,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      (encodeScriptNum (Int.ofNat (nodeIdx % 2))) _ rfl hactL
      (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 8 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at h208
    by_cases hodd : nodeIdx % 2 = 1
    · have hd : decide (nodeIdx % 2 ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd] at h208
      have hactIf : executionIsActive (.cond true :: .loop 198 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h209 : RunsTo 1
          { s1 with
            ip := 209,
            stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
            controlStack := .cond true :: .loop 198 false :: ctrl }
          { s1 with
            ip := 210,
            stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
            controlStack := .cond true :: .loop 198 false :: ctrl } :=
        step1_swap _ _ _ _ rfl hactIf (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 9 (by decide)]; rfl) rfl
      have h210 := runsTo_endif
        { s1 with
          ip := 210,
          stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond true :: .loop 198 false :: ctrl }
        true (.loop 198 false :: ctrl) rfl (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 10 (by decide)]; rfl) rfl
      have hcur' : cur' = Sha256.sha256 (sib ++ cur) := by
        dsimp only [cur', WhirD13Spec.merkleParent]
        rw [show (nodeIdx % 2 == 0) = false from by rw [hodd]; rfl]; rfl
      have hcatSz : (sib ++ cur).data.size ≤ 10000 := by change (sib ++ cur).size ≤ 10000; rw [ba_size_append'', hsibSz, hcurSz]; decide
      have h211_212 : RunsTo 2
          { s1 with ip := 211, stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
          { s1 with ip := 213, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
        rw [hcur']
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 11 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 12 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h208 h209) h210) h211_212)
    · have heven : nodeIdx % 2 = 0 := by omega
      have hd : decide (nodeIdx % 2 ≠ 0) = false := by rw [heven]; decide
      rw [hd] at h208
      have h209 := runsTo_skip_inactive_ctrl
        { s1 with
          ip := 209,
          stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond false :: .loop 198 false :: ctrl }
        1 [] [] (.cond false :: .loop 198 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one v2FnOps_99 209 .opSwap [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 9 (by decide)]; rfl) rfl)
      have h210 := runsTo_endif
        { s1 with
          ip := 210,
          stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond false :: .loop 198 false :: ctrl }
        false (.loop 198 false :: ctrl) rfl (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 10 (by decide)]; rfl) rfl
      have hcur' : cur' = Sha256.sha256 (cur ++ sib) := by
        dsimp only [cur', WhirD13Spec.merkleParent]
        rw [show (nodeIdx % 2 == 0) = true from by rw [heven]; rfl]; rfl
      have hcatSz : (cur ++ sib).data.size ≤ 10000 := by change (cur ++ sib).size ≤ 10000; rw [ba_size_append'', hsibSz, hcurSz]; decide
      have h211_212 : RunsTo 2
          { s1 with ip := 211, stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
          { s1 with ip := 213, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
        rw [hcur']
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 11 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 12 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h208 h209) h210) h211_212)
  -- 213..219 (7 ops): ROT, 1, RSHIFTNUM, ROT, OVER, 1SUB, NOT
  have hPost : RunsTo 7
      { s1 with ip := 213, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      { s1 with
        ip := 220,
        stack := encodeBool ((nodeIdx / 2 - 1) == 0) :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_rot hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 13 (by decide)]; rfl)
    apply rt_smallInt 1 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 14 (by decide)]; rfl)
    apply rt_rshift hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 15 (by decide)]; rfl) hfn hf1 (Int.natCast_nonneg _)
      (by rw [fdiv_nat_eq]; exact hfn2)
    rw [fdiv_nat_eq]
    apply rt_rot hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 16 (by decide)]; rfl)
    apply rt_over hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 17 (by decide)]; rfl)
    have hsubEq : Int.ofNat (nodeIdx / 2) - 1 = Int.ofNat (nodeIdx / 2 - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    apply rt_1sub hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 18 (by decide)]; rfl) hfn2 (by rw [hsubEq]; exact hfsub)
    rw [hsubEq]
    apply rt_not hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 19 (by decide)]; rfl) hfsub
    rw [encodeNotInt_nat']; exact runsTo_refl _
  have hBody := runsTo_trans (runsTo_trans hPre hHash) hPost
  by_cases hdone : nodeIdx / 2 = 1
  · simp only [hdone, ↓reduceIte]
    have hbeq : ((nodeIdx / 2 - 1) == 0) = true := by rw [hdone]; rfl
    rw [hbeq, hdone] at hBody
    have h220 := runsTo_until_exit
      { s1 with ip := 220, stack := encodeBool true :: sibRem :: encodeScriptNum 1 :: cur' :: tailStk }
      198 ctrl (encodeBool true) _ rfl hact
      (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 20 (by decide)]; rfl) rfl rfl (by decide)
    exact rt_cast_cost (by decide) (runsTo_trans hBody h220)
  · simp only [hdone, ↓reduceIte]
    have hbeq : ((nodeIdx / 2 - 1) == 0) = false := by simp [BEq.beq]; omega
    rw [hbeq] at hBody
    have h220 := runsTo_until_continue
      { s1 with ip := 220, stack := encodeBool false :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk }
      198 ctrl (encodeBool false) _ rfl hact
      (by dsimp only [s1]; rw [v2FnOps_99_size]; omega) (by dsimp only [s1]; rw [ops99_c5 20 (by decide)]; rfl) rfl rfl (by decide)
    exact rt_cast_cost (by decide) (runsTo_trans hBody h220)

private theorem fn99_climb_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tailStk alt : List ByteArray) :
    ∀ (d : Nat) (sibs cur : ByteArray) (nodeIdx : Nat),
      1 ≤ d → d ≤ 28 → 2 ^ d ≤ nodeIdx → nodeIdx < 2 ^ (d + 1) →
      32 * d ≤ sibs.size → cur.size = 32 →
      let (sibs', cur') := merkleHeapClimb d sibs nodeIdx cur
      RunsTo (22 * d)
        { ops := v2FnOps_99, ip := 199, codeSep := cs,
          stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: tailStk,
          altStack := alt, controlStack := .loop 198 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 221, codeSep := cs,
          stack := sibs' :: encodeScriptNum 1 :: cur' :: tailStk,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro d; induction d with
  | zero => intro _ _ _ h1; omega
  | succ k ih =>
    intro sibs cur nodeIdx _ hle hge hlt hsibs hcur
    have hnodeGe2 : 2 ≤ nodeIdx := by
      have : 2 ≤ 2 ^ (k + 1) := by
        have := Nat.one_le_pow k 2 (by decide)
        rw [Nat.pow_succ]; omega
      omega
    have hnodeLt30 : nodeIdx < 2 ^ 30 := by
      have : 2 ^ (k + 1 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hstep := fn99_climb_inner_step tx idx cfg hcfg fn cs ctrl hact sibs cur nodeIdx tailStk alt
      hnodeGe2 hnodeLt30 (by omega) hcur
    dsimp only at hstep
    cases k with
    | zero =>
      have hdiv1 : nodeIdx / 2 = 1 := by simp at hge hlt; omega
      simp only [hdiv1, ↓reduceIte] at hstep
      simpa [merkleHeapClimb] using hstep
    | succ m =>
      have hdivGe : 2 ^ (m + 1) ≤ nodeIdx / 2 := by
        have : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := Nat.pow_succ _ _
        omega
      have hdivLt : nodeIdx / 2 < 2 ^ (m + 2) := by
        have : 2 ^ (m + 1 + 1 + 1) = 2 ^ (m + 2) * 2 := by rw [show m + 1 + 1 + 1 = (m + 2) + 1 by omega, Nat.pow_succ]
        omega
      have hdivNe1 : nodeIdx / 2 ≠ 1 := by
        have : 2 ≤ 2 ^ (m + 1) := by
          have := Nat.one_le_pow m 2 (by decide)
          rw [Nat.pow_succ]; omega
        omega
      simp only [hdivNe1, ↓reduceIte] at hstep
      have hremSz : (sibs.extract 32 sibs.size).size = sibs.size - 32 := by rw [ba_size_extract sibs 32 sibs.size (by omega)]; omega
      have hcur'Sz : (WhirD13Spec.merkleParent nodeIdx cur (sibs.extract 0 32)).size = 32 := by
        unfold WhirD13Spec.merkleParent; split <;> exact sha256_size _
      have hrec := ih (sibs.extract 32 sibs.size) (WhirD13Spec.merkleParent nodeIdx cur (sibs.extract 0 32))
        (nodeIdx / 2) (by omega) (by omega) hdivGe hdivLt (by omega) hcur'Sz
      simp only [merkleHeapClimb]
      exact rt_cast_cost (by omega) (runsTo_trans hstep hrec)

private theorem fn99_climb_d_pos (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (d curIdx lvl target height : Nat) (cur sibs tailBlob : ByteArray)
    (pendStk alt : List ByteArray)
    (hd1 : 1 ≤ d) (hd28 : d ≤ 28) (hlvl : lvl + d ≤ 28) (hidx : curIdx < 2 ^ 28)
    (hsibs : 32 * d ≤ sibs.size) (hcur : cur.size = 32) :
    let (sibs1, cur1) := merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur
    RunsTo (32 + 22 * d)
      { ops := v2FnOps_99, ip := 173, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat lvl) :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 227, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) ::
                 encodeScriptNum (Int.ofNat (lvl + d)) :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
  have hfD := fitsNum_small d (by omega); have hfL := fitsNum_small lvl (by omega)
  have hfLD := fitsNum_small (d + lvl) (by omega)
  have hfIdx := fitsNum_small curIdx (by have : 2 ^ 28 = 268435456 := rfl; omega)
  have hfIdxD := fitsNum_small (curIdx / 2 ^ d) (by
    have := Nat.div_le_self curIdx (2 ^ d); have : 2 ^ 28 = 268435456 := rfl; omega)
  have h2dPos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have h2dLe : 2 ^ d ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hd28
  have hf2d := fitsNum_small (2 ^ d) (by have : 2 ^ 28 = 268435456 := rfl; omega)
  have hfMod := fitsNum_small (curIdx % 2 ^ d) (by
    have := Nat.mod_lt curIdx h2dPos; have : 2 ^ 28 = 268435456 := rfl; omega)
  have hfNode := fitsNum_small (2 ^ d + curIdx % 2 ^ d) (by
    have := Nat.mod_lt curIdx h2dPos; have : 2 ^ 28 = 268435456 := rfl; omega)
  have hf1 := fitsNum_small 1 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  -- 173..184 (12 ops)
  have h173_184 : RunsTo 12
      { ops := v2FnOps_99, ip := 173, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat lvl) :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 185, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) ::
                 encodeScriptNum (Int.ofNat (lvl + d)) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 13 (by decide)]; rfl)
    apply rt_smallInt 5 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 14 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 15 (by decide)]; rfl) hf5 rfl
    apply rt_add hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 16 (by decide)]; rfl) hfD hfL (by rw [ofNat_add_eq]; exact hfLD)
    rw [ofNat_add_eq, Nat.add_comm d lvl]
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 17 (by decide)]; rfl)
    apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 18 (by decide)]; rfl)
    apply rt_smallInt 5 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 19 (by decide)]; rfl)
    apply rt_pick hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 20 (by decide)]; rfl) hf5 rfl
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 21 (by decide)]; rfl)
    apply rt_rshift hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 22 (by decide)]; rfl) hfIdx hfD (Int.natCast_nonneg _)
      (by rw [fdiv_nat_eq]; exact hfIdxD)
    rw [fdiv_nat_eq]
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 23 (by decide)]; rfl)
    apply rt_smallInt 1 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 24 (by decide)]; rfl)
    exact runsTo_refl _
  -- 185..198 (14 ops): SWAP, LSHIFTNUM, DUP, 6, ROLL, SWAP, MOD, ADD, 3, ROLL, SWAP, 4, ROLL, BEGIN
  have h185_198 : RunsTo 14
      { ops := v2FnOps_99, ip := 185, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) ::
                 encodeScriptNum (Int.ofNat (lvl + d)) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 199, codeSep := cs,
        stack := sibs :: encodeScriptNum (Int.ofNat (2 ^ d + curIdx % 2 ^ d)) :: cur ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .loop 198 false :: .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) (by decide)
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 25 (by decide)]; rfl)
    have h1mul : Int.ofNat 1 * Int.ofNat (2 ^ d) = Int.ofNat (2 ^ d) := by
      simp only [Int.ofNat_eq_natCast]; omega
    apply rt_lshift hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 26 (by decide)]; rfl) hf1 hfD (by omega)
      (by rw [h1mul]; exact hf2d)
    rw [h1mul]
    apply rt_dup hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 27 (by decide)]; rfl)
    apply rt_smallInt 6 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 28 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 29 (by decide)]; rfl) hf6 rfl
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 30 (by decide)]; rfl)
    apply rt_mod hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 31 (by decide)]; rfl) hfIdx hf2d
      (by simp only [Int.ofNat_eq_natCast]; omega) (by rw [tmod_nat_eq]; exact hfMod)
    rw [tmod_nat_eq]
    apply rt_add hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 32 (by decide)]; rfl) hf2d hfMod
      (by rw [ofNat_add_eq]; exact hfNode)
    rw [ofNat_add_eq]
    apply rt_smallInt 3 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 33 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 34 (by decide)]; rfl) hf3 rfl
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 35 (by decide)]; rfl)
    apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 36 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 37 (by decide)]; rfl) hf4 rfl
    exact runsTo_begin _ rfl hactIf (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c4 38 (by decide)]; rfl)
  -- 199..220: inner climb loop (22 * d steps)
  have hInner := fn99_climb_inner_loop tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf
    (encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk)
    alt d sibs cur (2 ^ d + curIdx % 2 ^ d) hd1 hd28 (by omega)
    (by have := Nat.mod_lt curIdx h2dPos; rw [Nat.pow_succ]; omega) hsibs hcur
  -- 221..226 (6 ops): SWAP, DROP, SWAP, ELSE, skip(DROP), ENDIF
  let res := merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur
  have h221_223 : RunsTo 3
      { ops := v2FnOps_99, ip := 221, codeSep := cs,
        stack := res.1 :: encodeScriptNum 1 :: res.2 ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 224, codeSep := cs,
        stack := res.2 :: res.1 ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 21 (by decide)]; rfl)
    apply rt_drop hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 22 (by decide)]; rfl)
    apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 23 (by decide)]; rfl)
    exact runsTo_refl _
  have h224 := runsTo_else
    { ops := v2FnOps_99, ip := 224, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 24 (by decide)]; rfl) rfl
  have h225 := runsTo_skip_inactive_ctrl
    { ops := v2FnOps_99, ip := 225, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    1 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl
    (skipCtrlRun_one v2FnOps_99 225 .opDrop [] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 25 (by decide)]; rfl) rfl)
  have h226 := runsTo_endif
    { ops := v2FnOps_99, ip := 226, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 26 (by decide)]; rfl) rfl
  exact rt_cast_cost (by omega)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h173_184 h185_198) hInner) h221_223) h224) h225) h226)

private def topPendLvlOf (height : Nat) : List (Nat × ByteArray) → Nat
  | [] => height + 1
  | (l, _) :: _ => l

private theorem fn99_merge_check (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (cur1 sibs1 tailBlob root32 : ByteArray) (idx1 lvl1 target height : Nat)
    (pend : List (Nat × ByteArray)) (rest alt : List ByteArray)
    (hcur1 : cur1.size = 32) (hidx1 : idx1 < 2 ^ 28) (hlvlH : lvl1 ≤ height) (hH : height ≤ 28)
    (hpend : ∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32) :
    RunsTo 26
      { ops := v2FnOps_99, ip := 227, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if lvl1 = topPendLvlOf height pend then
        match (generalizing := false) pend with
        | [] => { ops := v2FnOps_99, ip := 253, codeSep := cs,
                  stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pend,
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        | (_, pHash) :: pend' =>
          { ops := v2FnOps_99, ip := 253, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                     encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                     tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      else
        { ops := v2FnOps_99, ip := 253, codeSep := cs,
          stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                   encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest pend,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  let topPendLvl := topPendLvlOf height pend
  change RunsTo 26 _ (if lvl1 = topPendLvl then _ else _)
  have hf3 := fitsNum_small 3 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf1 := fitsNum_small 1 (by decide)
  have hfL := fitsNum_small lvl1 (by omega); have hfL1 := fitsNum_small (lvl1 + 1) (by omega)
  have hfIdx := fitsNum_small idx1 (by have : 2 ^ 28 = 268435456 := rfl; omega)
  have hfIdx2 := fitsNum_small (idx1 / 2) (by have : 2 ^ 28 = 268435456 := rfl; omega)
  have htopFit : FitsNum (Int.ofNat topPendLvl) := by
    cases pend with
    | nil => exact fitsNum_small (height + 1) (by omega)
    | cons pe _ => exact fitsNum_small pe.1 (by have := (hpend pe (List.Mem.head _)).1; omega)
  have hpendHead : ∃ tailP, pendStack height root32 rest pend = encodeScriptNum (Int.ofNat topPendLvl) :: tailP := by
    cases pend with
    | nil => exact ⟨root32 :: rest, rfl⟩
    | cons pe pend' => exact ⟨pe.2 :: pendStack height root32 rest pend', rfl⟩
  have h227_231 : RunsTo 5
      { ops := v2FnOps_99, ip := 227, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 232, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat lvl1 = Int.ofNat topPendLvl)) ::
                 cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hpendHead with ⟨tailP, hpeq⟩
    rw [hpeq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 27 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 28 (by decide)]; rfl) hf3 rfl
    apply rt_smallInt 8 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 29 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 30 (by decide)]; rfl) hf8 rfl
    apply rt_numEq hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 31 (by decide)]; rfl) hfL htopFit
    exact runsTo_refl _
  by_cases hm : lvl1 = topPendLvl
  · simp only [hm, ↓reduceIte]
    cases pend with
    | nil =>
      dsimp only [topPendLvl, topPendLvlOf] at hm; omega
    | cons pe pend' =>
      rcases pe with ⟨pLvl, pHash⟩
      have hpSz : pHash.size = 32 := (hpend (pLvl, pHash) (List.Mem.head _)).2
      have hd : decide (Int.ofNat lvl1 = Int.ofNat topPendLvl) = true := by simp [hm]
      rw [hd] at h227_231
      have h232 := runsTo_if_enter
        { ops := v2FnOps_99, ip := 232, codeSep := cs,
          stack := encodeBool true :: cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                   encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest ((pLvl, pHash) :: pend'),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 32 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hcatSz : (pHash ++ cur1).data.size ≤ 10000 := by change (pHash ++ cur1).size ≤ 10000; rw [ba_size_append'', hpSz, hcur1]; decide
      have h233_240 : RunsTo 8
          { ops := v2FnOps_99, ip := 233, codeSep := cs,
            stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     encodeScriptNum (Int.ofNat pLvl) :: pHash :: pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 241, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
        apply rt_smallInt 7 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 33 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 34 (by decide)]; rfl) hf7 rfl
        apply rt_drop hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 35 (by decide)]; rfl)
        apply rt_smallInt 7 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 36 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 37 (by decide)]; rfl) hf7 rfl
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 38 (by decide)]; rfl)
        apply rt_cat hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 39 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 0 (by decide)]; rfl)
        exact runsTo_refl _
      have h241_251 : RunsTo 11
          { ops := v2FnOps_99, ip := 241, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 252, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                     encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                     tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
        apply rt_rot hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 1 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 2 (by decide)]; rfl)
        apply rt_rshift hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 3 (by decide)]; rfl) hfIdx hf1 (Int.natCast_nonneg _)
          (by rw [fdiv_nat_eq]; exact hfIdx2)
        rw [fdiv_nat_eq]
        apply rt_smallInt 3 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 4 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 5 (by decide)]; rfl) hf3 rfl
        apply rt_1add hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 6 (by decide)]; rfl) hfL
          (by rw [ofNat_add1_eq]; exact hfL1)
        rw [ofNat_add1_eq]
        apply rt_swap hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 7 (by decide)]; rfl)
        apply rt_smallInt 3 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 8 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 9 (by decide)]; rfl) hf3 rfl
        apply rt_smallInt 3 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 10 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 11 (by decide)]; rfl) hf3 rfl
        exact runsTo_refl _
      have h252 := runsTo_endif
        { ops := v2FnOps_99, ip := 252, codeSep := cs,
          stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                   encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                   tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 12 (by decide)]; rfl) rfl
      dsimp only; rw [← hm]
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h227_231 h232) h233_240) h241_251) h252)
  · simp only [hm, ↓reduceIte]
    have hd : decide (Int.ofNat lvl1 = Int.ofNat topPendLvl) = false := by
      simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
    rw [hd] at h227_231
    have h232 := runsTo_if_enter
      { ops := v2FnOps_99, ip := 232, codeSep := cs,
        stack := encodeBool false :: cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 32 (by decide)]; rfl) rfl
    have hskip233_251 : skipCtrlRun v2FnOps_99 233 19 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 33 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 34 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 35 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 36 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 37 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 38 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 39 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 0 (by decide)]; rfl⟩
      | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 1 (by decide)]; rfl⟩
      | 9 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 2 (by decide)]; rfl⟩
      | 10 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 3 (by decide)]; rfl⟩
      | 11 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 4 (by decide)]; rfl⟩
      | 12 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 5 (by decide)]; rfl⟩
      | 13 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 6 (by decide)]; rfl⟩
      | 14 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 7 (by decide)]; rfl⟩
      | 15 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 8 (by decide)]; rfl⟩
      | 16 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 9 (by decide)]; rfl⟩
      | 17 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 10 (by decide)]; rfl⟩
      | 18 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 11 (by decide)]; rfl⟩
      | _ + 19 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 233, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      19 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip233_251
    have h252 := runsTo_endif
      { ops := v2FnOps_99, ip := 252, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 12 (by decide)]; rfl) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h227_231 h232) hSkip) h252)

private theorem skip99_173_223 : skipCtrlRun v2FnOps_99 173 51 [] = some [] := by
  have h173_197 : skipCtrlRun v2FnOps_99 173 25 [] = some [] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 13 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 14 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 15 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 16 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 17 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 18 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 19 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 20 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 21 (by decide)]; rfl⟩
    | 9 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 22 (by decide)]; rfl⟩
    | 10 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 23 (by decide)]; rfl⟩
    | 11 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 24 (by decide)]; rfl⟩
    | 12 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 25 (by decide)]; rfl⟩
    | 13 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 26 (by decide)]; rfl⟩
    | 14 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 27 (by decide)]; rfl⟩
    | 15 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 28 (by decide)]; rfl⟩
    | 16 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 29 (by decide)]; rfl⟩
    | 17 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 30 (by decide)]; rfl⟩
    | 18 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 31 (by decide)]; rfl⟩
    | 19 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 32 (by decide)]; rfl⟩
    | 20 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 33 (by decide)]; rfl⟩
    | 21 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 34 (by decide)]; rfl⟩
    | 22 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 35 (by decide)]; rfl⟩
    | 23 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 36 (by decide)]; rfl⟩
    | 24 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 37 (by decide)]; rfl⟩
    | _ + 25 => omega
  have h198 := skipCtrlRun_one v2FnOps_99 198 .opBegin [] [.loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 38 (by decide)]; rfl) rfl
  have h199_207 : skipCtrlRun v2FnOps_99 199 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 39 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 0 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 1 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 2 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 3 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 4 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 5 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 6 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 7 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h208 := skipCtrlRun_one v2FnOps_99 208 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 8 (by decide)]; rfl) rfl
  have h209 := skipCtrlRun_one v2FnOps_99 209 .opSwap [.cond false, .loop 0 true] [.cond false, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 9 (by decide)]; rfl) rfl
  have h210 := skipCtrlRun_one v2FnOps_99 210 .opEndIf [.cond false, .loop 0 true] [.loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 10 (by decide)]; rfl) rfl
  have h211_219 : skipCtrlRun v2FnOps_99 211 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 11 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 12 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 13 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 14 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 15 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 16 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 17 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 18 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 19 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h220 := skipCtrlRun_one v2FnOps_99 220 .opUntil [.loop 0 true] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 20 (by decide)]; rfl) rfl
  have h221_223 : skipCtrlRun v2FnOps_99 221 3 [] = some [] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 21 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 22 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 23 (by decide)]; rfl⟩
    | _ + 3 => omega
  exact skipCtrlRun_add _ 173 25 26 _ _ _ h173_197 (skipCtrlRun_add _ 198 1 25 _ _ _ h198
    (skipCtrlRun_add _ 199 9 16 _ _ _ h199_207 (skipCtrlRun_add _ 208 1 15 _ _ _ h208
      (skipCtrlRun_add _ 209 1 14 _ _ _ h209 (skipCtrlRun_add _ 210 1 13 _ _ _ h210
        (skipCtrlRun_add _ 211 9 4 _ _ _ h211_219 (skipCtrlRun_add _ 220 1 3 _ _ _ h220 h221_223)))))))

private theorem skipCtrlRun_lift (ops : Array Opcode) (ip len : Nat) (s0 s1 tail : List ControlEntry)
    (h : skipCtrlRun ops ip len s0 = some s1) :
    skipCtrlRun ops ip len (s0 ++ tail) = some (s1 ++ tail) := by
  induction len generalizing ip s0 with
  | zero => simp only [skipCtrlRun, Option.some.injEq] at h ⊢; subst h; rfl
  | succ k ih =>
    simp only [skipCtrlRun] at h ⊢
    cases hget : ops[ip]? with
    | none => simp only [hget] at h; cases h
    | some op =>
      simp only [hget] at h ⊢
      cases hst : skipCtrlStep op s0 with
      | none => rw [hst] at h; cases h
      | some sm =>
        rw [hst] at h
        have hst' : skipCtrlStep op (s0 ++ tail) = some (sm ++ tail) := by
          cases op with
          | opElse =>
            simp only [skipCtrlStep] at hst ⊢
            cases s0 with
            | nil => cases hst
            | cons e r =>
              cases e with
              | cond b => simp only [Option.some.injEq] at hst; subst hst; rfl
              | _ => cases hst
          | opEndIf =>
            simp only [skipCtrlStep] at hst ⊢
            cases s0 with
            | nil => cases hst
            | cons e r =>
              cases e with
              | cond b => simp only [Option.some.injEq] at hst; subst hst; rfl
              | _ => cases hst
          | opUntil =>
            simp only [skipCtrlStep] at hst ⊢
            cases s0 with
            | nil => cases hst
            | cons e r =>
              cases e with
              | loop s inact =>
                cases inact with
                | false => cases hst
                | true => simp only [Option.some.injEq] at hst; subst hst; rfl
              | _ => cases hst
          | opIf | opNotIf | opBegin =>
            simp only [skipCtrlStep, Option.some.injEq] at hst ⊢; subst hst; rfl
          | _ =>
            simp only [skipCtrlStep, Option.some.injEq] at hst ⊢; subst hst; rfl
        rw [hst']; exact ih (ip + 1) sm h

private theorem skip99_162_258 : skipCtrlRun v2FnOps_99 162 97 [] = some [] := by
  have h162 := skipCtrlRun_one v2FnOps_99 162 .opBegin [] [.loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 2 (by decide)]; rfl) rfl
  have h163_171 : skipCtrlRun v2FnOps_99 163 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 3 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 4 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 5 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 6 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 7 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 8 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 9 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 10 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c4 11 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h172 := skipCtrlRun_one v2FnOps_99 172 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 12 (by decide)]; rfl) rfl
  have h173_223 := skipCtrlRun_lift v2FnOps_99 173 51 [] [] [.cond false, .loop 0 true] skip99_173_223
  have h224 := skipCtrlRun_one v2FnOps_99 224 .opElse [.cond false, .loop 0 true] [.cond true, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 24 (by decide)]; rfl) rfl
  have h225 := skipCtrlRun_one v2FnOps_99 225 .opDrop [.cond true, .loop 0 true] [.cond true, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 25 (by decide)]; rfl) rfl
  have h226 := skipCtrlRun_one v2FnOps_99 226 .opEndIf [.cond true, .loop 0 true] [.loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 26 (by decide)]; rfl) rfl
  have h227_231 : skipCtrlRun v2FnOps_99 227 5 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 27 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 28 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 29 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 30 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 31 (by decide)]; rfl⟩
    | _ + 5 => omega
  have h232 := skipCtrlRun_one v2FnOps_99 232 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c5 32 (by decide)]; rfl) rfl
  have h233_251 : skipCtrlRun v2FnOps_99 233 19 [.cond false, .loop 0 true] = some [.cond false, .loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 33 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 34 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 35 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 36 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 37 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 38 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c5 39 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 0 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 1 (by decide)]; rfl⟩
    | 9 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 2 (by decide)]; rfl⟩
    | 10 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 3 (by decide)]; rfl⟩
    | 11 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 4 (by decide)]; rfl⟩
    | 12 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 5 (by decide)]; rfl⟩
    | 13 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 6 (by decide)]; rfl⟩
    | 14 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 7 (by decide)]; rfl⟩
    | 15 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 8 (by decide)]; rfl⟩
    | 16 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 9 (by decide)]; rfl⟩
    | 17 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 10 (by decide)]; rfl⟩
    | 18 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 11 (by decide)]; rfl⟩
    | _ + 19 => omega
  have h252 := skipCtrlRun_one v2FnOps_99 252 .opEndIf [.cond false, .loop 0 true] [.loop 0 true] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 12 (by decide)]; rfl) rfl
  have h253_257 : skipCtrlRun v2FnOps_99 253 5 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 13 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 14 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 15 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 16 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 17 (by decide)]; rfl⟩
    | _ + 5 => omega
  have h258 := skipCtrlRun_one v2FnOps_99 258 .opUntil [.loop 0 true] [] (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 18 (by decide)]; rfl) rfl
  exact skipCtrlRun_add _ 162 1 96 _ _ _ h162 (skipCtrlRun_add _ 163 9 87 _ _ _ h163_171
    (skipCtrlRun_add _ 172 1 86 _ _ _ h172 (skipCtrlRun_add _ 173 51 35 _ _ _ h173_223
      (skipCtrlRun_add _ 224 1 34 _ _ _ h224 (skipCtrlRun_add _ 225 1 33 _ _ _ h225
        (skipCtrlRun_add _ 226 1 32 _ _ _ h226 (skipCtrlRun_add _ 227 5 27 _ _ _ h227_231
          (skipCtrlRun_add _ 232 1 26 _ _ _ h232 (skipCtrlRun_add _ 233 19 7 _ _ _ h233_251
            (skipCtrlRun_add _ 252 1 6 _ _ _ h252 (skipCtrlRun_add _ 253 5 1 _ _ _ h253_257 h258)))))))))))

private theorem fn99_climb_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (target height : Nat) (tailBlob root32 : ByteArray) (rest alt : List ByteArray)
    (hH : height ≤ 28) (htH : target ≤ height) :
    ∀ (fuel : Nat) (cur sibs : ByteArray) (curIdx lvl : Nat) (pend : List (Nat × ByteArray))
      (curF sibsF : ByteArray) (pendF : List (Nat × ByteArray)) (cClimb : Nat),
      lvl < target → cur.size = 32 → curIdx < 2 ^ 28 →
      (∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32) →
      merkleClimbTo target height fuel cur sibs curIdx lvl pend = some (curF, sibsF, pendF, cClimb) →
      ∃ idxF,
        RunsTo cClimb
          { ops := v2FnOps_99, ip := 163, codeSep := cs,
            stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend,
            altStack := alt, controlStack := .loop 162 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 259, codeSep := cs,
            stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pendF,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 162 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf4 := fitsNum_small 4 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hfT := fitsNum_small target (by omega)
  intro fuel; induction fuel with
  | zero =>
    intro cur sibs curIdx lvl pend curF sibsF pendF cClimb hlt _ _ _ hres
    simp only [merkleClimbTo] at hres
    have hne : lvl ≠ target := by omega
    simp only [hne, ↓reduceIte] at hres; cases hres
  | succ f ih =>
    intro cur sibs curIdx lvl pend curF sibsF pendF cClimb hlt hcurSz hidx28 hpend hres
    simp only [merkleClimbTo] at hres
    have hne : lvl ≠ target := by omega
    have hnotGt : ¬ target < lvl := by omega
    simp only [hne, hnotGt, ↓reduceIte] at hres
    let topPendLvl := match pend with | [] => height + 1 | (l, _) :: _ => l
    let stop := min target topPendLvl
    change (if stop < lvl then none else _) = some _ at hres
    by_cases hst : stop < lvl
    · simp only [hst, ↓reduceIte] at hres; cases hres
    · simp only [hst, ↓reduceIte] at hres
      let d := stop - lvl
      change (if sibs.size < 32 * d then none else _) = some _ at hres
      by_cases hsibLt : sibs.size < 32 * d
      · simp only [hsibLt, ↓reduceIte] at hres; cases hres
      · simp only [hsibLt, ↓reduceIte] at hres
        have htopFit : FitsNum (Int.ofNat topPendLvl) := by
          cases pend with
          | nil => exact fitsNum_small (height + 1) (by omega)
          | cons pe _ => exact fitsNum_small pe.1 (by have := (hpend pe (List.Mem.head _)).1; omega)
        have hpendHead : ∃ tailP, pendStack height root32 rest pend = encodeScriptNum (Int.ofNat topPendLvl) :: tailP := by
          cases pend with
          | nil => exact ⟨root32 :: rest, rfl⟩
          | cons pe pend' => exact ⟨pe.2 :: pendStack height root32 rest pend', rfl⟩
        have hminEq : (if Int.ofNat target < Int.ofNat topPendLvl then Int.ofNat target else Int.ofNat topPendLvl) = Int.ofNat stop := by
          dsimp only [stop]
          by_cases hcmp : target < topPendLvl
          · have h1 : Int.ofNat target < Int.ofNat topPendLvl := by simp only [Int.ofNat_eq_natCast]; omega
            simp only [h1, ↓reduceIte]; congr 1; omega
          · have h1 : ¬ Int.ofNat target < Int.ofNat topPendLvl := by simp only [Int.ofNat_eq_natCast]; omega
            simp only [h1, ↓reduceIte]; congr 1; omega
        have hsubEq : Int.ofNat stop - Int.ofNat lvl = Int.ofNat d := by
          dsimp only [d]; simp only [Int.ofNat_eq_natCast]; omega
        have hfStop := fitsNum_small stop (by dsimp [stop]; omega)
        have hfL := fitsNum_small lvl (by omega)
        have hfD := fitsNum_small d (by dsimp [d, stop]; omega)
        -- 163..172 (10 ops): 4, PICK, 8, PICK, MIN, 4, PICK, SUB, DUP, IF
        have h163_171 : RunsTo 9
            { ops := v2FnOps_99, ip := 163, codeSep := cs,
              stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := v2FnOps_99, ip := 172, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat d) ::
                       cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          rcases hpendHead with ⟨tailP, hpeq⟩
          rw [hpeq]
          apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
          apply rt_smallInt 4 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 3 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 4 (by decide)]; rfl) hf4 rfl
          apply rt_smallInt 8 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 5 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 6 (by decide)]; rfl) hf8 rfl
          apply rt_min hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 7 (by decide)]; rfl) hfT htopFit
          rw [hminEq]
          apply rt_smallInt 4 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 8 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 9 (by decide)]; rfl) hf4 rfl
          apply rt_sub hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 10 (by decide)]; rfl) hfStop hfL (by rw [hsubEq]; exact hfD)
          rw [hsubEq]
          apply rt_dup hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 11 (by decide)]; rfl)
          exact runsTo_refl _
        have h172 := runsTo_if_enter
          { ops := v2FnOps_99, ip := 172, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat d) ::
                     cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend,
            altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          (encodeScriptNum (Int.ofNat d)) _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c4 12 (by decide)]; rfl) rfl
        rw [toBool_encodeScriptNum_nat] at h172
        let pair1 := if d = 0 then (sibs, cur) else merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur
        let sibs1 := pair1.1; let cur1 := pair1.2
        let idx1 := curIdx / 2 ^ d
        let stepBase := if d = 0 then 96 else 74 + 22 * d
        have hcur1Sz : cur1.size = 32 := by
          dsimp only [cur1, pair1]
          by_cases hd0 : d = 0
          · simp [hd0, hcurSz]
          · simp only [hd0, ↓reduceIte]
            exact (merkleHeapClimb_props d sibs ByteArray.empty (2 ^ d + curIdx % 2 ^ d) cur (by omega) hcurSz).2.2
        have hidx1_28 : idx1 < 2 ^ 28 := by
          have := Nat.div_le_self curIdx (2 ^ d); omega
        have hClimbPhase : RunsTo (if d = 0 then 64 else 42 + 22 * d)
            { ops := v2FnOps_99, ip := 163, codeSep := cs,
              stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := v2FnOps_99, ip := 227, codeSep := cs,
              stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat stop) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          by_cases hd0 : d = 0
          · simp only [hd0, ↓reduceIte]
            have hstopEq : stop = lvl := by dsimp [d] at hd0; omega
            have hidx1Eq : idx1 = curIdx := by dsimp [idx1]; rw [hd0]; simp
            have hpairEq : pair1 = (sibs, cur) := by dsimp [pair1]; simp [hd0]
            have hdF : decide (d ≠ 0) = false := by rw [hd0]; decide
            rw [hdF] at h172
            have hSkip := runsTo_skip_inactive_ctrl
              { ops := v2FnOps_99, ip := 173, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond false :: .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              51 [] [] (.cond false :: .loop 162 false :: ctrl) rfl (by simp [executionIsActive]) rfl skip99_173_223
            have h224 := runsTo_else
              { ops := v2FnOps_99, ip := 224, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond false :: .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              false (.loop 162 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 24 (by decide)]; rfl) rfl
            have hactE : executionIsActive (.cond true :: .loop 162 false :: ctrl) = true := by simp [executionIsActive, hact]
            have h225 : RunsTo 1
                { ops := v2FnOps_99, ip := 225, codeSep := cs,
                  stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                  altStack := alt, controlStack := .cond true :: .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := v2FnOps_99, ip := 226, codeSep := cs,
                  stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                  altStack := alt, controlStack := .cond true :: .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
              step1_drop _ _ _ rfl hactE (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 25 (by decide)]; rfl) rfl
            have h226 := runsTo_endif
              { ops := v2FnOps_99, ip := 226, codeSep := cs,
                stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond true :: .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              true (.loop 162 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c5 26 (by decide)]; rfl) rfl
            rw [show cur1 = cur from congrArg Prod.snd hpairEq, show sibs1 = sibs from congrArg Prod.fst hpairEq, hidx1Eq, hstopEq]
            exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h163_171 h172) hSkip) h224) h225) h226)
          · simp only [hd0, ↓reduceIte]
            have hdT : decide (d ≠ 0) = true := by simp only [decide_eq_true_eq]; exact hd0
            rw [hdT] at h172
            have hld : lvl + d = stop := by dsimp [d]; omega
            have hPos := fn99_climb_d_pos tx idx cfg hcfg fn cs (.loop 162 false :: ctrl) hactL
              d curIdx lvl target height cur sibs tailBlob (pendStack height root32 rest pend) alt
              (by omega) (by dsimp [d, stop]; omega) (by rw [hld]; dsimp [stop]; omega) hidx28 (by omega) hcurSz
            have hpairEq : pair1 = merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur := by dsimp [pair1]; simp [hd0]
            rw [hld] at hPos
            rw [show cur1 = (merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur).2 from congrArg Prod.snd hpairEq,
                show sibs1 = (merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur).1 from congrArg Prod.fst hpairEq]
            exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans h163_171 h172) hPos)
        -- Merge check (ops 227..252, 26 steps)
        have hMerge := fn99_merge_check tx idx cfg hcfg fn cs (.loop 162 false :: ctrl) hactL
          cur1 sibs1 tailBlob root32 idx1 stop target height pend rest alt
          hcur1Sz hidx1_28 (by dsimp [stop]; omega) hH hpend
        -- Helper for ops 253..258 (4, PICK, 4, PICK, NUMEQUAL, UNTIL)
        have hTailLoop : ∀ (curN sibsN : ByteArray) (idxN lvlN : Nat) (pendN : List (Nat × ByteArray)) (hlvlN : lvlN ≤ 29),
            RunsTo 6
              { ops := v2FnOps_99, ip := 253, codeSep := cs,
                stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              (if lvlN = target then
                { ops := v2FnOps_99, ip := 259, codeSep := cs,
                  stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pendN,
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               else
                { ops := v2FnOps_99, ip := 163, codeSep := cs,
                  stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pendN,
                  altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
          intro curN sibsN idxN lvlN pendN hlvlN
          have hfLN := fitsNum_small lvlN (by omega)
          have h253_257 : RunsTo 5
              { ops := v2FnOps_99, ip := 253, codeSep := cs,
                stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := v2FnOps_99, ip := 258, codeSep := cs,
                stack := encodeBool (decide (Int.ofNat target = Int.ofNat lvlN)) ::
                         curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
            apply rt_smallInt 4 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 13 (by decide)]; rfl)
            apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 14 (by decide)]; rfl) hf4 rfl
            apply rt_smallInt 4 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 15 (by decide)]; rfl)
            apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 16 (by decide)]; rfl) hf4 rfl
            apply rt_numEq hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 17 (by decide)]; rfl) hfT hfLN
            exact runsTo_refl _
          by_cases hdone : lvlN = target
          · subst hdone
            simp only [↓reduceIte]
            have hd : decide (Int.ofNat lvlN = Int.ofNat lvlN) = true := by simp
            rw [hd] at h253_257
            have h258 := runsTo_until_exit
              { ops := v2FnOps_99, ip := 258, codeSep := cs,
                stack := encodeBool true :: curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat lvlN) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              162 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
              (by dsimp only; rw [ops99_c6 18 (by decide)]; rfl) rfl rfl (by decide)
            exact rt_cast_cost (by decide) (runsTo_trans h253_257 h258)
          · simp only [hdone, ↓reduceIte]
            have hd : decide (Int.ofNat target = Int.ofNat lvlN) = false := by
              simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
            rw [hd] at h253_257
            have h258 := runsTo_until_continue
              { ops := v2FnOps_99, ip := 258, codeSep := cs,
                stack := encodeBool false :: curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 162 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              162 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
              (by dsimp only; rw [ops99_c6 18 (by decide)]; rfl) rfl rfl (by decide)
            exact rt_cast_cost (by decide) (runsTo_trans h253_257 h258)
        have hstepCost : (if d = 0 then 64 else 42 + 22 * d) + 26 + 6 = stepBase := by
          dsimp only [stepBase]; split <;> omega
        have htopEq : topPendLvlOf height pend = topPendLvl := by cases pend <;> rfl
        rw [htopEq] at hMerge
        change (if stop = topPendLvl then _ else _) = some _ at hres
        by_cases hm : stop = topPendLvl
        · rw [ite_eq_left hm] at hMerge hres
          cases pend with
          | nil => cases hres
          | cons pe pend' =>
            rcases pe with ⟨pLvl, pHash⟩
            dsimp only at hMerge hres
            cases hrec : merkleClimbTo target height f (Sha256.sha256 (pHash ++ cur1)) sibs1 (idx1 / 2) (stop + 1) pend' with
            | none => rw [hrec] at hres; cases hres
            | some res =>
              rw [hrec] at hres
              rcases res with ⟨curR, sibsR, pendR, cR⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              rcases hres with ⟨rfl, rfl, rfl, rfl⟩
              have hT := hTailLoop (Sha256.sha256 (pHash ++ cur1)) sibs1 (idx1 / 2) (stop + 1) pend' (by dsimp [stop]; omega)
              have hStep := rt_cast_cost hstepCost (runsTo_trans (runsTo_trans hClimbPhase hMerge) hT)
              by_cases hdone : stop + 1 = target
              · simp only [hdone, ↓reduceIte] at hStep
                have hcR0 : curR = Sha256.sha256 (pHash ++ cur1) ∧ sibsR = sibs1 ∧ pendR = pend' ∧ cR = 0 := by
                  cases f with
                  | zero => simp [merkleClimbTo, hdone] at hrec; exact ⟨hrec.1.symm, hrec.2.1.symm, hrec.2.2.1.symm, hrec.2.2.2.symm⟩
                  | succ f' => simp [merkleClimbTo, hdone] at hrec; exact ⟨hrec.1.symm, hrec.2.1.symm, hrec.2.2.1.symm, hrec.2.2.2.symm⟩
                rcases hcR0 with ⟨rfl, rfl, rfl, rfl⟩
                exact ⟨idx1 / 2, rt_cast_cost (by change stepBase = stepBase + 0; omega) hStep⟩
              · simp only [hdone, ↓reduceIte] at hStep
                have hltNext : stop + 1 < target := by
                  rcases Nat.lt_or_ge (stop + 1) target with h1 | h2
                  · exact h1
                  · exfalso
                    have hgt : target < stop + 1 := by omega
                    cases f with
                    | zero => simp [merkleClimbTo, hdone] at hrec
                    | succ f' => simp [merkleClimbTo, hdone, hgt] at hrec
                obtain ⟨idxF, hIH⟩ := ih (Sha256.sha256 (pHash ++ cur1)) sibs1 (idx1 / 2) (stop + 1) pend'
                  curR sibsR pendR cR hltNext (sha256_size _) (by omega)
                  (fun q hq => hpend q (List.Mem.tail _ hq)) hrec
                exact ⟨idxF, runsTo_trans hStep hIH⟩
        · rw [ite_eq_right hm] at hMerge hres
          have hstopTarget : stop = target := by dsimp [stop] at hm ⊢; omega
          cases hrec : merkleClimbTo target height f cur1 sibs1 idx1 stop pend with
          | none => rw [hrec] at hres; cases hres
          | some res =>
            rw [hrec] at hres
            rcases res with ⟨curR, sibsR, pendR, cR⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            rcases hres with ⟨rfl, rfl, rfl, rfl⟩
            have hT := hTailLoop cur1 sibs1 idx1 stop pend (by dsimp [stop]; omega)
            have hStep := rt_cast_cost hstepCost (runsTo_trans (runsTo_trans hClimbPhase hMerge) hT)
            simp only [hstopTarget, ↓reduceIte] at hStep
            have hcR0 : curR = cur1 ∧ sibsR = sibs1 ∧ pendR = pend ∧ cR = 0 := by
              cases f with
              | zero => simp [merkleClimbTo, hstopTarget] at hrec; exact ⟨hrec.1.symm, hrec.2.1.symm, hrec.2.2.1.symm, hrec.2.2.2.symm⟩
              | succ f' => simp [merkleClimbTo, hstopTarget] at hrec; exact ⟨hrec.1.symm, hrec.2.1.symm, hrec.2.2.1.symm, hrec.2.2.2.symm⟩
            rcases hcR0 with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨idx1, rt_cast_cost (by change stepBase = stepBase + 0; omega) hStep⟩

private theorem fn99_climb_guard (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (leafHash sibsBuf tailBlob root32 : ByteArray) (leafIdx target height : Nat)
    (pend : List (Nat × ByteArray)) (rest alt : List ByteArray)
    (curF sibsF : ByteArray) (pendF : List (Nat × ByteArray)) (cClimb : Nat)
    (hleafSz : leafHash.size = 32) (hidx : leafIdx < 2 ^ 28) (hH : height ≤ 28) (htH : target ≤ height)
    (hpend : ∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32)
    (hres : merkleClimbTo target height target leafHash sibsBuf leafIdx 0 pend = some (curF, sibsF, pendF, cClimb)) :
    ∃ idxF,
      RunsTo (7 + (if target = 0 then 99 else 3 + cClimb))
        { ops := v2FnOps_99, ip := 154, codeSep := cs,
          stack := sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                   encodeScriptNum (Int.ofNat target) :: leafHash :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 260, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                   encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest pendF,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf4 := fitsNum_small 4 (by decide)
  have hfT := fitsNum_small target (by omega)
  have hf0 := fitsNum_small 0 (by decide)
  -- 154..160 (7 ops): 4, ROLL, 4, PICK, 4, PICK, GREATERTHAN
  have h154_160 : RunsTo 7
      { ops := v2FnOps_99, ip := 154, codeSep := cs,
        stack := sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: leafHash :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 161, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat target > Int.ofNat 0)) ::
                 leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 34 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 35 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 36 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 37 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 38 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 39 (by decide)]; rfl) hf4 rfl
    apply rt_gt hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c4 0 (by decide)]; rfl) hfT hf0
    exact runsTo_refl _
  by_cases ht0 : target = 0
  · simp only [ht0, ↓reduceIte]
    subst ht0
    simp only [merkleClimbTo, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    have hd : decide (Int.ofNat 0 > Int.ofNat 0) = false := by decide
    rw [hd] at h154_160
    have h161 := runsTo_if_enter
      { ops := v2FnOps_99, ip := 161, codeSep := cs,
        stack := encodeBool false :: leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c4 1 (by decide)]; rfl) rfl
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 162, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      97 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl skip99_162_258
    have h259 := runsTo_endif
      { ops := v2FnOps_99, ip := 259, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 19 (by decide)]; rfl) rfl
    exact ⟨leafIdx, rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h154_160 h161) hSkip) h259)⟩
  · simp only [ht0, ↓reduceIte]
    have hd : decide (Int.ofNat target > Int.ofNat 0) = true := by
      simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    rw [hd] at h154_160
    have h161 := runsTo_if_enter
      { ops := v2FnOps_99, ip := 161, codeSep := cs,
        stack := encodeBool true :: leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool true) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c4 1 (by decide)]; rfl) rfl
    have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have h162 := runsTo_begin
      { ops := v2FnOps_99, ip := 162, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hactIf (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c4 2 (by decide)]; rfl)
    obtain ⟨idxF, hLoop⟩ := fn99_climb_outer_loop tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf
      target height tailBlob root32 rest alt hH htH target leafHash sibsBuf leafIdx 0 pend curF sibsF pendF cClimb
      (by omega) hleafSz hidx hpend hres
    have h259 := runsTo_endif
      { ops := v2FnOps_99, ip := 259, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 19 (by decide)]; rfl) rfl
    exact ⟨idxF, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h154_160 h161) h162) hLoop) h259)⟩

private theorem fn99_leaf_end (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (curF sibsF tailBlob root32 : ByteArray) (idxF target height : Nat)
    (pendF : List (Nat × ByteArray)) (rest alt : List ByteArray)
    (hH : height ≤ 28) (hLastPend : tailBlob.size = 0 → pendF = []) :
    RunsTo 35
      { ops := v2FnOps_99, ip := 260, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if tailBlob.size = 0 then
        { ops := v2FnOps_99, ip := 295, codeSep := cs,
          stack := curF :: sibsF :: root32 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       else
        { ops := v2FnOps_99, ip := 33, codeSep := cs,
          stack := sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest ((target, curF) :: pendF),
          altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  have hactL : executionIsActive (.loop 32 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hfH := fitsNum_small height (by omega); have hfH1 := fitsNum_small (height + 1) (by omega)
  -- 260..269 (10 ops): 3, ROLL, DROP, 2, ROLL, DROP, 3, PICK, SIZE, NIP
  have h260_269 : RunsTo 10
      { ops := v2FnOps_99, ip := 260, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 270, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tailBlob.size) :: curF :: sibsF :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
    apply rt_smallInt 3 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 20 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 21 (by decide)]; rfl) hf3 rfl
    apply rt_drop hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 22 (by decide)]; rfl)
    apply rt_smallInt 2 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 23 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 24 (by decide)]; rfl) hf2 rfl
    apply rt_drop hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 25 (by decide)]; rfl)
    apply rt_smallInt 3 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 26 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 27 (by decide)]; rfl) hf3 rfl
    apply rt_size hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 28 (by decide)]; rfl)
    apply rt_nip hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 29 (by decide)]; rfl)
    exact runsTo_refl _
  have h270 := runsTo_if_enter
    { ops := v2FnOps_99, ip := 270, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat tailBlob.size) :: curF :: sibsF :: encodeScriptNum (Int.ofNat target) ::
               tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
      altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (encodeScriptNum (Int.ofNat tailBlob.size)) _ rfl hactL
    (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 30 (by decide)]; rfl) rfl
  rw [toBool_encodeScriptNum_nat] at h270
  by_cases htb0 : tailBlob.size = 0
  · simp only [htb0, ↓reduceIte]
    have hpendNil : pendF = [] := hLastPend htb0
    subst hpendNil
    have hd : decide (tailBlob.size ≠ 0) = false := by rw [htb0]; decide
    rw [hd] at h270
    have hskip271_278 : skipCtrlRun v2FnOps_99 271 8 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 31 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 32 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 33 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 34 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 35 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 36 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 37 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c6 38 (by decide)]; rfl⟩
      | _ + 8 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 271, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
        altStack := alt, controlStack := .cond false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      8 [] [] (.cond false :: .loop 32 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip271_278
    have h279 := runsTo_else
      { ops := v2FnOps_99, ip := 279, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
        altStack := alt, controlStack := .cond false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 32 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 39 (by decide)]; rfl) rfl
    have hactE : executionIsActive (.cond true :: .loop 32 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h280_292 : RunsTo 13
        { ops := v2FnOps_99, ip := 280, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
          altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 293, codeSep := cs,
          stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
          altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
      apply rt_smallInt 3 hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 0 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 1 (by decide)]; rfl) hf3 rfl
      apply rt_drop hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 2 (by decide)]; rfl)
      apply rt_smallInt 2 hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 3 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 4 (by decide)]; rfl) hf2 rfl
      apply rt_drop hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 5 (by decide)]; rfl)
      apply rt_smallInt 2 hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 6 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 7 (by decide)]; rfl) hf2 rfl
      apply rt_1add hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 8 (by decide)]; rfl) hfH (by rw [ofNat_add1_eq]; exact hfH1)
      rw [ofNat_add1_eq]
      apply rt_smallInt 3 hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 9 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 10 (by decide)]; rfl) hf3 rfl
      apply rt_numEqVerify hcfg hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 11 (by decide)]; rfl) hfH1 hfH1 rfl
      apply rt_smallInt 1 hactE (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 12 (by decide)]; rfl)
      exact runsTo_refl _
    have h293 := runsTo_endif
      { ops := v2FnOps_99, ip := 293, codeSep := cs,
        stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
        altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 32 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c7 13 (by decide)]; rfl) rfl
    have h294 := runsTo_until_exit
      { ops := v2FnOps_99, ip := 294, codeSep := cs,
        stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
        altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      32 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
      (by dsimp only; rw [ops99_c7 14 (by decide)]; rfl) rfl rfl toBool_one_true
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h260_269 h270) hSkip) h279) h280_292) h293) h294)
  · simp only [htb0, ↓reduceIte]
    have hd : decide (tailBlob.size ≠ 0) = true := by simp only [decide_eq_true_eq]; exact htb0
    rw [hd] at h270
    have hactIf : executionIsActive (.cond true :: .loop 32 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h271_278 : RunsTo 8
        { ops := v2FnOps_99, ip := 271, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
          altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 279, codeSep := cs,
          stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
          altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_rot hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 31 (by decide)]; rfl)
      apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 32 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 33 (by decide)]; rfl) hf4 rfl
      apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 34 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 35 (by decide)]; rfl) hf4 rfl
      apply rt_smallInt 4 hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 36 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 37 (by decide)]; rfl) hf4 rfl
      apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c6 38 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_refl _
    have h279 := runsTo_else
      { ops := v2FnOps_99, ip := 279, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond true :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 32 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c6 39 (by decide)]; rfl) rfl
    have hskip280_292 : skipCtrlRun v2FnOps_99 280 13 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 0 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 1 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 2 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 3 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 4 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 5 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 6 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 7 (by decide)]; rfl⟩
      | 8 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 8 (by decide)]; rfl⟩
      | 9 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 9 (by decide)]; rfl⟩
      | 10 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 10 (by decide)]; rfl⟩
      | 11 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 11 (by decide)]; rfl⟩
      | 12 => exact ⟨by rw [v2FnOps_99_size]; omega, by rw [ops99_c7 12 (by decide)]; rfl⟩
      | _ + 13 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := v2FnOps_99, ip := 280, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      13 [] [] (.cond false :: .loop 32 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip280_292
    have h293 := runsTo_endif
      { ops := v2FnOps_99, ip := 293, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 32 false :: ctrl) rfl (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c7 13 (by decide)]; rfl) rfl
    have h294 := runsTo_until_continue
      { ops := v2FnOps_99, ip := 294, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      32 ctrl ByteArray.empty _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega)
      (by dsimp only; rw [ops99_c7 14 (by decide)]; rfl) rfl rfl rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h260_269 h270) h271_278) h279) hSkip) h293) h294)

private theorem fn99_main_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (height : Nat) (root32 : ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) :
    ∀ (leaves : List (Nat × ByteArray)) (buf : ByteArray) (chunks : List ByteArray)
      (pend : List (Nat × ByteArray)),
      leaves ≠ [] →
      (∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32) →
      buf.size ≤ 10000 →
      (∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) →
      (∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32) →
      merkleDfsAux height leaves (buf ++ concatBytes chunks) pend = some root32 →
      RunsTo (merkleDfsCost height leaves buf chunks pend)
        { ops := v2FnOps_99, ip := 33, codeSep := cs,
          stack := buf :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest pend,
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut),
          controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 295, codeSep := cs,
          stack := root32 :: ByteArray.empty :: root32 :: rest,
          altStack := ByteArray.mk #[0x81] :: altOut,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 32 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf5 := fitsNum_small 5 (by decide)
  intro leaves; induction leaves with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨leafIdx, leafHash⟩
    intro buf chunks pend _ hleaves hbufSz hch hpend hdfs
    have hhd := hleaves (leafIdx, leafHash) (List.Mem.head _)
    have hidx28 : leafIdx < 2 ^ 28 := by
      have : 2 ^ height ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hH28
      omega
    -- Refill setup helper (ops 127..131, 5 steps): 0, ROT, 5, ROLL, BEGIN
    have hRefSetup : ∀ (tgt : Nat) (tb : ByteArray) (altS : List ByteArray),
        RunsTo 5
          { ops := v2FnOps_99, ip := 127, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat tgt) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                     tb :: buf :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
            altStack := altS, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 132, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                     encodeScriptNum (Int.ofNat tgt) :: leafHash :: tb :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend,
            altStack := altS, controlStack := .loop 131 false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro tgt tb altS
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 7 (by decide)]; rfl) (by decide) (by decide)
      apply rt_rot hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 8 (by decide)]; rfl)
      apply rt_smallInt 5 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 9 (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 10 (by decide)]; rfl) hf5 rfl
      exact runsTo_begin _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 11 (by decide)]; rfl)
    cases tl with
    | nil =>
      -- Last leaf case
      simp only [merkleDfsAux] at hdfs
      cases hcl : merkleClimbTo height height height leafHash (buf ++ concatBytes chunks) leafIdx 0 pend with
      | none => rw [hcl] at hdfs; cases hdfs
      | some res =>
        rw [hcl] at hdfs
        rcases res with ⟨rootOut, sibsRem, pendOut, cClimb⟩
        cases pendOut with
        | cons _ _ => cases hdfs
        | nil =>
          dsimp only at hdfs
          by_cases hrem0 : sibsRem.size = 0
          · simp only [hrem0, ↓reduceIte, Option.some.injEq] at hdfs
            subst hdfs
            have hRefProps := merkleRefillAux_props height buf chunks hH28 hbufSz hch
            cases hRef : merkleRefillAux height buf chunks with
            | mk buf1 restRef =>
              rcases restRef with ⟨chunks1, cRefill⟩
              rw [hRef] at hRefProps
              rcases hRefProps with ⟨hcat1, hdone1, hbuf1Sz, hch1⟩
              rw [← hcat1] at hcl
              have hbufCond : 32 * (height - 0) ≤ buf1.size ∨ concatBytes chunks1 = ByteArray.empty := by
                rcases hdone1 with hge | rfl
                · exact Or.inl (by omega)
                · exact Or.inr rfl
              obtain ⟨bufF, hclBuf, hcatF, _, _, _⟩ := merkleClimbTo_append height height height leafHash buf1 (concatBytes chunks1)
                leafIdx 0 pend rootOut sibsRem [] cClimb hhd.2 hpend hbufCond hcl
              have hbufF0 : bufF = ByteArray.empty := by
                have hsz0 : bufF.size + (concatBytes chunks1).size = 0 := by rw [← ba_size_append'', hcatF]; exact hrem0
                apply ba_ext; have : bufF.data.size = 0 := by change bufF.size = 0; omega
                simp [ByteArray.empty, ByteArray.emptyWithCapacity, Array.eq_empty_of_size_eq_zero this]; rfl
              have hch1Nil : chunks1 = [] := by
                cases chunks1 with
                | nil => rfl
                | cons c0 cs0 =>
                  exfalso
                  have hc0 := (hch1 c0 (List.Mem.head _)).1
                  have hsz0 : bufF.size + (concatBytes (c0 :: cs0)).size = 0 := by rw [← ba_size_append'', hcatF]; exact hrem0
                  have : (c0 ++ concatBytes cs0).size = c0.size + (concatBytes cs0).size := ba_size_append'' _ _
                  simp only [concatBytes] at hsz0; omega
              have hDisp := fn99_leaf_dispatch tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                buf leafIdx leafHash [] height (pendStack height rootOut rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
                hH28 hhd.1 hhd.2 trivial
              have hRS := hRefSetup height ByteArray.empty (chunks ++ ByteArray.mk #[0x81] :: altOut)
              have hRefLoop := fn99_refill_loop tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafIdx height (leafHash :: ByteArray.empty :: encodeScriptNum (Int.ofNat height) :: pendStack height rootOut rest pend)
                altOut hH28 chunks buf hbufSz hch
              rw [hRef] at hRefLoop; dsimp only at hRefLoop
              obtain ⟨idxF, hGuard⟩ := fn99_climb_guard tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafHash buf1 ByteArray.empty rootOut leafIdx height height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                rootOut bufF [] cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
              have hEnd := fn99_leaf_end tx idx cfg hcfg fn cs ctrl hact
                rootOut bufF ByteArray.empty rootOut idxF height height [] rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                hH28 (fun _ => rfl)
              have hEmpty0 : ByteArray.empty.size = 0 := rfl
              simp only [hEmpty0, ↓reduceIte] at hEnd
              rw [hbufF0, hch1Nil, List.nil_append] at hEnd hGuard
              rw [hch1Nil, List.nil_append] at hRefLoop
              simp only [merkleDfsCost, hRef, hclBuf]
              exact rt_cast_cost (by omega)
                (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hDisp hRS) hRefLoop) hGuard) hEnd)
          · simp only [hrem0, ↓reduceIte] at hdfs; cases hdfs
    | cons nxt tl2 =>
      rcases nxt with ⟨nextIdx, nextHash⟩
      have hnxt := hleaves (nextIdx, nextHash) (List.Mem.tail _ (List.Mem.head _))
      have htlLeaves : ∀ p ∈ (nextIdx, nextHash) :: tl2, p.1 < 2 ^ height ∧ p.2.size = 32 :=
        fun p hp => hleaves p (List.Mem.tail _ hp)
      simp only [merkleDfsAux] at hdfs
      let diff := leafIdx ^^^ nextIdx
      change (if diff = 0 then none else _) = some root32 at hdfs
      by_cases hd0 : diff = 0
      · simp only [hd0, ↓reduceIte] at hdfs; cases hdfs
      · simp only [hd0, ↓reduceIte] at hdfs
        let target := msb32 diff
        change (if height < target then none else _) = some root32 at hdfs
        by_cases hth : height < target
        · simp only [hth, ↓reduceIte] at hdfs; cases hdfs
        · simp only [hth, ↓reduceIte] at hdfs
          cases hcl : merkleClimbTo target height target leafHash (buf ++ concatBytes chunks) leafIdx 0 pend with
          | none => rw [hcl] at hdfs; cases hdfs
          | some res =>
            rw [hcl] at hdfs
            rcases res with ⟨cur', sibs', pend', cClimb⟩
            have hRefProps := merkleRefillAux_props target buf chunks (by omega) hbufSz hch
            cases hRef : merkleRefillAux target buf chunks with
            | mk buf1 restRef =>
              rcases restRef with ⟨chunks1, cRefill⟩
              rw [hRef] at hRefProps
              rcases hRefProps with ⟨hcat1, hdone1, hbuf1Sz, hch1⟩
              rw [← hcat1] at hcl
              have hbufCond : 32 * (target - 0) ≤ buf1.size ∨ concatBytes chunks1 = ByteArray.empty := by
                rcases hdone1 with hge | rfl
                · exact Or.inl (by omega)
                · exact Or.inr rfl
              obtain ⟨buf2, hclBuf, hcat2, hcur'Sz, hbuf2Le, hpend'Inv⟩ := merkleClimbTo_append target height target leafHash
                buf1 (concatBytes chunks1) leafIdx 0 pend cur' sibs' pend' cClimb
                hhd.2 hpend hbufCond hcl
              have hbuf2Sz : buf2.size ≤ 10000 := by omega
              let tailBlob := encodeMerkleLeaves ((nextIdx, nextHash) :: tl2)
              have htbPos : tailBlob.size ≠ 0 := by
                dsimp only [tailBlob, encodeMerkleLeaves]
                rw [ba_size_append'', ba_size_append'', encodeU32_size, hnxt.2]; omega
              have hDisp := fn99_leaf_dispatch tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                buf leafIdx leafHash ((nextIdx, nextHash) :: tl2) height
                (pendStack height root32 rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
                hH28 hhd.1 hhd.2 ⟨hnxt.1, hnxt.2, hd0⟩
              have hRS := hRefSetup target tailBlob (chunks ++ ByteArray.mk #[0x81] :: altOut)
              have hRefLoop := fn99_refill_loop tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafIdx target (leafHash :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend)
                altOut (by omega) chunks buf hbufSz hch
              rw [hRef] at hRefLoop; dsimp only at hRefLoop
              obtain ⟨idxF, hGuard⟩ := fn99_climb_guard tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafHash buf1 tailBlob root32 leafIdx target height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                cur' buf2 pend' cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
              have hEnd := fn99_leaf_end tx idx cfg hcfg fn cs ctrl hact
                cur' buf2 tailBlob root32 idxF target height pend' rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                hH28 (fun h0 => absurd h0 htbPos)
              simp only [htbPos, ↓reduceIte] at hEnd
              have hpendNew : ∀ p ∈ (target, cur') :: pend', p.1 ≤ 28 ∧ p.2.size = 32 := by
                intro p hp; simp only [List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact ⟨by omega, hcur'Sz⟩
                · exact hpend'Inv p hp
              rw [← hcat2] at hdfs
              have hRec := ih buf2 chunks1 ((target, cur') :: pend') (by simp) htlLeaves hbuf2Sz hch1 hpendNew hdfs
              have hStep := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hDisp hRS) hRefLoop) hGuard) hEnd
              have hTot := runsTo_trans hStep hRec
              have hCostEq : merkleDfsCost height ((leafIdx, leafHash) :: (nextIdx, nextHash) :: tl2) buf chunks pend =
                  (94 + 5 + cRefill + 7 + (if target = 0 then 99 else 3 + cClimb) + 35) +
                  merkleDfsCost height ((nextIdx, nextHash) :: tl2) buf2 chunks1 ((target, cur') :: pend') := by
                conv => lhs; unfold merkleDfsCost
                change (let t := target; let r := merkleRefillAux t buf chunks; _) = _
                dsimp only; rw [hRef]; dsimp only; rw [hclBuf]
              rw [hCostEq]
              generalize merkleDfsCost height ((nextIdx, nextHash) :: tl2) buf2 chunks1 ((target, cur') :: pend') = cTail at hTot ⊢
              exact rt_cast_cost (by omega) hTot

/-- **Certified `v2FnBody_99` (`MERKLE_PRUNED`, 311 B, 304 ops):** full post-order DFS
    pruned Merkle multiproof verifier with binary 384B sibling pre-chunking, per-leaf
    buffer refill, 5-step MSB LCA computation, and 1-based binary-heap climb/merge loop! -/
theorem cert_v2_fn99_MERKLE_PRUNED :
    FnSpec v2FnOps_99 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (root32 : ByteArray) (height : Nat) (leaves : List (Nat × ByteArray))
        (sibsBlob : ByteArray) (rest : List ByteArray),
        merklePrunedSpec root32 height leaves sibsBlob ∧
        cost = merklePrunedCost height leaves sibsBlob ∧
        sin = sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest ∧
        sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, root32, height, leaves, sibsBlob, rest, hspec, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; rw [hsout]
  rcases hspec with ⟨_hrootSz, hH1, hH28, hne, hleaves, hsibMax, hsibMod, hdfs⟩
  -- 0..4 (5 ops): 1NEGATE, TOALT, 0, SWAP, BEGIN
  have hPre : RunsTo 5
      { ops := v2FnOps_99, ip := 0, codeSep := cs,
        stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 5, codeSep := cs,
        stack := sibsBlob :: ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest,
        altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 4 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
    apply rt_op1Negate hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 0 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 1 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_swap hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 3 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c0 4 (by decide)]; rfl)
  -- Loop 1 (5..25): binary 384B pre-chunking
  have hPreProps := merklePrechunkAux_props (prechunkMeasure [sibsBlob]) [sibsBlob] [] (Nat.le_refl _)
    (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hsibMod, hsibMax⟩)
    (fun _ hc => by cases hc)
  have hLoop1 := fn99_prechunk_loop tx idx cfg hcfg fnOut cs ctrl hact
    (encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest)
    (ByteArray.mk #[0x81] :: altOut) (prechunkMeasure [sibsBlob]) sibsBlob [] [] (Nat.le_refl _)
    hsibMod hsibMax (fun _ hx => by cases hx)
  cases hPC : merklePrechunkAux (prechunkMeasure [sibsBlob]) [sibsBlob] [] with
  | mk chunks cPre =>
    rw [hPC] at hPreProps hLoop1
    dsimp only at hLoop1
    rcases hPreProps with ⟨hchunksCat, hchunksSz⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, concatBytes, ba_append_empty_right] at hchunksCat
    -- 26..32 (7 ops): DROP, OVER, 1ADD, ROT, ROT, 0, BEGIN
    have hfH := fitsNum_small height (by omega); have hfH1 := fitsNum_small (height + 1) (by omega)
    have hSetup : RunsTo 7
        { ops := v2FnOps_99, ip := 26, codeSep := cs,
          stack := ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: root32 :: rest,
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 33, codeSep := cs,
          stack := ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest [],
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := .loop 32 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
      apply rt_drop hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 26 (by decide)]; rfl)
      apply rt_over hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 27 (by decide)]; rfl)
      apply rt_1add hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 28 (by decide)]; rfl) hfH (by rw [ofNat_add1_eq]; exact hfH1)
      rw [ofNat_add1_eq]
      apply rt_rot hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 29 (by decide)]; rfl)
      apply rt_rot hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 30 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 31 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c0 32 (by decide)]; rfl)
    -- Main DFS loop (33..295)
    have hdfs' : merkleDfsAux height leaves (ByteArray.empty ++ concatBytes chunks) [] = some root32 := by
      rw [ba_append_empty_left, hchunksCat]; exact hdfs
    have hMain := fn99_main_loop tx idx cfg hcfg fnOut cs ctrl hact height root32 rest altOut hH1 hH28
      leaves ByteArray.empty chunks [] hne hleaves (by decide) hchunksSz (fun _ hp => by cases hp) hdfs'
    -- Epilogue 295..303 (9 ops): SWAP, SIZE, NIP, NOT, VERIFY, FROMALT, 1NEGATE, NUMEQUALVERIFY, EQUALVERIFY
    have hEpi : RunsTo 9
        { ops := v2FnOps_99, ip := 295, codeSep := cs,
          stack := root32 :: ByteArray.empty :: root32 :: rest,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 304, codeSep := cs,
          stack := rest, altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
      apply rt_swap hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 15 (by decide)]; rfl)
      apply rt_size hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 16 (by decide)]; rfl)
      apply rt_nip hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 17 (by decide)]; rfl)
      apply rt_not hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 18 (by decide)]; rfl) (fitsNum_small 0 (by decide))
      apply rt_verify hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 19 (by decide)]; rfl) toBool_one_true
      apply rt_fromAlt hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 20 (by decide)]; rfl)
      apply rt_op1Negate hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 21 (by decide)]; rfl)
      rw [← encodeScriptNum_neg1]
      apply rt_numEqVerify hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 22 (by decide)]; rfl) fitsNum_neg1 fitsNum_neg1 rfl
      apply rt_eqVerify hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c7 23 (by decide)]; rfl) rfl
      exact runsTo_refl _
    rw [v2FnOps_99_size]
    simp only [merklePrunedCost, hPC]
    exact rt_cast_cost (by omega)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop1) hSetup) hMain) hEpi)

/-- Generalized main DFS loop of `v2FnOps_99` (`ip = 33 → 295`) parameterized by an ARBITRARY
    `expectedRoot` and unchecked `merkleDfsEval` output `(computedRoot, remSibs)`. -/
private theorem fn99_main_loop_eval (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (height : Nat) (expectedRoot computedRoot remSibs : ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) :
    ∀ (leaves : List (Nat × ByteArray)) (buf : ByteArray) (chunks : List ByteArray)
      (pend : List (Nat × ByteArray)),
      leaves ≠ [] →
      (∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32) →
      buf.size ≤ 10000 →
      (∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) →
      (∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32) →
      merkleDfsEval height leaves (buf ++ concatBytes chunks) pend = some (computedRoot, remSibs) →
      ∃ (bufF : ByteArray) (chunksF : List ByteArray),
        bufF ++ concatBytes chunksF = remSibs ∧
        bufF.size ≤ 10000 ∧
        (∀ c ∈ chunksF, 32 ≤ c.size ∧ c.size ≤ 384) ∧
        RunsTo (merkleDfsCost height leaves buf chunks pend)
          { ops := v2FnOps_99, ip := 33, codeSep := cs,
            stack := buf :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height expectedRoot rest pend,
            altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut),
            controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 295, codeSep := cs,
            stack := computedRoot :: bufF :: expectedRoot :: rest,
            altStack := chunksF ++ (ByteArray.mk #[0x81] :: altOut),
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 32 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf5 := fitsNum_small 5 (by decide)
  intro leaves; induction leaves with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨leafIdx, leafHash⟩
    intro buf chunks pend _ hleaves hbufSz hch hpend heval
    have hhd := hleaves (leafIdx, leafHash) (List.Mem.head _)
    have hidx28 : leafIdx < 2 ^ 28 := by
      have : 2 ^ height ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hH28
      omega
    have hRefSetup : ∀ (tgt : Nat) (tb : ByteArray) (altS : List ByteArray),
        RunsTo 5
          { ops := v2FnOps_99, ip := 127, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat tgt) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                     tb :: buf :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend,
            altStack := altS, controlStack := .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_99, ip := 132, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                     encodeScriptNum (Int.ofNat tgt) :: leafHash :: tb :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height expectedRoot rest pend,
            altStack := altS, controlStack := .loop 131 false :: .loop 32 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro tgt tb altS
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 7 (by decide)]; rfl) (by decide) (by decide)
      apply rt_rot hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 8 (by decide)]; rfl)
      apply rt_smallInt 5 hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 9 (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c3 10 (by decide)]; rfl) hf5 rfl
      exact runsTo_begin _ rfl hactL (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c3 11 (by decide)]; rfl)
    cases tl with
    | nil =>
      simp only [merkleDfsEval] at heval
      cases hcl : merkleClimbTo height height height leafHash (buf ++ concatBytes chunks) leafIdx 0 pend with
      | none => rw [hcl] at heval; cases heval
      | some res =>
        rw [hcl] at heval
        rcases res with ⟨rootOut, sibsRem, pendOut, cClimb⟩
        cases pendOut with
        | cons _ _ => cases heval
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl⟩
          have hRefProps := merkleRefillAux_props height buf chunks hH28 hbufSz hch
          cases hRef : merkleRefillAux height buf chunks with
          | mk buf1 restRef =>
            rcases restRef with ⟨chunks1, cRefill⟩
            rw [hRef] at hRefProps
            rcases hRefProps with ⟨hcat1, hdone1, hbuf1Sz, hch1⟩
            rw [← hcat1] at hcl
            have hbufCond : 32 * (height - 0) ≤ buf1.size ∨ concatBytes chunks1 = ByteArray.empty := by
              rcases hdone1 with hge | rfl
              · exact Or.inl (by omega)
              · exact Or.inr rfl
            obtain ⟨bufF, hclBuf, hcatF, _, hbufFLe, _⟩ := merkleClimbTo_append height height height leafHash buf1 (concatBytes chunks1)
              leafIdx 0 pend rootOut sibsRem [] cClimb hhd.2 hpend hbufCond hcl
            have hDisp := fn99_leaf_dispatch tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
              buf leafIdx leafHash [] height (pendStack height expectedRoot rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
              hH28 hhd.1 hhd.2 trivial
            have hRS := hRefSetup height ByteArray.empty (chunks ++ ByteArray.mk #[0x81] :: altOut)
            have hRefLoop := fn99_refill_loop tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
              leafIdx height (leafHash :: ByteArray.empty :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend)
              altOut hH28 chunks buf hbufSz hch
            rw [hRef] at hRefLoop; dsimp only at hRefLoop
            obtain ⟨idxF, hGuard⟩ := fn99_climb_guard tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
              leafHash buf1 ByteArray.empty expectedRoot leafIdx height height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
              rootOut bufF [] cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
            have hEnd := fn99_leaf_end tx idx cfg hcfg fn cs ctrl hact
              rootOut bufF ByteArray.empty expectedRoot idxF height height [] rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
              hH28 (fun _ => rfl)
            have hEmpty0 : ByteArray.empty.size = 0 := rfl
            simp only [hEmpty0, ↓reduceIte] at hEnd
            refine ⟨bufF, chunks1, hcatF, by omega, hch1, ?_⟩
            simp only [merkleDfsCost, hRef, hclBuf]
            exact rt_cast_cost (by omega)
              (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hDisp hRS) hRefLoop) hGuard) hEnd)
    | cons nxt tl2 =>
      rcases nxt with ⟨nextIdx, nextHash⟩
      have hnxt := hleaves (nextIdx, nextHash) (List.Mem.tail _ (List.Mem.head _))
      have htlLeaves : ∀ p ∈ (nextIdx, nextHash) :: tl2, p.1 < 2 ^ height ∧ p.2.size = 32 :=
        fun p hp => hleaves p (List.Mem.tail _ hp)
      simp only [merkleDfsEval] at heval
      let diff := leafIdx ^^^ nextIdx
      change (if diff = 0 then none else _) = some (computedRoot, remSibs) at heval
      by_cases hd0 : diff = 0
      · simp only [hd0, ↓reduceIte] at heval; cases heval
      · simp only [hd0, ↓reduceIte] at heval
        let target := msb32 diff
        change (if height < target then none else _) = some (computedRoot, remSibs) at heval
        by_cases hth : height < target
        · simp only [hth, ↓reduceIte] at heval; cases heval
        · simp only [hth, ↓reduceIte] at heval
          cases hcl : merkleClimbTo target height target leafHash (buf ++ concatBytes chunks) leafIdx 0 pend with
          | none => rw [hcl] at heval; cases heval
          | some res =>
            rw [hcl] at heval
            rcases res with ⟨cur', sibs', pend', cClimb⟩
            have hRefProps := merkleRefillAux_props target buf chunks (by omega) hbufSz hch
            cases hRef : merkleRefillAux target buf chunks with
            | mk buf1 restRef =>
              rcases restRef with ⟨chunks1, cRefill⟩
              rw [hRef] at hRefProps
              rcases hRefProps with ⟨hcat1, hdone1, hbuf1Sz, hch1⟩
              rw [← hcat1] at hcl
              have hbufCond : 32 * (target - 0) ≤ buf1.size ∨ concatBytes chunks1 = ByteArray.empty := by
                rcases hdone1 with hge | rfl
                · exact Or.inl (by omega)
                · exact Or.inr rfl
              obtain ⟨buf2, hclBuf, hcat2, hcur'Sz, hbuf2Le, hpend'Inv⟩ := merkleClimbTo_append target height target leafHash
                buf1 (concatBytes chunks1) leafIdx 0 pend cur' sibs' pend' cClimb
                hhd.2 hpend hbufCond hcl
              have hbuf2Sz : buf2.size ≤ 10000 := by omega
              let tailBlob := encodeMerkleLeaves ((nextIdx, nextHash) :: tl2)
              have htbPos : tailBlob.size ≠ 0 := by
                dsimp only [tailBlob, encodeMerkleLeaves]
                rw [ba_size_append'', ba_size_append'', encodeU32_size, hnxt.2]; omega
              have hDisp := fn99_leaf_dispatch tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                buf leafIdx leafHash ((nextIdx, nextHash) :: tl2) height
                (pendStack height expectedRoot rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
                hH28 hhd.1 hhd.2 ⟨hnxt.1, hnxt.2, hd0⟩
              have hRS := hRefSetup target tailBlob (chunks ++ ByteArray.mk #[0x81] :: altOut)
              have hRefLoop := fn99_refill_loop tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafIdx target (leafHash :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend)
                altOut (by omega) chunks buf hbufSz hch
              rw [hRef] at hRefLoop; dsimp only at hRefLoop
              obtain ⟨idxF, hGuard⟩ := fn99_climb_guard tx idx cfg hcfg fn cs (.loop 32 false :: ctrl) hactL
                leafHash buf1 tailBlob expectedRoot leafIdx target height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                cur' buf2 pend' cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
              have hEnd := fn99_leaf_end tx idx cfg hcfg fn cs ctrl hact
                cur' buf2 tailBlob expectedRoot idxF target height pend' rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                hH28 (fun h0 => absurd h0 htbPos)
              simp only [htbPos, ↓reduceIte] at hEnd
              have hpendNew : ∀ p ∈ (target, cur') :: pend', p.1 ≤ 28 ∧ p.2.size = 32 := by
                intro p hp; simp only [List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact ⟨by omega, hcur'Sz⟩
                · exact hpend'Inv p hp
              rw [← hcat2] at heval
              obtain ⟨bufF, chunksF, hcatF, hbufFSz, hchF, hRec⟩ :=
                ih buf2 chunks1 ((target, cur') :: pend') (by simp) htlLeaves hbuf2Sz hch1 hpendNew heval
              have hStep := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hDisp hRS) hRefLoop) hGuard) hEnd
              have hTot := runsTo_trans hStep hRec
              have hCostEq : merkleDfsCost height ((leafIdx, leafHash) :: (nextIdx, nextHash) :: tl2) buf chunks pend =
                  (94 + 5 + cRefill + 7 + (if target = 0 then 99 else 3 + cClimb) + 35) +
                  merkleDfsCost height ((nextIdx, nextHash) :: tl2) buf2 chunks1 ((target, cur') :: pend') := by
                conv => lhs; unfold merkleDfsCost
                change (let t := target; let r := merkleRefillAux t buf chunks; _) = _
                dsimp only; rw [hRef]; dsimp only; rw [hclBuf]
              refine ⟨bufF, chunksF, hcatF, hbufFSz, hchF, ?_⟩
              rw [hCostEq]
              generalize merkleDfsCost height ((nextIdx, nextHash) :: tl2) buf2 chunks1 ((target, cur') :: pend') = cTail at hTot ⊢
              exact rt_cast_cost (by omega) hTot

/-- **Deterministic Prefix of `v2FnBody_99` (`MERKLE_PRUNED`, `ip = 0 → 295`) for Arbitrary Claimed Root
    and Arbitrary Remaining Siblings:**
    Reaches the 9-op epilogue check (`ip = 295..303`) with `computedRoot :: bufF :: expectedRoot :: rest`
    on the main stack and `chunksF ++ #[0x81] :: alt` on the alt stack, where `bufF ++ concatBytes chunksF = remSibs`
    and every chunk in `chunksF` has `32 ≤ c.size ≤ 384`. Used directly by `CashVM.WhirD13V2Sound` to prove
    reverse soundness (`(runLoop fuel st0).error = none → computedRoot = expectedRoot ∧ remSibs.size = 0`). -/
theorem cert_v2_fn99_MERKLE_PRUNED_to_epi
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (expectedRoot computedRoot remSibs : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (sibsBlob : ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) (hne : leaves ≠ [])
    (hleaves : ∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32)
    (hsibMax : sibsBlob.size ≤ 10000) (hsibMod : sibsBlob.size % 32 = 0)
    (heval : merkleDfsEval height leaves sibsBlob [] = some (computedRoot, remSibs)) :
    ∃ (cost : Nat) (bufF : ByteArray) (chunksF : List ByteArray),
      bufF ++ concatBytes chunksF = remSibs ∧
      bufF.size ≤ 10000 ∧
      (∀ c ∈ chunksF, 32 ≤ c.size ∧ c.size ≤ 384) ∧
      RunsTo cost
        { ops := v2FnOps_99, ip := 0, codeSep := cs,
          stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
          altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 295, codeSep := cs,
          stack := computedRoot :: bufF :: expectedRoot :: rest,
          altStack := chunksF ++ (ByteArray.mk #[0x81] :: altOut),
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 5
      { ops := v2FnOps_99, ip := 0, codeSep := cs,
        stack := sibsBlob :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_99, ip := 5, codeSep := cs,
        stack := sibsBlob :: ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
        altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 4 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
    apply rt_op1Negate hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 0 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 1 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_swap hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 3 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c0 4 (by decide)]; rfl)
  have hPreProps := merklePrechunkAux_props (prechunkMeasure [sibsBlob]) [sibsBlob] [] (Nat.le_refl _)
    (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hsibMod, hsibMax⟩)
    (fun _ hc => by cases hc)
  have hLoop1 := fn99_prechunk_loop tx idx cfg hcfg fn cs ctrl hact
    (encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest)
    (ByteArray.mk #[0x81] :: altOut) (prechunkMeasure [sibsBlob]) sibsBlob [] [] (Nat.le_refl _)
    hsibMod hsibMax (fun _ hx => by cases hx)
  cases hPC : merklePrechunkAux (prechunkMeasure [sibsBlob]) [sibsBlob] [] with
  | mk chunks cPre =>
    rw [hPC] at hPreProps hLoop1
    dsimp only at hLoop1
    rcases hPreProps with ⟨hchunksCat, hchunksSz⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, concatBytes, ba_append_empty_right] at hchunksCat
    have hfH := fitsNum_small height (by omega); have hfH1 := fitsNum_small (height + 1) (by omega)
    have hSetup : RunsTo 7
        { ops := v2FnOps_99, ip := 26, codeSep := cs,
          stack := ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_99, ip := 33, codeSep := cs,
          stack := ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height expectedRoot rest [],
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := .loop 32 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
      apply rt_drop hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 26 (by decide)]; rfl)
      apply rt_over hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 27 (by decide)]; rfl)
      apply rt_1add hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 28 (by decide)]; rfl) hfH (by rw [ofNat_add1_eq]; exact hfH1)
      rw [ofNat_add1_eq]
      apply rt_rot hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 29 (by decide)]; rfl)
      apply rt_rot hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 30 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_99_size]; omega) (by rw [ops99_c0 31 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_99_size]; omega) (by dsimp only; rw [ops99_c0 32 (by decide)]; rfl)
    have heval' : merkleDfsEval height leaves (ByteArray.empty ++ concatBytes chunks) [] = some (computedRoot, remSibs) := by
      rw [ba_append_empty_left, hchunksCat]; exact heval
    obtain ⟨bufF, chunksF, hcatF, hbufFSz, hchF, hMain⟩ :=
      fn99_main_loop_eval tx idx cfg hcfg fn cs ctrl hact height expectedRoot computedRoot remSibs rest altOut
        hH1 hH28 leaves ByteArray.empty chunks [] hne hleaves (by decide) hchunksSz (fun _ hp => by cases hp) heval'
    exact ⟨_, bufF, chunksF, hcatF, hbufFSz, hchF,
      runsTo_trans (runsTo_trans (runsTo_trans hPre hLoop1) hSetup) hMain⟩

end CashVM.WhirD13V2Cert
