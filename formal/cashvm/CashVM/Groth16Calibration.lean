import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.Types
import CashVM.Opcodes
import CashVM.Eval

/-!
# CashVM.Groth16Calibration

Machine-checked soundness calibration theorems directly over `CashVM.evalOps`,
`CashVM.evalInput`, and `CashVM.AcceptsTx` — **ZERO `sorry`**, **ZERO custom axioms**.

## Theorems Proven
1. **Theorem 1 — Canonical Range Guard (`rangeGuardWithin_iff`, `rangeGuardGeLt_iff`)**
   plus **Historical Counterexample (`unguarded_mod_malleability_counterexample`)**:
   - Proves that both `OP_DUP OP_0 <p> OP_WITHIN OP_VERIFY` (`groth16.cash` `fpRange`) and
     `OP_DUP OP_0 OP_GREATERTHANOREQUAL OP_VERIFY OP_DUP <p> OP_LESSTHAN OP_VERIFY`
     accept a minimally-encoded stack item `u` **iff** `0 ≤ decodeScriptNum u < p`.
   - Exhibits an explicit counterexample showing an unguarded G1 check accepts
     the non-canonical forged coordinate `(1 + bn254P, 2)` (catching the historical
     Oct 2026 `bch-groth16-singleton` coordinate-aliasing bug), while the guarded
     script rejects it and accepts canonical `(1, 2)`.

2. **Theorem 2 — Multi-Input Covenant Pinning (`covenantPin_forces_all_inputs`, `whir_R_loop_pinning`)**
   plus **Historical Counterexample (`unpinned_filler_forgery_counterexample`)**:
   - Quantifies over **ALL** adversarial transactions `tx : Tx` and unlocking scripts:
     if Input 0 pins `OP_TXINPUTCOUNT == N` and `OP_UTXOBYTECODE(k) == L_k` for all `k < N`,
     then `AcceptsTx tx` implies `tx.inputs.size = N`, every input `k` has exact locking
     bytecode `L_k`, and every `L_k` executed and cleanly accepted on `tx`.
   - Also proves the exact theorem directly on the **real `OP_BEGIN .. OP_UNTIL` 6-input
     self-pinning loop** extracted verbatim from `whir-m1-v2/code/R.hex`!
   - Exhibits an explicit forged 2-input transaction with an `OP_1` filler input that
     satisfies `AcceptsTx` against an unpinned coordinator (catching the historical
     `BCH-FRI-STARK-Verifier` Issue #2 / Oct 2026 bug).

3. **Theorem 3 — Real BN254 Groth16 Field-Arithmetic & G1 On-Curve Kernel Verification
   (`fpMul_correct`, `fpAdd_correct`, `fpSub_correct`, `groth16_g1OnCurve_iff`)**:
   - Proves for **ALL** canonical field elements `a, b ∈ [0, bn254P)` that the real
     `genpow-reconstructed` `fp_mul`, `fp_add`, and `fp_sub` bytecodes compute
     `(a * b) % p`, `(a + b) % p`, and `(a - b + p) % p` exactly.
   - Proves for **ALL** integers `x, y : Int` that the real `groth16.cash` guarded
     BN254 G1 on-curve check cleanly accepts `[encodeScriptNum y, encodeScriptNum x]`
     **iff** `0 ≤ x < bn254P ∧ 0 ≤ y < bn254P ∧ (y * y) % bn254P = (x * x * x + 3) % bn254P`.
-/

namespace CashVM.Groth16Calibration

open CashVM

/-- BN254 base field prime `p`. -/
def bn254P : Int :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- BN254 scalar field order `r`. -/
def bn254R : Int :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

/-! ## Core Symbolic Execution Helper Theorems -/

theorem unwindFrames_empty (st : VmState) (h : st.controlStack = []) :
    unwindFrames st (st.controlStack.length + 1) = st := by
  rw [h]; unfold unwindFrames; simp [h]

theorem runLoop_error (fuel : Nat) (st : VmState) (e : VmError) (he : st.error = some e) :
    runLoop fuel st = st := by
  unfold runLoop
  rw [he]

theorem runLoop_step_empty (fuel : Nat) (st : VmState)
    (he : st.error = none) (hc : st.controlStack = []) (hip : st.ip < st.ops.size) :
    runLoop (fuel + 1) st = runLoop fuel (stepOne st (st.ops[st.ip]'hip)) := by
  rw [runLoop.eq_def]
  rw [he, unwindFrames_empty st hc]
  simp [hip]

theorem runLoop_done_empty (fuel : Nat) (st : VmState)
    (he : st.error = none) (hc : st.controlStack = []) (hip : ¬ st.ip < st.ops.size) :
    runLoop fuel st = st := by
  rw [runLoop.eq_def]
  rw [he, unwindFrames_empty st hc]
  simp [hip, hc]

theorem decodeNum_unbounded_minimal (bs : ByteArray) (hm : isMinimal bs = true) :
    decodeNum VmConfig.unbounded bs = .ok (decodeScriptNum bs) := by
  unfold decodeNum VmConfig.unbounded
  simp [hm]

theorem decodeNum_unbounded_encode (z : Int) :
    decodeNum VmConfig.unbounded (encodeScriptNum z) = .ok z := by
  rw [decodeNum_unbounded_minimal _ (encode_isMinimal z), decode_encode_id z]

theorem encodeNumChecked_unbounded (z : Int) :
    encodeNumChecked VmConfig.unbounded z = .ok (encodeScriptNum z) := by
  unfold encodeNumChecked VmConfig.unbounded
  simp

theorem pushChecked_unbounded (st : VmState) (hcfg : st.cfg = VmConfig.unbounded)
    (item : ByteArray) (rest : List ByteArray) :
    pushChecked st item rest = { st with stack := item :: rest, ip := st.ip + 1 } := by
  unfold pushChecked checkItemLen
  simp [hcfg, VmConfig.unbounded]

theorem stepOne_op0_unbounded (st : VmState)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : st.controlStack = []) :
    stepOne st (.push .op0 ByteArray.empty) = { st with stack := ByteArray.empty :: st.stack, ip := st.ip + 1 } := by
  have hact : executionIsActive st.controlStack = true := by rw [hc]; rfl
  have hmin : isMinimalPush .op0 ByteArray.empty = true := rfl
  unfold stepOne stepActive
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
  exact pushChecked_unbounded st hcfg ByteArray.empty st.stack

/-- Minimal push of an arbitrary `Int` (`pushBytesOp (encodeScriptNum z)`). -/
def pushIntOp (z : Int) : Opcode :=
  pushBytesOp (encodeScriptNum z)

theorem stepOne_pushBytesOp_unbounded (st : VmState)
    (hcfg : st.cfg = VmConfig.unbounded) (hc : st.controlStack = [])
    (data : ByteArray) :
    stepOne st (pushBytesOp data) = { st with stack := data :: st.stack, ip := st.ip + 1 } := by
  have hact : executionIsActive st.controlStack = true := by rw [hc]; rfl
  unfold pushBytesOp
  by_cases h0 : data.data.size = 0
  · have hdata : data = ByteArray.empty := by
      cases data with
      | mk arr =>
        have : arr = #[] := Array.eq_empty_of_size_eq_zero h0
        subst this; rfl
    simp only [h0, beq_self_eq_true, ↓reduceIte]
    rw [stepOne_op0_unbounded st hcfg hc, hdata]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    by_cases h1 : data.data.size = 1
    · simp only [h1, ↓reduceIte]
      by_cases h81 : data.data.getD 0 0 = 0x81
      · simp only [h81, ↓reduceIte]
        have hdata : ByteArray.mk #[0x81] = data := by
          cases data with
          | mk arr =>
            cases arr with
            | mk l =>
              cases l with
              | nil => simp at h1
              | cons b bs =>
                cases bs with
                | nil =>
                  have hb : b = 0x81 := by simpa [Array.getD] using h81
                  subst hb; rfl
                | cons _ _ => simp at h1
        unfold stepOne stepActive
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdata]
      · simp only [h81, ↓reduceIte]
        by_cases hsm : data.data.getD 0 0 ≥ 1 ∧ data.data.getD 0 0 ≤ 16
        · have hcond : (decide (data.data.getD 0 0 ≥ 1) && decide (data.data.getD 0 0 ≤ 16)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hsm
          simp only [hcond, ↓reduceIte]
          have hdata : encodeScriptNum (Int.ofNat (data.data.getD 0 0).toNat) = data := by
            cases data with
            | mk arr =>
              cases arr with
              | mk l =>
                cases l with
                | nil => simp at h1
                | cons b bs =>
                  cases bs with
                  | nil =>
                    have hbn1 : b.toNat ≥ 1 := hsm.1
                    have hbn16 : b.toNat ≤ 16 := hsm.2
                    have hget : ({ toList := [b] } : Array UInt8).getD 0 0 = b := rfl
                    rw [hget]
                    cases hk : b.toNat with
                    | zero => omega
                    | succ k =>
                      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
                      have hdiv : (k + 1) / 256 = 0 := by omega
                      have hmod : (k + 1) % 256 = k + 1 := by omega
                      have hlt128 : ¬ (UInt8.ofNat (k + 1)).toNat ≥ 128 := by
                        rw [uint8_ofNat_toNat_mod]; omega
                      have henc : encodeNatLE (k + 1) = [UInt8.ofNat (k + 1)] := by
                        unfold encodeNatLE
                        simp only [hne, ↓reduceDIte, hmod, hdiv]
                        unfold encodeNatLE; simp
                      have hbytes : encodeScriptNumBytes (Int.ofNat (k + 1)) = [UInt8.ofNat (k + 1)] := by
                        simp only [encodeScriptNumBytes, henc, attachSign, hlt128, ↓reduceIte, Bool.false_eq_true]
                      have hbeq : UInt8.ofNat (k + 1) = b := by
                        apply UInt8.eq_of_toBitVec_eq
                        apply BitVec.eq_of_toNat_eq
                        change (k + 1) % 256 = b.toNat
                        omega
                      unfold encodeScriptNum
                      rw [hbytes, hbeq]
                  | cons _ _ => simp at h1
          unfold stepOne stepActive
          simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdata]
        · have hcond : (decide (data.data.getD 0 0 ≥ 1) && decide (data.data.getD 0 0 ≤ 16)) = false := by
            cases hdec1 : decide (data.data.getD 0 0 ≥ 1) <;> cases hdec2 : decide (data.data.getD 0 0 ≤ 16)
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨of_decide_eq_true hdec1, of_decide_eq_true hdec2⟩ hsm
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          have hmin : isMinimalPush (.direct 1) data = true := by
            simp only [isMinimalPush, h1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, hcond,
              Bool.not_false, Bool.and_true, bne_iff_ne, ne_eq]
            exact h81
          unfold stepOne stepActive
          simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
          exact pushChecked_unbounded st hcfg data st.stack
    · simp only [h1, ↓reduceIte]
      by_cases h75 : data.data.size ≤ 75
      · simp only [h75, ↓reduceIte]
        have hmin : isMinimalPush (.direct (UInt8.ofNat data.data.size)) data = true := by
          unfold isMinimalPush
          simp only [beq_iff_eq, h0, ↓reduceIte, h1, uint8_ofNat_toNat_mod]
          omega
        unfold stepOne stepActive
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
        exact pushChecked_unbounded st hcfg data st.stack
      · simp only [h75, ↓reduceIte]
        by_cases h255 : data.data.size ≤ 255
        · simp only [h255, ↓reduceIte]
          have hmin : isMinimalPush .pushData1 data = true := by
            unfold isMinimalPush; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          unfold stepOne stepActive
          simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
          exact pushChecked_unbounded st hcfg data st.stack
        · simp only [h255, ↓reduceIte]
          by_cases h65535 : data.data.size ≤ 65535
          · simp only [h65535, ↓reduceIte]
            have hmin : isMinimalPush .pushData2 data = true := by
              unfold isMinimalPush; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            unfold stepOne stepActive
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
            exact pushChecked_unbounded st hcfg data st.stack
          · simp only [h65535, ↓reduceIte]
            have hmin : isMinimalPush .pushData4 data = true := by
              unfold isMinimalPush; simp only [decide_eq_true_eq]; omega
            unfold stepOne stepActive
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.and_false]
            exact pushChecked_unbounded st hcfg data st.stack

/-! ## Theorem 1: Canonical Range Guard (`fpRange`) & Unchecked Aliasing Counterexample -/

/-- Real `groth16.cash` `fpRange(x)` bytecode: `OP_DUP OP_0 <p> OP_WITHIN OP_VERIFY`. -/
def rangeGuardWithin (p : Int) : Array Opcode :=
  #[.opDup, .push .op0 ByteArray.empty, pushIntOp p, .opWithin, .opVerify]

/-- Explicit `>= 0` and `< p` range-guard bytecode:
    `OP_DUP OP_0 OP_GREATERTHANOREQUAL OP_VERIFY OP_DUP <p> OP_LESSTHAN OP_VERIFY`. -/
def rangeGuardGeLt (p : Int) : Array Opcode :=
  #[.opDup, .push .op0 ByteArray.empty, .opGreaterThanOrEqual, .opVerify,
    .opDup, pushIntOp p, .opLessThan, .opVerify]

/-- **Theorem 1a (`rangeGuardWithin_iff`):**
    Running `OP_DUP OP_0 <p> OP_WITHIN OP_VERIFY` on a minimally-encoded stack item `u`
    succeeds without error (preserving `u :: rest`) **if and only if** `0 ≤ decodeScriptNum u < p`. -/
theorem rangeGuardWithin_iff (p : Int) (u : ByteArray) (hu : isMinimal u = true)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 5) :
    let st := evalOps (rangeGuardWithin p) (u :: rest) tx idx VmConfig.unbounded fuel
    (st.error = none ∧ st.stack = u :: rest) ↔ (0 ≤ decodeScriptNum u ∧ decodeScriptNum u < p) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by omega⟩
  unfold evalOps rangeGuardWithin
  -- Step 1: OP_DUP
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- Step 2: OP_0
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_op0_unbounded _ rfl rfl]
  -- Step 3: pushIntOp p
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  -- Step 4: OP_WITHIN
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hdec0 : decodeNum VmConfig.unbounded ByteArray.empty = .ok 0 := decodeNum_unbounded_encode 0
  rw [decodeNum_unbounded_minimal u hu, hdec0, decodeNum_unbounded_encode p]
  -- Step 5: OP_VERIFY
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
  by_cases hcond : (0 ≤ decodeScriptNum u ∧ decodeScriptNum u < p)
  · have hb : (decide (0 ≤ decodeScriptNum u) && decide (decodeScriptNum u < p)) = true := by
      simp [hcond.1, hcond.2]
    simp only [hb, ↓reduceIte]
    rw [runLoop_done_empty k _ rfl rfl (by simp)]
    simp [hcond]
  · have hb : (decide (0 ≤ decodeScriptNum u) && decide (decodeScriptNum u < p)) = false := by
      cases hd1 : decide (0 ≤ decodeScriptNum u) <;> cases hd2 : decide (decodeScriptNum u < p)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true hd1, of_decide_eq_true hd2⟩ hcond
    simp only [hb, Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error k _ .failedVerify rfl]
    simp [hcond]

/-- **Theorem 1b (`rangeGuardGeLt_iff`):**
    Running `OP_DUP OP_0 OP_GREATERTHANOREQUAL OP_VERIFY OP_DUP <p> OP_LESSTHAN OP_VERIFY`
    succeeds without error (preserving `u :: rest`) **if and only if** `0 ≤ decodeScriptNum u < p`. -/
theorem rangeGuardGeLt_iff (p : Int) (u : ByteArray) (hu : isMinimal u = true)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 8) :
    let st := evalOps (rangeGuardGeLt p) (u :: rest) tx idx VmConfig.unbounded fuel
    (st.error = none ∧ st.stack = u :: rest) ↔ (0 ≤ decodeScriptNum u ∧ decodeScriptNum u < p) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 8 := ⟨fuel - 8, by omega⟩
  unfold evalOps rangeGuardGeLt
  -- Step 1: OP_DUP
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- Step 2: OP_0
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_op0_unbounded _ rfl rfl]
  -- Step 3: OP_GREATERTHANOREQUAL
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp]
  have hdec0 : decodeNum VmConfig.unbounded ByteArray.empty = .ok 0 := decodeNum_unbounded_encode 0
  rw [decodeNum_unbounded_minimal u hu, hdec0]
  -- Step 4: OP_VERIFY
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
  by_cases hge : 0 ≤ decodeScriptNum u
  · have hge' : decide (decodeScriptNum u ≥ 0) = true := decide_eq_true hge
    simp only [hge', ↓reduceIte]
    -- Step 5: OP_DUP
    rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
      executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Step 6: pushIntOp p
    rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
    rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
    -- Step 7: OP_LESSTHAN
    rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
      executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp]
    rw [decodeNum_unbounded_minimal u hu, decodeNum_unbounded_encode p]
    -- Step 8: OP_VERIFY
    rw [runLoop_step_empty k _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
      executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
    by_cases hlt : decodeScriptNum u < p
    · have hlt' : decide (decodeScriptNum u < p) = true := decide_eq_true hlt
      simp only [hlt', ↓reduceIte]
      rw [runLoop_done_empty k _ rfl rfl (by simp)]
      simp [hge, hlt]
    · have hlt' : decide (decodeScriptNum u < p) = false := decide_eq_false hlt
      simp only [hlt', Bool.false_eq_true, ↓reduceIte, fail]
      rw [runLoop_error k _ .failedVerify rfl]
      simp [hlt]
  · have hge' : decide (decodeScriptNum u ≥ 0) = false := decide_eq_false hge
    simp only [hge', Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error (k + 4) _ .failedVerify rfl]
    simp [hge]

/-! ## Theorem 3: Real Groth16 BN254 Field-Arithmetic & G1 On-Curve Kernel Proofs -/

/-- Real `genpow-reconstructed` `fp_mul` bytecode: `OP_MUL <bn254P> OP_MOD`. -/
def fpMulOps : Array Opcode :=
  #[.opMul, pushIntOp bn254P, .opMod]

/-- Real `genpow-reconstructed` `fp_add` bytecode: `OP_ADD <bn254P> OP_MOD`. -/
def fpAddOps : Array Opcode :=
  #[.opAdd, pushIntOp bn254P, .opMod]

/-- Real `genpow-reconstructed` `fp_sub` bytecode: `OP_SUB <bn254P> OP_ADD <bn254P> OP_MOD`. -/
def fpSubOps : Array Opcode :=
  #[.opSub, pushIntOp bn254P, .opAdd, pushIntOp bn254P, .opMod]

/-- Unguarded BN254 G1 on-curve check (no `fpRange`, modeling the pre-fix Oct 2026 pattern).
    Expects `[x, y]` (head = `y`, next = `x`). -/
def unguardedG1OnCurve : Array Opcode :=
  #[ .opDup, .opMul, pushIntOp bn254P, .opMod,
     .opSwap,
     .opDup, .opDup, .opMul, pushIntOp bn254P, .opMod,
     .opMul, pushIntOp bn254P, .opMod,
     .opSmallInt 3, .opAdd, pushIntOp bn254P, .opMod,
     .opNumEqual ]

/-- Guarded BN254 G1 on-curve check (`groth16.cash` line 27–37: `fpRange(x); fpRange(y); y^2 == x^3 + 3`).
    Expects `[x, y]` (head = `y`, next = `x`). -/
def guardedG1OnCurve : Array Opcode :=
  #[ .opDup, .push .op0 ByteArray.empty, pushIntOp bn254P, .opWithin, .opVerify,
     .opSwap,
     .opDup, .push .op0 ByteArray.empty, pushIntOp bn254P, .opWithin, .opVerify,
     .opSwap,
     .opDup, .opMul, pushIntOp bn254P, .opMod,
     .opSwap,
     .opDup, .opDup, .opMul, pushIntOp bn254P, .opMod,
     .opMul, pushIntOp bn254P, .opMod,
     .opSmallInt 3, .opAdd, pushIntOp bn254P, .opMod,
     .opNumEqual ]

theorem bn254P_pos : (0 : Int) < bn254P := by decide
theorem bn254P_ne_zero : bn254P ≠ 0 := by decide

/-- **Theorem 3a (`fpMul_correct`):**
    For **ALL** canonical BN254 field elements `a, b ≥ 0`, executing `fpMulOps`
    (`OP_MUL <bn254P> OP_MOD`) terminates cleanly with top of stack `encodeScriptNum ((a * b) % bn254P)`. -/
theorem fpMul_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 3) :
    let st := evalOps fpMulOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a * b) % bn254P) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  unfold evalOps fpMulOps
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  have hne : (bn254P == 0) = false := beq_false_of_ne bn254P_ne_zero
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hmul : 0 ≤ a * b := Int.mul_nonneg ha hb
  rw [Int.tmod_eq_emod_of_nonneg hmul]
  exact ⟨rfl, rfl⟩

/-- **Theorem 3b (`fpAdd_correct`):**
    For **ALL** canonical BN254 field elements `a, b ≥ 0`, executing `fpAddOps`
    (`OP_ADD <bn254P> OP_MOD`) terminates cleanly with top of stack `encodeScriptNum ((a + b) % bn254P)`. -/
theorem fpAdd_correct (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 3) :
    let st := evalOps fpAddOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a + b) % bn254P) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  unfold evalOps fpAddOps
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  have hne : (bn254P == 0) = false := beq_false_of_ne bn254P_ne_zero
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hadd : 0 ≤ a + b := Int.add_nonneg ha hb
  rw [Int.tmod_eq_emod_of_nonneg hadd]
  exact ⟨rfl, rfl⟩

/-- **Theorem 3c (`fpSub_correct`):**
    For **ALL** canonical BN254 field elements `0 ≤ a` and `b < bn254P`, executing
    `fpSubOps` (`OP_SUB <bn254P> OP_ADD <bn254P> OP_MOD`) terminates cleanly with top of stack
    `encodeScriptNum ((a - b + bn254P) % bn254P)` (always in `[0, bn254P)`). -/
theorem fpSub_correct (a b : Int) (ha : 0 ≤ a) (hb : b < bn254P)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 5) :
    let st := evalOps fpSubOps (encodeScriptNum b :: encodeScriptNum a :: rest) tx idx VmConfig.unbounded fuel
    st.error = none ∧ st.stack = encodeScriptNum ((a - b + bn254P) % bn254P) :: rest := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by omega⟩
  unfold evalOps fpSubOps
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp,
    decodeNum_unbounded_encode, encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive,
    executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode,
    encodeNumChecked_unbounded]
  have hne : (bn254P == 0) = false := beq_false_of_ne bn254P_ne_zero
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hnn : 0 ≤ a - b + bn254P := by omega
  rw [Int.tmod_eq_emod_of_nonneg hnn]
  exact ⟨rfl, rfl⟩

/-- Symbolic evaluation of `unguardedG1OnCurve` for arbitrary non-negative `x, y : Int`. -/
theorem unguardedG1OnCurve_eval (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 18) :
    evalOps unguardedG1OnCurve [encodeScriptNum y, encodeScriptNum x] tx idx VmConfig.unbounded fuel =
      { ops := unguardedG1OnCurve
        ip := 18
        codeSep := 0
        stack := [encodeBool ((y * y) % bn254P == (x * x * x + 3) % bn254P)]
        altStack := []
        controlStack := []
        fnTable := []
        tx := tx
        inputIndex := idx
        cfg := VmConfig.unbounded
        error := none } := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 18 := ⟨fuel - 18, by omega⟩
  have hne : (bn254P == 0) = false := beq_false_of_ne bn254P_ne_zero
  have hy2 : 0 ≤ y * y := Int.mul_nonneg hy hy
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx2m : 0 ≤ (x * x) % bn254P := Int.emod_nonneg (x * x) bn254P_ne_zero
  have hx3 : 0 ≤ x * ((x * x) % bn254P) := Int.mul_nonneg hx hx2m
  have hx3m : 0 ≤ (x * ((x * x) % bn254P)) % bn254P := Int.emod_nonneg _ bn254P_ne_zero
  have hx3p3 : 0 ≤ (x * ((x * x) % bn254P)) % bn254P + Int.ofNat 3 :=
    Int.add_nonneg hx3m (by decide)
  unfold evalOps unguardedG1OnCurve
  -- 0..17
  rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
  rw [Int.tmod_eq_emod_of_nonneg hy2]
  rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
  rw [Int.tmod_eq_emod_of_nonneg hx2]
  rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
  rw [Int.tmod_eq_emod_of_nonneg hx3]
  rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
  rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
  rw [Int.tmod_eq_emod_of_nonneg hx3p3]
  rw [runLoop_step_empty k _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp, decodeNum_unbounded_encode]
  rw [runLoop_done_empty k _ rfl rfl (by simp)]
  have hmodEq : ((x * ((x * x) % bn254P)) % bn254P + Int.ofNat 3) % bn254P = (x * x * x + 3) % bn254P := by
    change ((x * ((x * x) % bn254P)) % bn254P + 3) % bn254P = (x * x * x + 3) % bn254P
    have h1 : (x * ((x * x) % bn254P)) % bn254P = (x * x * x) % bn254P := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_assoc]
    rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [hmodEq]

/-- **Theorem 3d (`groth16_g1OnCurve_iff`):**
    For **ALL** integers `x, y : Int`, the guarded BN254 G1 on-curve check bytecode
    (`guardedG1OnCurve`) cleanly accepts `[encodeScriptNum y, encodeScriptNum x]`
    **if and only if** `x, y ∈ [0, bn254P)` AND `y² ≡ x³ + 3 (mod bn254P)`. -/
theorem groth16_g1OnCurve_iff (x y : Int) (tx : Tx) (idx : Nat) (fuel : Nat) (hfuel : fuel ≥ 30) :
    isCleanAccept (evalOps guardedG1OnCurve [encodeScriptNum y, encodeScriptNum x] tx idx VmConfig.unbounded fuel) = true
      ↔ (0 ≤ x ∧ x < bn254P ∧ 0 ≤ y ∧ y < bn254P ∧ (y * y) % bn254P = (x * x * x + 3) % bn254P) := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 30 := ⟨fuel - 30, by omega⟩
  have hdec0 : decodeNum VmConfig.unbounded ByteArray.empty = .ok 0 := decodeNum_unbounded_encode 0
  have hne : (bn254P == 0) = false := beq_false_of_ne bn254P_ne_zero
  unfold evalOps guardedG1OnCurve
  -- 0..4: rangeGuardWithin on y
  rw [runLoop_step_empty (k + 29) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [runLoop_step_empty (k + 28) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [stepOne_op0_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 27) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
  rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
  rw [runLoop_step_empty (k + 26) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, hdec0]
  rw [runLoop_step_empty (k + 25) _ rfl rfl (by simp)]
  simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
  by_cases hy : (0 ≤ y ∧ y < bn254P)
  · have hby : (decide (0 ≤ y) && decide (y < bn254P)) = true := by simp [hy.1, hy.2]
    simp only [hby, ↓reduceIte]
    -- 5: OP_SWAP
    rw [runLoop_step_empty (k + 24) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- 6..10: rangeGuardWithin on x
    rw [runLoop_step_empty (k + 23) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [runLoop_step_empty (k + 22) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [stepOne_op0_unbounded _ rfl rfl]
    rw [runLoop_step_empty (k + 21) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
    rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
    rw [runLoop_step_empty (k + 20) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, hdec0]
    rw [runLoop_step_empty (k + 19) _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool]
    by_cases hx : (0 ≤ x ∧ x < bn254P)
    · have hbx : (decide (0 ≤ x) && decide (x < bn254P)) = true := by simp [hx.1, hx.2]
      simp only [hbx, ↓reduceIte]
      -- 11: OP_SWAP
      rw [runLoop_step_empty (k + 18) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- 12..29: exact G1 on-curve check
      have hy2 : 0 ≤ y * y := Int.mul_nonneg hy.1 hy.1
      have hx2 : 0 ≤ x * x := Int.mul_nonneg hx.1 hx.1
      have hx2m : 0 ≤ (x * x) % bn254P := Int.emod_nonneg (x * x) bn254P_ne_zero
      have hx3 : 0 ≤ x * ((x * x) % bn254P) := Int.mul_nonneg hx.1 hx2m
      have hx3m : 0 ≤ (x * ((x * x) % bn254P)) % bn254P := Int.emod_nonneg _ bn254P_ne_zero
      have hx3p3 : 0 ≤ (x * ((x * x) % bn254P)) % bn254P + Int.ofNat 3 :=
    Int.add_nonneg hx3m (by decide)
      rw [runLoop_step_empty (k + 17) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runLoop_step_empty (k + 16) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
      rw [runLoop_step_empty (k + 15) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
      rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
      rw [runLoop_step_empty (k + 14) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
      rw [Int.tmod_eq_emod_of_nonneg hy2]
      rw [runLoop_step_empty (k + 13) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runLoop_step_empty (k + 12) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runLoop_step_empty (k + 11) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runLoop_step_empty (k + 10) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
      rw [runLoop_step_empty (k + 9) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
      rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
      rw [runLoop_step_empty (k + 8) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
      rw [Int.tmod_eq_emod_of_nonneg hx2]
      rw [runLoop_step_empty (k + 7) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
      rw [runLoop_step_empty (k + 6) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
      rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
      rw [runLoop_step_empty (k + 5) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
      rw [Int.tmod_eq_emod_of_nonneg hx3]
      rw [runLoop_step_empty (k + 4) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [runLoop_step_empty (k + 3) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryNumOp, decodeNum_unbounded_encode, encodeNumChecked_unbounded]
      rw [runLoop_step_empty (k + 2) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, pushIntOp]
      rw [stepOne_pushBytesOp_unbounded _ rfl rfl]
      rw [runLoop_step_empty (k + 1) _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, encodeNumChecked_unbounded, hne]
      rw [Int.tmod_eq_emod_of_nonneg hx3p3]
      rw [runLoop_step_empty k _ rfl rfl (by simp)]
      simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp, decodeNum_unbounded_encode]
      rw [runLoop_done_empty k _ rfl rfl (by simp)]
      have hmodEq : ((x * ((x * x) % bn254P)) % bn254P + Int.ofNat 3) % bn254P = (x * x * x + 3) % bn254P := by
        change ((x * ((x * x) % bn254P)) % bn254P + 3) % bn254P = (x * x * x + 3) % bn254P
        have h1 : (x * ((x * x) % bn254P)) % bn254P = (x * x * x) % bn254P := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_assoc]
        rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [hmodEq]
      simp [isCleanAccept, toBool_encodeBool, hx.1, hx.2, hy.1, hy.2]
    · have hbx : (decide (0 ≤ x) && decide (x < bn254P)) = false := by
        cases hd1 : decide (0 ≤ x) <;> cases hd2 : decide (x < bn254P)
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨of_decide_eq_true hd1, of_decide_eq_true hd2⟩ hx
      simp only [hbx, Bool.false_eq_true, ↓reduceIte, fail]
      rw [runLoop_error (k + 19) _ .failedVerify rfl]
      simp only [isCleanAccept, Bool.false_eq_true, false_iff]
      intro h; exact hx ⟨h.1, h.2.1⟩
  · have hby : (decide (0 ≤ y) && decide (y < bn254P)) = false := by
      cases hd1 : decide (0 ≤ y) <;> cases hd2 : decide (y < bn254P)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true hd1, of_decide_eq_true hd2⟩ hy
    simp only [hby, Bool.false_eq_true, ↓reduceIte, fail]
    rw [runLoop_error (k + 25) _ .failedVerify rfl]
    simp only [isCleanAccept, Bool.false_eq_true, false_iff]
    intro h; exact hy ⟨h.2.2.1, h.2.2.2.1⟩

/-- **Theorem 1c (`unguarded_mod_malleability_counterexample` — Historical Oct 2026 `bch-groth16-singleton` bug):**
    The unguarded BN254 G1 check **ACCEPTS** the non-canonical forged point `(1 + bn254P, 2)`
    (which violates `x < bn254P`), whereas `guardedG1OnCurve` **REJECTS** `(1 + bn254P, 2)` and
    **ACCEPTS** canonical `(1, 2)`. -/
theorem unguarded_mod_malleability_counterexample (tx : Tx) (idx : Nat) :
    isCleanAccept (evalOps unguardedG1OnCurve [encodeScriptNum 2, encodeScriptNum (1 + bn254P)] tx idx VmConfig.unbounded 50) = true ∧
    isCleanAccept (evalOps guardedG1OnCurve [encodeScriptNum 2, encodeScriptNum (1 + bn254P)] tx idx VmConfig.unbounded 50) = false ∧
    isCleanAccept (evalOps guardedG1OnCurve [encodeScriptNum 2, encodeScriptNum 1] tx idx VmConfig.unbounded 50) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : (0 : Int) ≤ 1 + bn254P := by decide
    rw [unguardedG1OnCurve_eval (1 + bn254P) 2 hpos (by decide) tx idx 50 (by decide)]
    have hcurve : (2 * 2) % bn254P = ((1 + bn254P) * (1 + bn254P) * (1 + bn254P) + 3) % bn254P := by decide
    rw [hcurve]
    simp [isCleanAccept, toBool_encodeBool]
  · cases h : isCleanAccept (evalOps guardedG1OnCurve [encodeScriptNum 2, encodeScriptNum (1 + bn254P)] tx idx VmConfig.unbounded 50) with
    | false => rfl
    | true =>
      have hspec := (groth16_g1OnCurve_iff (1 + bn254P) 2 tx idx 50 (by decide)).mp h
      have hnot : ¬ (1 + bn254P < bn254P) := by decide
      exact absurd hspec.2.1 hnot
  · exact (groth16_g1OnCurve_iff 1 2 tx idx 50 (by decide)).mpr (by decide)

/-! ## Theorem 2: Multi-Input Covenant Pinning (`GRAPH` & `whir-m1-v2` `R.hex`) + Forgery Counterexample -/

/-- Build the unrolled covenant-pinning prefix checking:
    `OP_TXINPUTCOUNT <N> OP_NUMEQUALVERIFY` followed by
    `<k> OP_UTXOBYTECODE <L_k> OP_EQUALVERIFY` for every `k < N` (modeled on `bn-native-sound` `GRAPH`). -/
def pinInputsLoop (k : Nat) : List ByteArray → List Opcode
  | [] => []
  | L :: rest =>
    [pushIntOp (Int.ofNat k), .opUtxoBytecode, pushBytesOp L, .opEqualVerify] ++ pinInputsLoop (k + 1) rest

def covenantPinPrefix (targets : List ByteArray) : Array Opcode :=
  ([.opTxInputCount, pushIntOp (Int.ofNat targets.length), .opNumEqualVerify] ++ pinInputsLoop 0 targets).toArray

/-- Helper: stepping through `pinInputsLoop` inside a larger opcode array forces
    every `sourceOutputs[k + j]!.lockingBytecode = targets[j]` whenever `runLoop` succeeds! -/
theorem pinInputsLoop_forces (targets : List ByteArray) (k : Nat)
    (ops : Array Opcode) (base : Nat) (st : VmState) (fuel : Nat)
    (hops : st.ops = ops) (hip : st.ip = base) (herr : st.error = none)
    (hctrl : st.controlStack = []) (hcfg : st.cfg = VmConfig.unbounded)
    (hslice : ∀ j (hj : j < (pinInputsLoop k targets).length),
      ∃ hlt : base + j < ops.size, ops[base + j]'hlt = (pinInputsLoop k targets)[j]'hj)
    (hok : (runLoop fuel st).error = none) :
    ∀ j (hj : j < targets.length),
      ∃ hlt : k + j < st.tx.sourceOutputs.size,
        (st.tx.sourceOutputs[k + j]'hlt).lockingBytecode = targets[j]'hj := by
  induction targets generalizing k base st fuel with
  | nil =>
    intro j hj; cases hj
  | cons L rest ih =>
    have hlen4 : 4 ≤ (pinInputsLoop k (L :: rest)).length := by simp [pinInputsLoop]
    obtain ⟨hb0, ho0⟩ := hslice 0 (by omega)
    obtain ⟨hb1, ho1⟩ := hslice 1 (by omega)
    obtain ⟨hb2, ho2⟩ := hslice 2 (by omega)
    obtain ⟨hb3, ho3⟩ := hslice 3 (by omega)
    simp only [pinInputsLoop, List.cons_append, List.getElem_cons_zero,
      List.getElem_cons_succ] at ho0 ho1 ho2 ho3
    cases fuel with
    | zero =>
      exfalso
      rw [runLoop.eq_def, herr, unwindFrames_empty st hctrl] at hok
      have hlt : st.ip < st.ops.size := by rw [hip, hops]; simpa using hb0
      simp [hlt, fail] at hok
    | succ f1 =>
      have needFuel0 : ∀ (s : VmState), s.error = none → s.controlStack = [] → s.ip < s.ops.size →
          (runLoop 0 s).error = none → False := by
        intro s he hc hip h
        rw [runLoop.eq_def, he, unwindFrames_empty s hc] at h
        simp [hip, fail] at h
      rw [runLoop_step_empty f1 st herr hctrl (by rw [hip, hops]; simpa using hb0)] at hok
      have hop0 : st.ops[st.ip]'(by rw [hip, hops]; simpa using hb0) = pushIntOp (Int.ofNat k) := by
        subst hops hip; simpa using ho0
      rw [hop0] at hok
      unfold pushIntOp at hok
      rw [stepOne_pushBytesOp_unbounded st hcfg hctrl] at hok
      cases f1 with
      | zero => exact absurd hok (needFuel0 _ herr hctrl (by rw [hip, hops]; exact hb1))
      | succ f2 =>
        rw [runLoop_step_empty f2 { st with stack := encodeScriptNum (Int.ofNat k) :: st.stack, ip := st.ip + 1 } herr hctrl (by rw [hip, hops]; exact hb1)] at hok
        have hop1 : st.ops[st.ip + 1]'(by rw [hip, hops]; exact hb1) = .opUtxoBytecode := by
          subst hops hip; exact ho1
        rw [hop1] at hok
        have hact : executionIsActive st.controlStack = true := by rw [hctrl]; rfl
        simp only [stepOne, stepActive] at hok
        rw [hact, hcfg, decodeNum_unbounded_encode] at hok
        have hknneg : ¬ ((Int.ofNat k) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
        simp only [Bool.not_true, Bool.false_eq_true, hknneg, ↓reduceIte] at hok
        have htoNat : (Int.ofNat k).toNat = k := rfl
        rw [htoNat] at hok
        cases hutxo : st.tx.sourceOutputs[k]? with
        | none =>
          exfalso
          simp only [hutxo, fail] at hok
          rw [runLoop_error f2 _ .invalidUtxoIndex rfl] at hok
          simp at hok
        | some u =>
          simp only [hutxo] at hok
          rw [pushChecked_unbounded _ rfl] at hok
          cases f2 with
          | zero => exact absurd hok (needFuel0 _ herr hctrl (by rw [hip, hops]; exact hb2))
          | succ f3 =>
            rw [runLoop_step_empty f3 { st with stack := u.lockingBytecode :: st.stack, ip := st.ip + 1 + 1, cfg := VmConfig.unbounded } herr hctrl (by rw [hip, hops]; exact hb2)] at hok
            have hop2 : st.ops[st.ip + 1 + 1]'(by rw [hip, hops]; exact hb2) = pushBytesOp L := by
              subst hops hip; exact ho2
            rw [hop2] at hok
            rw [stepOne_pushBytesOp_unbounded { st with stack := u.lockingBytecode :: st.stack, ip := st.ip + 1 + 1, cfg := VmConfig.unbounded } rfl hctrl] at hok
            cases f3 with
            | zero => exact absurd hok (needFuel0 _ herr hctrl (by rw [hip, hops]; exact hb3))
            | succ f4 =>
              rw [runLoop_step_empty f4 { st with stack := L :: u.lockingBytecode :: st.stack, ip := st.ip + 1 + 1 + 1, cfg := VmConfig.unbounded } herr hctrl (by rw [hip, hops]; exact hb3)] at hok
              have hop3 : st.ops[st.ip + 1 + 1 + 1]'(by rw [hip, hops]; exact hb3) = .opEqualVerify := by
                subst hops hip; exact ho3
              rw [hop3] at hok
              simp only [stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              cases heqB : (u.lockingBytecode == L) with
              | false =>
                exfalso
                simp only [heqB, Bool.false_eq_true, ↓reduceIte, fail] at hok
                rw [runLoop_error f4 _ .failedVerify rfl] at hok
                simp at hok
              | true =>
                simp only [heqB, ↓reduceIte] at hok
                have hLockEq : u.lockingBytecode = L := eq_of_beq heqB
                have hkl : k < st.tx.sourceOutputs.size := by
                  cases hdec : decide (k < st.tx.sourceOutputs.size) with
                  | true => exact of_decide_eq_true hdec
                  | false =>
                    have hge : st.tx.sourceOutputs.size ≤ k := Nat.le_of_not_lt (of_decide_eq_false hdec)
                    rw [Array.getElem?_eq_none hge] at hutxo
                    cases hutxo
                have huEq : st.tx.sourceOutputs[k]'hkl = u := by
                  have hsome := Array.getElem?_eq_getElem hkl
                  rw [hsome] at hutxo
                  exact Option.some.inj hutxo
                have hrest := ih (k + 1) (base + 4) { st with ip := st.ip + 1 + 1 + 1 + 1, cfg := VmConfig.unbounded } f4 hops (by simp [hip]) herr hctrl rfl
                  (fun j hj => by
                    have hj4 : j + 4 < (pinInputsLoop k (L :: rest)).length := by
                      simp only [pinInputsLoop, List.cons_append, List.nil_append, List.length_cons]; omega
                    obtain ⟨hlt, heq⟩ := hslice (j + 4) hj4
                    refine ⟨by omega, ?_⟩
                    have hidx : base + 4 + j = base + (j + 4) := by omega
                    simp only [hidx]
                    rw [heq]
                    simp [pinInputsLoop, List.cons_append])
                  hok
                intro j hj
                cases j with
                | zero =>
                  refine ⟨by simpa using hkl, ?_⟩
                  simpa [huEq] using hLockEq
                | succ j' =>
                  have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                  obtain ⟨hlt', heq'⟩ := hrest j' hj'
                  dsimp only at hlt' heq'
                  refine ⟨by omega, ?_⟩
                  have hidx : k + (j' + 1) = k + 1 + j' := by omega
                  simp only [hidx]
                  exact heq'

/-- Helper: if `evalOps (covenantPinPrefix targets ++ suffix)` completes with `error = none`,
    then `tx.inputs.size = targets.length` and every `sourceOutputs[k].lockingBytecode = targets[k]`. -/
theorem covenantPinPrefix_sound (targets : List ByteArray) (suffix : Array Opcode)
    (initStack : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat)
    (hok : (evalOps (covenantPinPrefix targets ++ suffix) initStack tx idx VmConfig.unbounded fuel).error = none) :
    tx.inputs.size = targets.length ∧
    ∀ k (hk : k < targets.length),
      ∃ hlt : k < tx.sourceOutputs.size,
        (tx.sourceOutputs[k]'hlt).lockingBytecode = targets[k]'hk := by
  unfold evalOps at hok
  let ops := covenantPinPrefix targets ++ suffix
  change (runLoop fuel { ops := ops, ip := 0, codeSep := 0, stack := initStack, altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := VmConfig.unbounded, error := none }).error = none at hok
  have hpreLen : 3 + (pinInputsLoop 0 targets).length ≤ ops.size := by
    simp [ops, covenantPinPrefix, Array.size_append]; omega
  have h0 : 0 < ops.size := by omega
  have h1 : 1 < ops.size := by omega
  have h2 : 2 < ops.size := by omega
  have hop0 : ops[0]'h0 = .opTxInputCount := by
    simp [ops, covenantPinPrefix, Array.getElem_append_left (by simp [covenantPinPrefix] : 0 < (covenantPinPrefix targets).size)]
  have hop1 : ops[1]'h1 = pushIntOp (Int.ofNat targets.length) := by
    simp [ops, covenantPinPrefix, Array.getElem_append_left (by simp [covenantPinPrefix] : 1 < (covenantPinPrefix targets).size)]
  have hop2 : ops[2]'h2 = .opNumEqualVerify := by
    simp [ops, covenantPinPrefix, Array.getElem_append_left (by simp [covenantPinPrefix] : 2 < (covenantPinPrefix targets).size)]
  cases fuel with
  | zero =>
    exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h0, fail] at hok
  | succ f1 =>
    rw [runLoop_step_empty f1 _ rfl rfl h0, hop0] at hok
    simp only [stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases f1 with
    | zero =>
      exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h1, fail] at hok
    | succ f2 =>
      rw [runLoop_step_empty f2 _ rfl rfl h1, hop1] at hok
      unfold pushIntOp at hok
      rw [stepOne_pushBytesOp_unbounded _ rfl rfl] at hok
      cases f2 with
      | zero =>
        exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h2, fail] at hok
      | succ f3 =>
        rw [runLoop_step_empty f3 _ rfl rfl h2, hop2] at hok
        simp only [stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          decodeNum_unbounded_encode] at hok
        cases heqLen : ((Int.ofNat tx.inputs.size) == (Int.ofNat targets.length)) with
        | false =>
          exfalso
          simp only [heqLen, Bool.false_eq_true, ↓reduceIte, fail] at hok
          rw [runLoop_error f3 _ .failedVerify rfl] at hok
          simp at hok
        | true =>
          simp only [heqLen, ↓reduceIte] at hok
          have hLenEq : tx.inputs.size = targets.length :=
            Int.ofNat.inj (eq_of_beq heqLen)
          refine ⟨hLenEq, ?_⟩
          have hslice : ∀ j (hj : j < (pinInputsLoop 0 targets).length),
              ∃ hlt : 3 + j < ops.size, ops[3 + j]'hlt = (pinInputsLoop 0 targets)[j]'hj := by
            intro j hj
            have hltP : 3 + j < (covenantPinPrefix targets).size := by
              simp [covenantPinPrefix]; omega
            refine ⟨by omega, ?_⟩
            rw [Array.getElem_append_left hltP]
            have hidx : 3 + j = j + 1 + 1 + 1 := by omega
            simp only [covenantPinPrefix, List.getElem_toArray, List.cons_append, List.nil_append,
              hidx, List.getElem_cons_succ]
          have hloop := pinInputsLoop_forces targets 0 ops 3 _ f3 rfl rfl rfl rfl rfl hslice hok
          intro k hk
          simpa using hloop k hk

/-- **Theorem 2a (`covenantPin_forces_all_inputs`):**
    Universally quantified over **ALL** adversarial transactions `tx : Tx` and unlocking scripts!
    If Input 0 is a P2S input whose locking bytecode decodes to `covenantPinPrefix targets ++ suffix`,
    and `AcceptsTx tx VmConfig.unbounded fuel` holds, then:
    1. `tx.inputs.size = targets.length` and `tx.sourceOutputs.size = targets.length` (no dropped/extra inputs),
    2. Every input `k < targets.length` has exact locking bytecode `targets[k]` (no swapped or `OP_1` filler input!),
    3. Every single verifier script `L_0 .. L_{N-1}` executed and cleanly accepted on `tx` (`InputAccepts tx k`). -/
theorem covenantPin_forces_all_inputs (targets : List ByteArray) (suffix : Array Opcode)
    (tx : Tx) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hNotP2SH : ∀ u, tx.sourceOutputs[0]? = some u → isP2SH32 u.lockingBytecode = none)
    (hInput0Lock : ∀ u, tx.sourceOutputs[0]? = some u →
      decodeBytecode u.lockingBytecode = some (covenantPinPrefix targets ++ suffix))
    (hAcc : AcceptsTx tx VmConfig.unbounded fuel) :
    tx.inputs.size = targets.length ∧
    tx.sourceOutputs.size = targets.length ∧
    (∀ k (hk : k < targets.length),
      ∃ hlt : k < tx.sourceOutputs.size,
        (tx.sourceOutputs[k]'hlt).lockingBytecode = targets[k]'hk) ∧
    (∀ k, k < targets.length → InputAccepts tx k VmConfig.unbounded fuel) := by
  obtain ⟨hSizeEq, hAllAcc⟩ := hAcc
  have hAcc0 := hAllAcc 0 h0pos
  unfold InputAccepts evalInput at hAcc0
  have hIn0 : ∃ inp, tx.inputs[0]? = some inp :=
    ⟨tx.inputs[0]'h0pos, Array.getElem?_eq_getElem h0pos⟩
  have hOut0Pos : 0 < tx.sourceOutputs.size := by omega
  have hOut0 : ∃ u, tx.sourceOutputs[0]? = some u :=
    ⟨tx.sourceOutputs[0]'hOut0Pos, Array.getElem?_eq_getElem hOut0Pos⟩
  obtain ⟨inp, hInp⟩ := hIn0
  obtain ⟨u, hU⟩ := hOut0
  rw [hInp, hU] at hAcc0
  simp only at hAcc0
  cases hdecU : decodeBytecode inp.unlockingBytecode with
  | none =>
    rw [hdecU] at hAcc0; simp at hAcc0
  | some uOps =>
    rw [hdecU] at hAcc0
    have hreq : VmConfig.unbounded.requirePushOnlyUnlocking = true := rfl
    rw [hreq] at hAcc0
    simp only [Bool.true_and] at hAcc0
    cases hpush : (!allPushOnly uOps) with
    | true =>
      rw [hpush] at hAcc0; simp at hAcc0
    | false =>
      rw [hpush] at hAcc0
      simp only [Bool.false_eq_true, ↓reduceIte] at hAcc0
      cases hErrU : (evalOps uOps [] tx 0 VmConfig.unbounded fuel).error with
      | some e =>
        simp [hErrU] at hAcc0
      | none =>
        simp only [hErrU] at hAcc0
        rw [hNotP2SH u hU] at hAcc0
        simp only [evalScript, hInput0Lock u hU] at hAcc0
        have hLockErr : (evalOps (covenantPinPrefix targets ++ suffix)
            (evalOps uOps [] tx 0 VmConfig.unbounded fuel).stack tx 0 VmConfig.unbounded fuel).error = none := by
          cases hle : (evalOps (covenantPinPrefix targets ++ suffix)
              (evalOps uOps [] tx 0 VmConfig.unbounded fuel).stack tx 0 VmConfig.unbounded fuel).error with
          | none => rfl
          | some e =>
            simp [hle] at hAcc0
        obtain ⟨hLenEq, hAllLocked⟩ := covenantPinPrefix_sound targets suffix
          (evalOps uOps [] tx 0 VmConfig.unbounded fuel).stack tx 0 fuel hLockErr
        refine ⟨hLenEq, by omega, hAllLocked, ?_⟩
        intro k hk
        exact hAllAcc k (by omega)

/-- Exact 15-opcode self-pinning loop prefix from **`whir-m1-v2/code/R.hex`**:
    `OP_TXINPUTCOUNT OP_6 OP_NUMEQUALVERIFY OP_0 OP_BEGIN OP_DUP OP_UTXOBYTECODE OP_ACTIVEBYTECODE OP_EQUALVERIFY OP_1ADD OP_DUP OP_6 OP_NUMEQUAL OP_UNTIL OP_DROP` -/
def whirRPinPrefix : Array Opcode :=
  #[ .opTxInputCount, .opSmallInt 6, .opNumEqualVerify,
     .push .op0 ByteArray.empty,
     .opBegin,
       .opDup, .opUtxoBytecode, .opActiveBytecode, .opEqualVerify,
       .op1Add, .opDup, .opSmallInt 6, .opNumEqual,
     .opUntil,
     .opDrop ]

/-- One iteration of `whirRPinPrefix`'s `OP_BEGIN .. OP_UNTIL` loop for `i ∈ {0..5}`. -/
theorem whirR_loop_iter (ops : Array Opcode) (i : Nat) (hi : i < 6)
    (rest : List ByteArray) (tx : Tx) (idx : Nat) (fuel : Nat)
    (hpre : ∀ j (hj : j < 15), ∃ hlt : j < ops.size, ops[j]'hlt = whirRPinPrefix[j]'hj)
    (hok : (runLoop fuel {
        ops := ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: rest,
        altStack := [], controlStack := [.loop 4 false],
        fnTable := [], tx := tx, inputIndex := idx,
        cfg := VmConfig.unbounded, error := none }).error = none) :
    (∃ hlt : i < tx.sourceOutputs.size,
      (tx.sourceOutputs[i]'hlt).lockingBytecode = encodeBytecode ops) ∧
    (∀ (_ : i + 1 < 6), ∃ f',
      (runLoop f' {
        ops := ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat (i + 1)) :: rest,
        altStack := [], controlStack := [.loop 4 false],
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
    rw [runLoop.eq_def, he, hunw st hc]
    simp [hip]
  have needFuel : ∀ (st : VmState) (he : st.error = none) (hc : st.controlStack = [.loop 4 false])
      (hip : st.ip < st.ops.size), (runLoop 0 st).error = none → False := by
    intro st he hc hip h
    rw [runLoop.eq_def, he, hunw st hc] at h
    simp [hip, fail] at h
  obtain ⟨h5, ho5⟩ := hpre 5 (by decide)
  obtain ⟨h6, ho6⟩ := hpre 6 (by decide)
  obtain ⟨h7, ho7⟩ := hpre 7 (by decide)
  obtain ⟨h8, ho8⟩ := hpre 8 (by decide)
  obtain ⟨h9, ho9⟩ := hpre 9 (by decide)
  obtain ⟨h10, ho10⟩ := hpre 10 (by decide)
  obtain ⟨h11, ho11⟩ := hpre 11 (by decide)
  obtain ⟨h12, ho12⟩ := hpre 12 (by decide)
  obtain ⟨h13, ho13⟩ := hpre 13 (by decide)
  -- 5: OP_DUP
  cases fuel with | zero => exact absurd hok (needFuel _ rfl rfl h5) | succ f1 =>
  rw [stepL f1 _ rfl rfl h5, ho5] at hok
  simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  -- 6: OP_UTXOBYTECODE
  cases f1 with | zero => exact absurd hok (needFuel _ rfl rfl h6) | succ f2 =>
  rw [stepL f2 _ rfl rfl h6, ho6] at hok
  simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hok
  have hinneg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg i)
  simp only [hinneg, ↓reduceIte] at hok
  have htoNat : (Int.ofNat i).toNat = i := rfl
  rw [htoNat] at hok
  cases hutxo : tx.sourceOutputs[i]? with
  | none =>
    simp only [hutxo, fail] at hok
    rw [runLoop_error f2 _ .invalidUtxoIndex rfl] at hok
    simp at hok
  | some u =>
    simp only [hutxo] at hok
    rw [pushChecked_unbounded _ rfl] at hok
    -- 7: OP_ACTIVEBYTECODE
    cases f2 with | zero => exact absurd hok (needFuel _ rfl rfl h7) | succ f3 =>
    rw [stepL f3 _ rfl rfl h7, ho7] at hok
    simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
      stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    rw [pushChecked_unbounded _ rfl] at hok
    have hextr : ops.extract 0 ops.size = ops := Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    rw [hextr] at hok
    -- 8: OP_EQUALVERIFY
    cases f3 with | zero => exact absurd hok (needFuel _ rfl rfl h8) | succ f4 =>
    rw [stepL f4 _ rfl rfl h8, ho8] at hok
    simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
      stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    cases heqB : (u.lockingBytecode == encodeBytecode ops) with
    | false =>
      simp only [heqB, Bool.false_eq_true, ↓reduceIte, fail] at hok
      rw [runLoop_error f4 _ .failedVerify rfl] at hok
      simp at hok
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
      refine ⟨⟨hil, by rw [huEq]; exact hLockEq⟩, ?_⟩
      intro hnext
      -- 9: OP_1ADD
      cases f4 with | zero => exact absurd hok (needFuel _ rfl rfl h9) | succ f5 =>
      rw [stepL f5 _ rfl rfl h9, ho9] at hok
      simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, unaryNumOp,
        decodeNum_unbounded_encode, encodeNumChecked_unbounded] at hok
      -- 10: OP_DUP
      cases f5 with | zero => exact absurd hok (needFuel _ rfl rfl h10) | succ f6 =>
      rw [stepL f6 _ rfl rfl h10, ho10] at hok
      simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      -- 11: OP_6
      cases f6 with | zero => exact absurd hok (needFuel _ rfl rfl h11) | succ f7 =>
      rw [stepL f7 _ rfl rfl h11, ho11] at hok
      simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      -- 12: OP_NUMEQUAL
      cases f7 with | zero => exact absurd hok (needFuel _ rfl rfl h12) | succ f8 =>
      rw [stepL f8 _ rfl rfl h12, ho12] at hok
      simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, binaryCmpOp,
        decodeNum_unbounded_encode] at hok
      -- 13: OP_UNTIL
      cases f8 with | zero => exact absurd hok (needFuel _ rfl rfl h13) | succ f9 =>
      rw [stepL f9 _ rfl rfl h13, ho13] at hok
      simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
        stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, toBool_encodeBool] at hok
      have hne6 : ((Int.ofNat i + 1) == Int.ofNat 6) = false := by
        apply beq_false_of_ne
        intro h; simp only [Int.ofNat_eq_natCast] at h; omega
      simp only [hne6, Bool.false_eq_true, ↓reduceIte] at hok
      have haddEq : Int.ofNat i + 1 = Int.ofNat (i + 1) := by simp [Int.ofNat_eq_natCast]
      rw [haddEq] at hok
      exact ⟨f9, hok⟩

/-- **Theorem 2b (`whir_R_loop_pinning`):**
    Proven directly on the **exact `OP_BEGIN .. OP_UNTIL` 6-input self-pinning loop** of
    `whir-m1-v2/code/R.hex`!
    For ANY adversarial transaction `tx : Tx`, if Input 0 runs `ops = whirRPinPrefix ++ suffix`
    (with `L = encodeBytecode ops`) and `AcceptsTx tx VmConfig.unbounded fuel` holds, then:
    1. `tx.inputs.size = 6` and `tx.sourceOutputs.size = 6`,
    2. For ALL `k < 6`: `(tx.sourceOutputs[k]!).lockingBytecode = L` (every input runs the exact same covenant `R`),
    3. For ALL `k < 6`: `InputAccepts tx k VmConfig.unbounded fuel`! -/
theorem whir_R_loop_pinning (suffix : Array Opcode) (tx : Tx) (fuel : Nat)
    (h0pos : 0 < tx.inputs.size)
    (hNotP2SH : ∀ u, tx.sourceOutputs[0]? = some u → isP2SH32 u.lockingBytecode = none)
    (hInput0Lock : ∀ u, tx.sourceOutputs[0]? = some u →
      decodeBytecode u.lockingBytecode = some (whirRPinPrefix ++ suffix))
    (hAcc : AcceptsTx tx VmConfig.unbounded fuel) :
    let L := encodeBytecode (whirRPinPrefix ++ suffix)
    tx.inputs.size = 6 ∧
    tx.sourceOutputs.size = 6 ∧
    (∀ k, k < 6 → ∃ hlt : k < tx.sourceOutputs.size, (tx.sourceOutputs[k]'hlt).lockingBytecode = L) ∧
    (∀ k, k < 6 → InputAccepts tx k VmConfig.unbounded fuel) := by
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
        let ops := whirRPinPrefix ++ suffix
        let initSt := (evalOps uOps [] tx 0 VmConfig.unbounded fuel).stack
        have hok : (evalOps ops initSt tx 0 VmConfig.unbounded fuel).error = none := by
          cases hle : (evalOps ops initSt tx 0 VmConfig.unbounded fuel).error with
          | none => rfl
          | some e =>
            dsimp only [ops, initSt] at hle
            simp [hle] at hAcc0
        have hpre : ∀ j (hj : j < 15), ∃ hlt : j < ops.size, ops[j]'hlt = whirRPinPrefix[j]'hj := by
          intro j hj
          have hltW : j < whirRPinPrefix.size := hj
          refine ⟨by simp [ops, Array.size_append]; omega, ?_⟩
          exact Array.getElem_append_left hltW
        obtain ⟨h0, ho0⟩ := hpre 0 (by decide)
        obtain ⟨h1, ho1⟩ := hpre 1 (by decide)
        obtain ⟨h2, ho2⟩ := hpre 2 (by decide)
        obtain ⟨h3, ho3⟩ := hpre 3 (by decide)
        obtain ⟨h4, ho4⟩ := hpre 4 (by decide)
        unfold evalOps at hok
        cases fuel with | zero => exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h0, fail] at hok | succ f1 =>
        rw [runLoop_step_empty f1 _ rfl rfl h0, ho0] at hok
        simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases f1 with | zero => exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h1, fail] at hok | succ f2 =>
        rw [runLoop_step_empty f2 _ rfl rfl h1, ho1] at hok
        simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases f2 with | zero => exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h2, fail] at hok | succ f3 =>
        rw [runLoop_step_empty f3 _ rfl rfl h2, ho2] at hok
        simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode] at hok
        cases heq6 : ((Int.ofNat tx.inputs.size) == Int.ofNat 6) with
        | false =>
          exfalso; simp only [heq6, Bool.false_eq_true, ↓reduceIte, fail] at hok
          rw [runLoop_error f3 _ .failedVerify rfl] at hok; simp at hok
        | true =>
          simp only [heq6, ↓reduceIte] at hok
          have hLen6 : tx.inputs.size = 6 := Int.ofNat.inj (eq_of_beq heq6)
          cases f3 with | zero => exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h3, fail] at hok | succ f4 =>
          rw [runLoop_step_empty f4 _ rfl rfl h3, ho3] at hok
          simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at hok
          rw [stepOne_op0_unbounded _ rfl rfl] at hok
          cases f4 with | zero => exfalso; rw [runLoop.eq_def, unwindFrames_empty _ rfl] at hok; simp [h4, fail] at hok | succ f5 =>
          rw [runLoop_step_empty f5 _ rfl rfl h4, ho4] at hok
          simp only [whirRPinPrefix, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, ↓reduceIte] at hok
          have hEmpty0 : ByteArray.empty = encodeScriptNum (Int.ofNat 0) := rfl
          rw [hEmpty0] at hok
          obtain ⟨hL0, hNext1⟩ := whirR_loop_iter ops 0 (by decide) initSt tx 0 f5 hpre hok
          obtain ⟨f6, hok1⟩ := hNext1 (by decide)
          obtain ⟨hL1, hNext2⟩ := whirR_loop_iter ops 1 (by decide) initSt tx 0 f6 hpre hok1
          obtain ⟨f7, hok2⟩ := hNext2 (by decide)
          obtain ⟨hL2, hNext3⟩ := whirR_loop_iter ops 2 (by decide) initSt tx 0 f7 hpre hok2
          obtain ⟨f8, hok3⟩ := hNext3 (by decide)
          obtain ⟨hL3, hNext4⟩ := whirR_loop_iter ops 3 (by decide) initSt tx 0 f8 hpre hok3
          obtain ⟨f9, hok4⟩ := hNext4 (by decide)
          obtain ⟨hL4, hNext5⟩ := whirR_loop_iter ops 4 (by decide) initSt tx 0 f9 hpre hok4
          obtain ⟨f10, hok5⟩ := hNext5 (by decide)
          obtain ⟨hL5, _⟩ := whirR_loop_iter ops 5 (by decide) initSt tx 0 f10 hpre hok5
          refine ⟨hLen6, by omega, ?_, ?_⟩
          · intro k _
            match k with
            | 0 => exact hL0
            | 1 => exact hL1
            | 2 => exact hL2
            | 3 => exact hL3
            | 4 => exact hL4
            | 5 => exact hL5
          · intro k hk
            exact hAllAcc k (by omega)

/-- **Theorem 2c (`unpinned_filler_forgery_counterexample` — Historical `BCH-FRI-STARK-Verifier` Issue #2 / Oct 2026 bug):**
    An unpinned 2-input coordinator that checks `OP_TXINPUTCOUNT == 2` without pinning
    `OP_UTXOBYTECODE(1)` admits a forged transaction where Input 1 is replaced by an `OP_1`
    filler UTXO (`0x51`), satisfying `AcceptsTx` even though the intended verifier `L_1`
    (`OP_RETURN`, an unsatisfiable statement!) never executed! -/
theorem unpinned_filler_forgery_counterexample :
    let unpinnedCoord : ByteArray := ByteArray.mk #[0xc3, 0x52, 0x9d, 0x51] -- OP_TXINPUTCOUNT OP_2 OP_NUMEQUALVERIFY OP_1
    let intendedL1 : ByteArray := ByteArray.mk #[0x6a]                      -- OP_RETURN (unsatisfiable)
    let op1Filler : ByteArray := ByteArray.mk #[0x51]                       -- OP_1 (trivial filler!)
    let forgedTx : Tx := {
      version := 2
      inputs := #[
        { unlockingBytecode := ByteArray.empty },
        { unlockingBytecode := ByteArray.empty }
      ]
      sourceOutputs := #[
        { valueSatoshis := 1000, lockingBytecode := unpinnedCoord },
        { valueSatoshis := 1000, lockingBytecode := op1Filler }
      ]
      outputs := #[{ valueSatoshis := 1000, lockingBytecode := op1Filler }]
      locktime := 0
    }
    AcceptsTx forgedTx VmConfig.unbounded 100 ∧
    (forgedTx.sourceOutputs[1]'(by decide)).lockingBytecode ≠ intendedL1 := by
  dsimp only
  let unpinnedCoord : ByteArray := ByteArray.mk #[0xc3, 0x52, 0x9d, 0x51]
  let op1Filler : ByteArray := ByteArray.mk #[0x51]
  let forgedTx : Tx := {
    version := 2
    inputs := #[{ unlockingBytecode := ByteArray.empty }, { unlockingBytecode := ByteArray.empty }]
    sourceOutputs := #[
      { valueSatoshis := 1000, lockingBytecode := unpinnedCoord },
      { valueSatoshis := 1000, lockingBytecode := op1Filler }
    ]
    outputs := #[{ valueSatoshis := 1000, lockingBytecode := op1Filler }]
    locktime := 0
  }
  have hDecEmpty : decodeBytecode ByteArray.empty = some #[] := rfl
  have hDecCoord : decodeBytecode unpinnedCoord = some #[.opTxInputCount, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 1] := rfl
  have hDecOp1 : decodeBytecode op1Filler = some #[.opSmallInt 1] := rfl
  have hNotP2SH0 : isP2SH32 unpinnedCoord = none := by decide
  have hNotP2SH1 : isP2SH32 op1Filler = none := by decide
  have hReq : VmConfig.unbounded.requirePushOnlyUnlocking = true := rfl
  have hPushEmpty : allPushOnly #[] = true := by simp [allPushOnly]
  have hEmptyRun : ∀ idx, evalOps #[] [] forgedTx idx VmConfig.unbounded 100 =
      { ops := #[], ip := 0, codeSep := 0, stack := [], altStack := [], controlStack := [],
        fnTable := [], tx := forgedTx, inputIndex := idx, cfg := VmConfig.unbounded, error := none } :=
    fun idx => runLoop_done_empty 100 _ rfl rfl (by simp)
  have hRun0 : evalOps #[.opTxInputCount, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 1] [] forgedTx 0 VmConfig.unbounded 100 =
      { ops := #[.opTxInputCount, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 1],
        ip := 4, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)], altStack := [],
        controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 0,
        cfg := VmConfig.unbounded, error := none } := by
    unfold evalOps
    rw [runLoop_step_empty 99 _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [runLoop_step_empty 98 _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [runLoop_step_empty 97 _ rfl rfl (by simp)]
    have hSz2 : forgedTx.inputs.size = 2 := rfl
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_unbounded_encode, hSz2, beq_self_eq_true]
    rw [runLoop_step_empty 96 _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runLoop_done_empty 96 _ rfl rfl (by simp)
  have hRun1 : evalOps #[.opSmallInt 1] [] forgedTx 1 VmConfig.unbounded 100 =
      { ops := #[.opSmallInt 1], ip := 1, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := [], controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 1,
        cfg := VmConfig.unbounded, error := none } := by
    unfold evalOps
    rw [runLoop_step_empty 99 _ rfl rfl (by simp)]
    simp only [List.getElem_toArray, List.getElem_cons_zero, stepOne, stepActive, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runLoop_done_empty 99 _ rfl rfl (by simp)
  refine ⟨⟨rfl, ?_⟩, by decide⟩
  intro i hi
  have hlt : i < 2 := hi
  have hEval0 : evalInput forgedTx 0 VmConfig.unbounded 100 =
      { ops := #[.opTxInputCount, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 1],
        ip := 4, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)], altStack := [],
        controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 0,
        cfg := VmConfig.unbounded, error := none } := by
    unfold evalInput
    have hIn0 : forgedTx.inputs[0]? = some { unlockingBytecode := ByteArray.empty } := rfl
    have hOut0 : forgedTx.sourceOutputs[0]? = some { valueSatoshis := 1000, lockingBytecode := unpinnedCoord } := rfl
    rw [hIn0, hOut0]; dsimp only
    rw [hDecEmpty]; dsimp only
    rw [hReq, hPushEmpty]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hEmptyRun 0]; dsimp only
    rw [hNotP2SH0]; dsimp only
    have hLock0 : evalScript unpinnedCoord [] forgedTx 0 VmConfig.unbounded 100 =
        { ops := #[.opTxInputCount, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 1],
          ip := 4, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)], altStack := [],
          controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 0,
          cfg := VmConfig.unbounded, error := none } := by
      unfold evalScript; rw [hDecCoord]; exact hRun0
    rw [hLock0]
    have htb1 : toBool (encodeScriptNum (Int.ofNat 1)) = true := toBool_one_true
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, isCleanAccept, htb1]
  have hEval1 : evalInput forgedTx 1 VmConfig.unbounded 100 =
      { ops := #[.opSmallInt 1], ip := 1, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := [], controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 1,
        cfg := VmConfig.unbounded, error := none } := by
    unfold evalInput
    have hIn1 : forgedTx.inputs[1]? = some { unlockingBytecode := ByteArray.empty } := rfl
    have hOut1 : forgedTx.sourceOutputs[1]? = some { valueSatoshis := 1000, lockingBytecode := op1Filler } := rfl
    rw [hIn1, hOut1]; dsimp only
    rw [hDecEmpty]; dsimp only
    rw [hReq, hPushEmpty]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hEmptyRun 1]; dsimp only
    rw [hNotP2SH1]; dsimp only
    have hLock1 : evalScript op1Filler [] forgedTx 1 VmConfig.unbounded 100 =
        { ops := #[.opSmallInt 1], ip := 1, codeSep := 0, stack := [encodeScriptNum (Int.ofNat 1)],
          altStack := [], controlStack := [], fnTable := [], tx := forgedTx, inputIndex := 1,
          cfg := VmConfig.unbounded, error := none } := by
      unfold evalScript; rw [hDecOp1]; exact hRun1
    rw [hLock1]
    have htb1 : toBool (encodeScriptNum (Int.ofNat 1)) = true := toBool_one_true
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, isCleanAccept, htb1]
  match i with
  | 0 =>
    unfold InputAccepts
    change (evalInput forgedTx 0 VmConfig.unbounded 100).error = none ∧
           isCleanAccept (evalInput forgedTx 0 VmConfig.unbounded 100) = true
    rw [hEval0]
    exact ⟨rfl, toBool_one_true⟩
  | 1 =>
    unfold InputAccepts
    change (evalInput forgedTx 1 VmConfig.unbounded 100).error = none ∧
           isCleanAccept (evalInput forgedTx 1 VmConfig.unbounded 100) = true
    rw [hEval1]
    exact ⟨rfl, toBool_one_true⟩

end CashVM.Groth16Calibration
