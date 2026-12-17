import CashVM.WhirM2Blake3CertBisim

/-!
# CashVM.WhirM2Blake3SlExec

Pure-kernel verified straight-line Hoare execution engine and `OkCfg` monotonicity
theorems for `whir-m2-blake3` (**ZERO `sorry`**, **ZERO `native_decide`**,
**ZERO custom axioms**).

Provides:
- `stepActive_pure_mono`: every non-control-flow, non-invoke, non-define,
  non-activeBytecode CashVM opcode that succeeds under `VmConfig.bch2026` produces
  the exact same `(stack, altStack, ip + 1, error := none)` under ANY `cfg`
  satisfying `OkCfg cfg` and ANY `(ops, ip, codeSep, controlStack, fnTable)`.
- `M2CalleeOracle`, `OracleSound`, `oracleEmpty`, `oracleExtend`: compositional
  oracle table binding `OP_INVOKE` calls directly to certified `FnSpec` theorems.
- `slStep`, `slRun`, `slRun_append`, `slRun_sound`, `slRun_fnSpec`: verified
  straight-line execution across arbitrary opcode arrays and chunks.
-/

namespace CashVM.WhirM2Blake3SlExec

open CashVM CashVM.Hoare CashVM.HoareStep

/-! ## Section 1: `OkCfg` Monotonicity Lemmas (`VmConfig.bch2026` ≤ any `OkCfg`) -/

theorem checkItemLen_mono {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (h : checkItemLen VmConfig.bch2026 bs = none) :
    checkItemLen cfg bs = none := by
  unfold checkItemLen at h ⊢
  simp only [VmConfig.bch2026] at h
  have hle : bs.data.size ≤ 10000 := by
    by_cases h1 : bs.data.size ≤ 10000
    · exact h1
    · have hgt : bs.data.size > 10000 := by omega
      simp [hgt] at h
  rcases hcfg.2.1 with h0 | h10
  · simp [h0]
  · have : ¬ (bs.data.size > cfg.maxStackItemLength) := by omega
    simp [this]

theorem decodeNum_mono {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray} {z : Int}
    (h : decodeNum VmConfig.bch2026 bs = .ok z) :
    decodeNum cfg bs = .ok z := by
  unfold decodeNum at h ⊢
  simp only [VmConfig.bch2026] at h
  have hreq : cfg.requireMinimalEncoding = true := hcfg.1
  rw [hreq]
  have hle : bs.data.size ≤ 10000 := by
    by_cases h1 : bs.data.size ≤ 10000
    · exact h1
    · have hgt : bs.data.size > 10000 := by omega
      simp [hgt] at h
  have hmin : isMinimal bs = true := by
    by_cases h1 : isMinimal bs = true
    · exact h1
    · have hng : ¬ (bs.data.size > 10000) := by omega
      simp [hng, h1] at h
  have hdec : decodeScriptNum bs = z := by
    have : ¬ (bs.data.size > 10000) := by omega
    simp [this, hmin] at h; exact h
  rcases hcfg.2.2.1 with h0 | h10
  · simp [h0, hmin, hdec]
  · have : ¬ (bs.data.size > cfg.maxVmNumberLength) := by omega
    simp [this, hmin, hdec]

theorem decodeNum_raw_mono {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray} {z : Int}
    (h : decodeNum VmConfig.bch2026 bs (requireMinimal := false) (maxLen := VmConfig.bch2026.maxStackItemLength) = .ok z) :
    decodeNum cfg bs (requireMinimal := false) (maxLen := cfg.maxStackItemLength) = .ok z := by
  unfold decodeNum at h ⊢
  simp only [VmConfig.bch2026] at h
  have hle : bs.data.size ≤ 10000 := by
    by_cases h1 : bs.data.size ≤ 10000
    · exact h1
    · have hgt : bs.data.size > 10000 := by omega
      simp [hgt] at h
  have hdec : decodeScriptNum bs = z := by
    have : ¬ (bs.data.size > 10000) := by omega
    simp [this] at h; exact h
  rcases hcfg.2.1 with h0 | h10
  · simp [h0, hdec]
  · have : ¬ (bs.data.size > cfg.maxStackItemLength) := by omega
    simp [this, hdec]

theorem encodeNumChecked_mono {cfg : VmConfig} (hcfg : OkCfg cfg) {z : Int} {bs : ByteArray}
    (h : encodeNumChecked VmConfig.bch2026 z = .ok bs) :
    encodeNumChecked cfg z = .ok bs := by
  unfold encodeNumChecked at h ⊢
  simp only [VmConfig.bch2026] at h
  have hle : (encodeScriptNum z).data.size ≤ 10000 := by
    by_cases h1 : (encodeScriptNum z).data.size ≤ 10000
    · exact h1
    · have hgt : (encodeScriptNum z).data.size > 10000 := by omega
      simp [hgt] at h
  have heq : encodeScriptNum z = bs := by
    have : ¬ ((encodeScriptNum z).data.size > 10000) := by omega
    simp [this] at h; exact h
  have hc1 : (cfg.maxVmNumberLength != 0 && (encodeScriptNum z).data.size > cfg.maxVmNumberLength) = false := by
    rcases hcfg.2.2.1 with h0 | h10
    · simp [h0]
    · simp [Nat.not_lt.mpr (Nat.le_trans hle h10)]
  have hc2 : (cfg.maxStackItemLength != 0 && (encodeScriptNum z).data.size > cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | h10
    · simp [h0]
    · simp [Nat.not_lt.mpr (Nat.le_trans hle h10)]
  dsimp only; rw [hc1, hc2]; simp [heq]

theorem encodeNumChecked_stackLen_mono {cfg : VmConfig} (hcfg : OkCfg cfg) {z : Int} {bs : ByteArray}
    (h : encodeNumChecked VmConfig.bch2026 z (maxLen := VmConfig.bch2026.maxStackItemLength) = .ok bs) :
    encodeNumChecked cfg z (maxLen := cfg.maxStackItemLength) = .ok bs := by
  unfold encodeNumChecked at h ⊢
  simp only [VmConfig.bch2026] at h
  have hle : (encodeScriptNum z).data.size ≤ 10000 := by
    by_cases h1 : (encodeScriptNum z).data.size ≤ 10000
    · exact h1
    · have hgt : (encodeScriptNum z).data.size > 10000 := by omega
      simp [hgt] at h
  have heq : encodeScriptNum z = bs := by
    have : ¬ ((encodeScriptNum z).data.size > 10000) := by omega
    simp [this] at h; exact h
  have hc2 : (cfg.maxStackItemLength != 0 && (encodeScriptNum z).data.size > cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | h10
    · simp [h0]
    · simp [Nat.not_lt.mpr (Nat.le_trans hle h10)]
  dsimp only; rw [hc2]; simp [heq]

private theorem pushChecked_mono {st0 st : VmState} {item : ByteArray} {rest : List ByteArray}
    (hcfg0 : st0.cfg = VmConfig.bch2026) (hcfg : OkCfg st.cfg)
    (hok : (pushChecked st0 item rest).error = none) :
    pushChecked st item rest = { st with stack := item :: rest, ip := st.ip + 1 } ∧
    (pushChecked st0 item rest).stack = item :: rest ∧
    (pushChecked st0 item rest).altStack = st0.altStack := by
  unfold pushChecked at hok ⊢
  rw [hcfg0] at hok ⊢
  cases hc : checkItemLen VmConfig.bch2026 item with
  | some err => simp [hc, fail] at hok
  | none =>
    rw [checkItemLen_mono hcfg hc]
    simp [hc]

private theorem unaryNumOp_mono {st0 st : VmState} (f : Int → Int)
    (hcfg0 : st0.cfg = VmConfig.bch2026) (hcfg : OkCfg st.cfg)
    (hs : st.stack = st0.stack)
    (hok : (unaryNumOp st0 f).error = none) :
    unaryNumOp st f = { st with stack := (unaryNumOp st0 f).stack, altStack := st.altStack, ip := st.ip + 1 } ∧
    (unaryNumOp st0 f).altStack = st0.altStack := by
  unfold unaryNumOp at hok ⊢
  rw [hs]; rw [hcfg0] at hok ⊢
  cases hst : st0.stack with
  | nil => simp [hst, fail] at hok
  | cons a rest =>
    simp only [hst] at hok ⊢
    cases hd : decodeNum VmConfig.bch2026 a with
    | error e => simp [hd, fail] at hok
    | ok av =>
      simp only [hd] at hok ⊢
      rw [decodeNum_mono hcfg hd]
      cases he : encodeNumChecked VmConfig.bch2026 (f av) with
      | error e => simp [he, fail] at hok
      | ok bs =>
        simp [he, encodeNumChecked_mono hcfg he]

private theorem binaryNumOp_mono {st0 st : VmState} (f : Int → Int → Int)
    (hcfg0 : st0.cfg = VmConfig.bch2026) (hcfg : OkCfg st.cfg)
    (hs : st.stack = st0.stack)
    (hok : (binaryNumOp st0 f).error = none) :
    binaryNumOp st f = { st with stack := (binaryNumOp st0 f).stack, altStack := st.altStack, ip := st.ip + 1 } ∧
    (binaryNumOp st0 f).altStack = st0.altStack := by
  unfold binaryNumOp at hok ⊢
  rw [hs]; rw [hcfg0] at hok ⊢
  cases hst : st0.stack with
  | nil => simp [hst, fail] at hok
  | cons b tl =>
    cases tl with
    | nil => simp [hst, fail] at hok
    | cons a rest =>
      simp only [hst] at hok ⊢
      cases hda : decodeNum VmConfig.bch2026 a with
      | error e => simp [hda, fail] at hok
      | ok av =>
        cases hdb : decodeNum VmConfig.bch2026 b with
        | error e => simp [hda, hdb, fail] at hok
        | ok bv =>
          simp only [hda, hdb] at hok ⊢
          rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb]
          cases he : encodeNumChecked VmConfig.bch2026 (f av bv) with
          | error e => simp [he, fail] at hok
          | ok bs =>
            simp [he, encodeNumChecked_mono hcfg he]

private theorem binaryCmpOp_mono {st0 st : VmState} (p : Int → Int → Bool)
    (hcfg0 : st0.cfg = VmConfig.bch2026) (hcfg : OkCfg st.cfg)
    (hs : st.stack = st0.stack)
    (hok : (binaryCmpOp st0 p).error = none) :
    binaryCmpOp st p = { st with stack := (binaryCmpOp st0 p).stack, altStack := st.altStack, ip := st.ip + 1 } ∧
    (binaryCmpOp st0 p).altStack = st0.altStack := by
  unfold binaryCmpOp at hok ⊢
  rw [hs]; rw [hcfg0] at hok ⊢
  cases hst : st0.stack with
  | nil => simp [hst, fail] at hok
  | cons b tl =>
    cases tl with
    | nil => simp [hst, fail] at hok
    | cons a rest =>
      simp only [hst] at hok ⊢
      cases hda : decodeNum VmConfig.bch2026 a with
      | error e => simp [hda, fail] at hok
      | ok av =>
        cases hdb : decodeNum VmConfig.bch2026 b with
        | error e => simp [hda, hdb, fail] at hok
        | ok bv =>
          simp only [hda, hdb] at hok ⊢
          rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb]
          simp

/-! ## Section 2: Pure Straight-Line Opcode Classification & Monotonicity -/

/-- Pure straight-line opcodes: independent of `ops`, `ip`, `codeSep`, `controlStack`, `fnTable`. -/
def isPureSlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil
  | .opInvoke | .opDefine | .opActiveBytecode | .opCodeSeparator => false
  | _ => true

/-- Base state for pure straight-line evaluation under `VmConfig.bch2026`. -/
def mkSlBase (tx : Tx) (idx : Nat) (stk alt : List ByteArray) : VmState :=
  { ops := #[], ip := 0, codeSep := 0, stack := stk, altStack := alt,
    controlStack := [], fnTable := [], tx := tx, inputIndex := idx,
    cfg := VmConfig.bch2026, error := none }

theorem stepActive_pure_mono (op : Opcode) (hpure : isPureSlOp op = true)
    (st : VmState) (hcfg : OkCfg st.cfg)
    (hok : (stepActive (mkSlBase st.tx st.inputIndex st.stack st.altStack) op).error = none) :
    let res := stepActive (mkSlBase st.tx st.inputIndex st.stack st.altStack) op
    stepActive st op = { st with stack := res.stack, altStack := res.altStack, ip := st.ip + 1 } := by
  let st0 := mkSlBase st.tx st.inputIndex st.stack st.altStack
  change stepActive st op = { st with stack := (stepActive st0 op).stack, altStack := (stepActive st0 op).altStack, ip := st.ip + 1 }
  have hcfg0 : st0.cfg = VmConfig.bch2026 := rfl
  have hs0 : st.stack = st0.stack := rfl
  cases op with
  | opIf | opNotIf | opElse | opEndIf | opBegin | opUntil
  | opInvoke | opDefine | opActiveBytecode | opCodeSeparator =>
    simp [isPureSlOp] at hpure
  | push kind data =>
    unfold stepActive at hok ⊢
    change (if VmConfig.bch2026.requireMinimalEncoding && !isMinimalPush kind data then fail st0 .nonMinimalPush else pushChecked st0 data st0.stack).error = none at hok
    rw [hcfg.1]
    by_cases hm : isMinimalPush kind data = true
    · simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono hcfg0 hcfg hok
      rw [hs0, hp1, hp2, hp3]; rfl
    · simp only [VmConfig.bch2026, Bool.not_eq_true] at hok
      simp [hm, fail] at hok
  | op1Negate => simp [stepActive, st0, mkSlBase]
  | opSmallInt n => simp [stepActive, st0, mkSlBase]
  | opNop => simp [stepActive, st0, mkSlBase]
  | opVerify =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons top rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      by_cases hb : toBool top = true
      · simp [hb]
      · simp [hb, fail] at hok
  | opReturn => simp [stepActive, fail] at hok
  | opToAltStack =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons top rest => simp [st0, mkSlBase, hst]
  | opFromAltStack =>
    unfold stepActive at hok ⊢
    cases halt : st.altStack with
    | nil => simp [st0, mkSlBase, halt, fail] at hok
    | cons top rest => simp [st0, mkSlBase, halt]
  | op2Drop =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | op2Dup =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | op3Dup =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons _ rest => simp [st0, mkSlBase, hst]
  | op2Over =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons _ tl3 =>
          cases tl3 with
          | nil => simp [st0, mkSlBase, hst, fail] at hok
          | cons _ rest => simp [st0, mkSlBase, hst]
  | op2Rot =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons _ tl3 =>
          cases tl3 with
          | nil => simp [st0, mkSlBase, hst, fail] at hok
          | cons _ tl4 =>
            cases tl4 with
            | nil => simp [st0, mkSlBase, hst, fail] at hok
            | cons _ tl5 =>
              cases tl5 with
              | nil => simp [st0, mkSlBase, hst, fail] at hok
              | cons _ rest => simp [st0, mkSlBase, hst]
  | op2Swap =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons _ tl3 =>
          cases tl3 with
          | nil => simp [st0, mkSlBase, hst, fail] at hok
          | cons _ rest => simp [st0, mkSlBase, hst]
  | opIfDup =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons top rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      by_cases hb : toBool top = true <;> simp [hb]
  | opDepth => simp [stepActive, st0, mkSlBase]
  | opDrop =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opDup =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opNip =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | opOver =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | opPick =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons nBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 nBytes with
      | error e => simp [hd, fail] at hok
      | ok n =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : n < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hget : rest[n.toNat]? with
          | none => simp [hget, fail] at hok
          | some v => simp [hget]
  | opRoll =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons nBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 nBytes with
      | error e => simp [hd, fail] at hok
      | ok n =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : n < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hrem : removeAt n.toNat rest with
          | none => simp [hrem, fail] at hok
          | some p => simp [hrem]
  | opRot =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons _ rest => simp [st0, mkSlBase, hst]
  | opSwap =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | opTuck =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons _ rest => simp [st0, mkSlBase, hst]
  | opCat =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (b :: a :: rest) st.altStack) rfl hcfg hok
        dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opSplit =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons posBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons src rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd : decodeNum VmConfig.bch2026 posBytes with
        | error e => simp [hd, fail] at hok
        | ok pos =>
          simp only [hd] at hok ⊢
          rw [decodeNum_mono hcfg hd]
          by_cases hneg : pos < 0
          · simp [hneg, fail] at hok
          · by_cases hgt : pos.toNat > src.size
            · have hgt' : (src.size : Int) < pos := by omega
              simp [hneg, hgt', fail] at hok
            · simp [hneg, hgt]
  | opNum2Bin =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons lenBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons numBytes rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd1 : decodeNum VmConfig.bch2026 lenBytes with
        | error e => simp [hd1, fail] at hok
        | ok targetLen =>
          simp only [hd1] at hok ⊢
          rw [decodeNum_mono hcfg hd1]
          by_cases hneg : targetLen < 0
          · simp [hneg, fail] at hok
          · simp only [hneg, ↓reduceIte] at hok ⊢
            have hle : targetLen.toNat ≤ 10000 := by
              by_cases h1 : targetLen.toNat ≤ 10000
              · exact h1
              · have hgt : targetLen.toNat > 10000 := by omega
                simp [VmConfig.bch2026, hgt, fail] at hok
            have hc1 : (VmConfig.bch2026.maxStackItemLength != 0 && targetLen.toNat > VmConfig.bch2026.maxStackItemLength) = false := by
              simp only [VmConfig.bch2026]; rw [show (10000 != 0) = true from rfl, Bool.true_and, decide_eq_false_iff_not]; omega
            have hc2 : (st.cfg.maxStackItemLength != 0 && targetLen.toNat > st.cfg.maxStackItemLength) = false := by
              rcases hcfg.2.1 with h0 | h10
              · simp [h0]
              · simp [Nat.not_lt.mpr (Nat.le_trans hle h10)]
            simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            cases hd2 : decodeNum VmConfig.bch2026 numBytes (requireMinimal := false) (maxLen := VmConfig.bch2026.maxStackItemLength) with
            | error e => simp [hd2, fail] at hok
            | ok z =>
              simp only [hd2] at hok ⊢
              rw [decodeNum_raw_mono hcfg hd2]
              cases hp : padScriptNum (encodeScriptNum z) targetLen.toNat with
              | none => simp [hp, fail] at hok
              | some padded => simp [hp]
  | opBin2Num =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons targetBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 targetBytes (requireMinimal := false) (maxLen := VmConfig.bch2026.maxStackItemLength) with
      | error e => simp [hd, fail] at hok
      | ok z =>
        simp only [hd] at hok ⊢
        rw [decodeNum_raw_mono hcfg hd]
        cases he : encodeNumChecked VmConfig.bch2026 z with
        | error e => simp [he, fail] at hok
        | ok bs =>
          simp only [he, encodeNumChecked_mono hcfg he]
  | opSize =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opReverseBytes =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opInvert =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opAnd =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hz : zipBytes (· &&& ·) a b with
        | none => simp [hz, fail] at hok
        | some r => simp [hz]
  | opOr =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hz : zipBytes (· ||| ·) a b with
        | none => simp [hz, fail] at hok
        | some r => simp [hz]
  | opXor =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hz : zipBytes (· ^^^ ·) a b with
        | none => simp [hz, fail] at hok
        | some r => simp [hz]
  | opEqual =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest => simp [st0, mkSlBase, hst]
  | opEqualVerify =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        by_cases heq : (a == b) = true
        · simp [heq]
        · simp [heq, fail] at hok
  | opLShiftNum =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons bitsBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons numBytes rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd1 : decodeNum VmConfig.bch2026 bitsBytes with
        | error e => simp [hd1, fail] at hok
        | ok bits =>
          simp only [hd1] at hok ⊢
          rw [decodeNum_mono hcfg hd1]
          by_cases hneg : bits < 0
          · simp [hneg, fail] at hok
          · simp only [hneg, ↓reduceIte] at hok ⊢
            cases hd2 : decodeNum VmConfig.bch2026 numBytes with
            | error e => simp [hd2, fail] at hok
            | ok num =>
              simp only [hd2] at hok ⊢
              rw [decodeNum_mono hcfg hd2]
              by_cases hz : (num == 0) = true
              · simp [hz]
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                have hble : bits.toNat ≤ 10000 * 8 := by
                  by_cases h1 : bits.toNat ≤ 10000 * 8
                  · exact h1
                  · have hgt : bits.toNat > 10000 * 8 := by omega
                    simp [VmConfig.bch2026, hgt, fail] at hok
                have hc1 : (VmConfig.bch2026.maxStackItemLength != 0 && bits.toNat > VmConfig.bch2026.maxStackItemLength * 8) = false := by
                  simp only [VmConfig.bch2026]; rw [show (10000 != 0) = true from rfl, Bool.true_and, decide_eq_false_iff_not]; omega
                have hc2 : (st.cfg.maxStackItemLength != 0 && bits.toNat > st.cfg.maxStackItemLength * 8) = false := by
                  rcases hcfg.2.1 with h0 | h10
                  · simp [h0]
                  · simp [Nat.not_lt.mpr (by omega : bits.toNat ≤ st.cfg.maxStackItemLength * 8)]
                simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                cases he : encodeNumChecked VmConfig.bch2026 (num * Int.ofNat (2 ^ bits.toNat)) (maxLen := VmConfig.bch2026.maxStackItemLength) with
                | error e =>
                  have he' : encodeNumChecked VmConfig.bch2026 (num * (2 : Int) ^ bits.toNat) VmConfig.bch2026.maxStackItemLength = .error e := by
                    simpa [Int.ofNat_eq_coe] using he
                  simp [he', fail] at hok
                | ok bs =>
                  simp only [he, encodeNumChecked_stackLen_mono hcfg he]
  | opRShiftNum =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons bitsBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons numBytes rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd1 : decodeNum VmConfig.bch2026 bitsBytes with
        | error e => simp [hd1, fail] at hok
        | ok bits =>
          simp only [hd1] at hok ⊢
          rw [decodeNum_mono hcfg hd1]
          by_cases hneg : bits < 0
          · simp [hneg, fail] at hok
          · simp only [hneg, ↓reduceIte] at hok ⊢
            cases hd2 : decodeNum VmConfig.bch2026 numBytes with
            | error e => simp [hd2, fail] at hok
            | ok num =>
              simp only [hd2] at hok ⊢
              rw [decodeNum_mono hcfg hd2]
              by_cases hz : (num == 0) = true
              · simp [hz]
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
                by_cases hbig : bits.toNat > numBytes.size * 8
                · simp [hbig]
                · simp only [hbig, ↓reduceIte] at hok ⊢
                  cases he : encodeNumChecked VmConfig.bch2026 (Int.fdiv num (Int.ofNat (2 ^ bits.toNat))) (maxLen := VmConfig.bch2026.maxStackItemLength) with
                  | error e =>
                    have he' : encodeNumChecked VmConfig.bch2026 (num.fdiv ((2 : Int) ^ bits.toNat)) VmConfig.bch2026.maxStackItemLength = .error e := by
                      simpa [Int.ofNat_eq_coe] using he
                    simp [he', fail] at hok
                  | ok bs =>
                    simp only [he, encodeNumChecked_stackLen_mono hcfg he]
  | opLShiftBin =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons bitsBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons binBytes rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd : decodeNum VmConfig.bch2026 bitsBytes with
        | error e => simp [hd, fail] at hok
        | ok bits =>
          simp only [hd] at hok ⊢
          rw [decodeNum_mono hcfg hd]
          by_cases hneg : bits < 0
          · simp [hneg, fail] at hok
          · simp [hneg]
  | opRShiftBin =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons bitsBytes tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons binBytes rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hd : decodeNum VmConfig.bch2026 bitsBytes with
        | error e => simp [hd, fail] at hok
        | ok bits =>
          simp only [hd] at hok ⊢
          rw [decodeNum_mono hcfg hd]
          by_cases hneg : bits < 0
          · simp [hneg, fail] at hok
          · simp [hneg]
  | op1Add =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (· + 1) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | op1Sub =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (· - 1) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opNegate =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (- ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opAbs =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (fun x => if x < 0 then -x else x) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opNot =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (fun x => if x == 0 then 1 else 0) hcfg0 hcfg hs0 hok
    change unaryNumOp st _ = { st with stack := (unaryNumOp st0 _).stack, altStack := (unaryNumOp st0 _).altStack, ip := st.ip + 1 }
    rw [h2]; exact h1
  | op0NotEqual =>
    obtain ⟨h1, h2⟩ := unaryNumOp_mono (fun x => if x == 0 then 0 else 1) hcfg0 hcfg hs0 hok
    change unaryNumOp st _ = { st with stack := (unaryNumOp st0 _).stack, altStack := (unaryNumOp st0 _).altStack, ip := st.ip + 1 }
    rw [h2]; exact h1
  | opAdd =>
    obtain ⟨h1, h2⟩ := binaryNumOp_mono (· + ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opSub =>
    obtain ⟨h1, h2⟩ := binaryNumOp_mono (· - ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opMul =>
    obtain ⟨h1, h2⟩ := binaryNumOp_mono (· * ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opDiv =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hda : decodeNum VmConfig.bch2026 a with
        | error e => simp [hda, fail] at hok
        | ok av =>
          cases hdb : decodeNum VmConfig.bch2026 b with
          | error e => simp [hda, hdb, fail] at hok
          | ok bv =>
            simp only [hda, hdb] at hok ⊢
            rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb]
            by_cases hz : (bv == 0) = true
            · simp [hz, fail] at hok
            · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              cases he : encodeNumChecked VmConfig.bch2026 (Int.tdiv av bv) with
              | error e => simp [he, fail] at hok
              | ok bs => simp only [he, encodeNumChecked_mono hcfg he]
  | opMod =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hda : decodeNum VmConfig.bch2026 a with
        | error e => simp [hda, fail] at hok
        | ok av =>
          cases hdb : decodeNum VmConfig.bch2026 b with
          | error e => simp [hda, hdb, fail] at hok
          | ok bv =>
            simp only [hda, hdb] at hok ⊢
            rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb]
            by_cases hz : (bv == 0) = true
            · simp [hz, fail] at hok
            · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              cases he : encodeNumChecked VmConfig.bch2026 (Int.tmod av bv) with
              | error e => simp [he, fail] at hok
              | ok bs => simp only [he, encodeNumChecked_mono hcfg he]
  | opBoolAnd =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (fun a b => a != 0 && b != 0) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opBoolOr =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (fun a b => a != 0 || b != 0) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opNumEqual =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· == ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opNumEqualVerify =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons b tl =>
      cases tl with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons a rest =>
        simp only [st0, mkSlBase, hst] at hok ⊢
        cases hda : decodeNum VmConfig.bch2026 a with
        | error e => simp [hda, fail] at hok
        | ok av =>
          cases hdb : decodeNum VmConfig.bch2026 b with
          | error e => simp [hda, hdb, fail] at hok
          | ok bv =>
            simp only [hda, hdb] at hok ⊢
            rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb]
            by_cases heq : (av == bv) = true
            · simp [heq]
            · simp [heq, fail] at hok
  | opNumNotEqual =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· != ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opLessThan =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· < ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opGreaterThan =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· > ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opLessThanOrEqual =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· ≤ ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opGreaterThanOrEqual =>
    obtain ⟨h1, h2⟩ := binaryCmpOp_mono (· ≥ ·) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opMin =>
    obtain ⟨h1, h2⟩ := binaryNumOp_mono (fun a b => if a < b then a else b) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opMax =>
    obtain ⟨h1, h2⟩ := binaryNumOp_mono (fun a b => if a > b then a else b) hcfg0 hcfg hs0 hok
    simpa [stepActive, h2] using h1
  | opWithin =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons c tl1 =>
      cases tl1 with
      | nil => simp [st0, mkSlBase, hst, fail] at hok
      | cons b tl2 =>
        cases tl2 with
        | nil => simp [st0, mkSlBase, hst, fail] at hok
        | cons a rest =>
          simp only [st0, mkSlBase, hst] at hok ⊢
          cases hda : decodeNum VmConfig.bch2026 a with
          | error e => simp [hda, fail] at hok
          | ok av =>
            cases hdb : decodeNum VmConfig.bch2026 b with
            | error e => simp [hda, hdb, fail] at hok
            | ok bv =>
              cases hdc : decodeNum VmConfig.bch2026 c with
              | error e => simp [hda, hdb, hdc, fail] at hok
              | ok cv =>
                simp only [hda, hdb, hdc] at hok ⊢
                rw [decodeNum_mono hcfg hda, decodeNum_mono hcfg hdb, decodeNum_mono hcfg hdc]
  | opSha256 =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opHash256 =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons _ rest => simp [st0, mkSlBase, hst]
  | opInputIndex => simp [stepActive, st0, mkSlBase]
  | opTxVersion => simp [stepActive, st0, mkSlBase]
  | opTxInputCount => simp [stepActive, st0, mkSlBase]
  | opTxOutputCount => simp [stepActive, st0, mkSlBase]
  | opTxLocktime => simp [stepActive, st0, mkSlBase]
  | opUtxoValue =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.sourceOutputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opUtxoBytecode =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.sourceOutputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u =>
            simp only [hg] at hok ⊢
            obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (idxBytes :: rest) st.altStack) rfl hcfg hok
            dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opOutpointTxHash =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.inputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opOutpointIndex =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.inputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opInputBytecode =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.inputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some inp =>
            simp only [hg] at hok ⊢
            obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (idxBytes :: rest) st.altStack) rfl hcfg hok
            dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opInputSequenceNumber =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.inputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opOutputValue =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.outputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opOutputBytecode =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.outputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some out =>
            simp only [hg] at hok ⊢
            obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (idxBytes :: rest) st.altStack) rfl hcfg hok
            dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opUtxoTokenCategory =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.sourceOutputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opUtxoTokenCommitment =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.sourceOutputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u =>
            simp only [hg] at hok ⊢
            obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (idxBytes :: rest) st.altStack) rfl hcfg hok
            dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opUtxoTokenAmount =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.sourceOutputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opOutputTokenCategory =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.outputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opOutputTokenCommitment =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.outputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u =>
            simp only [hg] at hok ⊢
            obtain ⟨hp1, hp2, hp3⟩ := pushChecked_mono (st0 := mkSlBase st.tx st.inputIndex (idxBytes :: rest) st.altStack) rfl hcfg hok
            dsimp only [mkSlBase] at hp2 hp3; rw [hp1, hp2, hp3]
  | opOutputTokenAmount =>
    unfold stepActive at hok ⊢
    cases hst : st.stack with
    | nil => simp [st0, mkSlBase, hst, fail] at hok
    | cons idxBytes rest =>
      simp only [st0, mkSlBase, hst] at hok ⊢
      cases hd : decodeNum VmConfig.bch2026 idxBytes with
      | error e => simp [hd, fail] at hok
      | ok idx =>
        simp only [hd] at hok ⊢
        rw [decodeNum_mono hcfg hd]
        by_cases hneg : idx < 0
        · simp [hneg, fail] at hok
        · simp only [hneg, ↓reduceIte] at hok ⊢
          cases hg : st.tx.outputs[idx.toNat]? with
          | none => simp [hg, fail] at hok
          | some u => simp [hg]
  | opUnknown _ => simp [stepActive, fail] at hok

/-! ## Section 3: Compositional Oracle & Straight-Line Hoare Executor (`slRun_sound`) -/

/-- Callee oracle mapping `(tx, idx, fnId, stk, alt)` to certified `(stk', alt', cost)`. -/
abbrev M2CalleeOracle :=
  Tx → Nat → ByteArray → List ByteArray → List ByteArray →
    Option (List ByteArray × List ByteArray × Nat)

/-- Soundness of a callee oracle against a live function table `fn` and `cfg`. -/
def OracleSound (fn : List (ByteArray × ByteArray)) (cfg : VmConfig) (ora : M2CalleeOracle) : Prop :=
  ∀ tx idx fnId stk alt stk' alt' cost,
    ora tx idx fnId stk alt = some (stk', alt', cost) →
    ∃ body bodyOps,
      fnLookup fn fnId = some body ∧
      decodeBytecode body = some bodyOps ∧
      ∀ cs ctrl, executionIsActive ctrl = true →
        RunsTo cost
          { ops := bodyOps, ip := 0, codeSep := cs, stack := stk, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := stk', altStack := alt',
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }

def oracleEmpty : M2CalleeOracle := fun _ _ _ _ _ => none

theorem oracleSound_empty (fn : List (ByteArray × ByteArray)) (cfg : VmConfig) :
    OracleSound fn cfg oracleEmpty := by
  intro _ _ _ _ _ _ _ _ h; cases h

def oracleExtend (ora : M2CalleeOracle) (targetId : ByteArray)
    (handler : Tx → Nat → List ByteArray → List ByteArray → Option (List ByteArray × List ByteArray × Nat)) :
    M2CalleeOracle :=
  fun tx idx fnId stk alt =>
    if fnId == targetId then handler tx idx stk alt else ora tx idx fnId stk alt

theorem oracleSound_extend {fn : List (ByteArray × ByteArray)} {cfg : VmConfig}
    {ora : M2CalleeOracle} (hora : OracleSound fn cfg ora)
    {targetId body : ByteArray} {bodyOps : Array Opcode}
    (hlk : fnLookup fn targetId = some body)
    (hdec : decodeBytecode body = some bodyOps)
    {handler : Tx → Nat → List ByteArray → List ByteArray → Option (List ByteArray × List ByteArray × Nat)}
    (hspec : ∀ tx idx stk alt stk' alt' cost,
      handler tx idx stk alt = some (stk', alt', cost) →
      ∀ cs ctrl, executionIsActive ctrl = true →
        RunsTo cost
          { ops := bodyOps, ip := 0, codeSep := cs, stack := stk, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := stk', altStack := alt',
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    OracleSound fn cfg (oracleExtend ora targetId handler) := by
  intro tx idx fnId stk alt stk' alt' cost h
  unfold oracleExtend at h
  by_cases heq : (fnId == targetId) = true
  · simp only [heq, ↓reduceIte] at h
    have hIdEq : fnId = targetId := eq_of_beq heq
    subst hIdEq
    exact ⟨body, bodyOps, hlk, hdec, hspec tx idx stk alt stk' alt' cost h⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
    exact hora tx idx fnId stk alt stk' alt' cost h

/-- Single-step verified straight-line evaluator (pure CashVM ops + oracle `OP_INVOKE`). -/
def slStep (ora : M2CalleeOracle) (tx : Tx) (idx : Nat) (op : Opcode)
    (stk alt : List ByteArray) : Option (List ByteArray × List ByteArray × Nat) :=
  match op with
  | .opInvoke =>
    match stk with
    | [] => none
    | fnId :: srest =>
      match ora tx idx fnId srest alt with
      | none => none
      | some (stk', alt', c) => some (stk', alt', 1 + c)
  | _ =>
    if isPureSlOp op then
      let res := stepActive (mkSlBase tx idx stk alt) op
      if res.error.isNone then some (res.stack, res.altStack, 1) else none
    else none

/-- Multi-step verified straight-line evaluator over an opcode list. -/
def slRun (ora : M2CalleeOracle) (tx : Tx) (idx : Nat) :
    List Opcode → List ByteArray → List ByteArray → Option (List ByteArray × List ByteArray × Nat)
  | [], stk, alt => some (stk, alt, 0)
  | op :: rest, stk, alt =>
    match slStep ora tx idx op stk alt with
    | none => none
    | some (s1, a1, c1) =>
      match slRun ora tx idx rest s1 a1 with
      | none => none
      | some (s2, a2, c2) => some (s2, a2, c1 + c2)

theorem slRun_append (ora : M2CalleeOracle) (tx : Tx) (idx : Nat)
    (l1 l2 : List Opcode) (stk alt : List ByteArray) :
    slRun ora tx idx (l1 ++ l2) stk alt =
      match slRun ora tx idx l1 stk alt with
      | none => none
      | some (s1, a1, c1) =>
        match slRun ora tx idx l2 s1 a1 with
        | none => none
        | some (s2, a2, c2) => some (s2, a2, c1 + c2) := by
  induction l1 generalizing stk alt with
  | nil =>
    simp only [List.nil_append, slRun]
    cases slRun ora tx idx l2 stk alt with
    | none => rfl
    | some r => rcases r with ⟨s2, a2, c2⟩; simp
  | cons op rest ih =>
    simp only [List.cons_append, slRun]
    cases hs : slStep ora tx idx op stk alt with
    | none => rfl
    | some r1 =>
      rcases r1 with ⟨s1, a1, c1⟩
      dsimp only
      rw [ih s1 a1]
      cases h2 : slRun ora tx idx rest s1 a1 with
      | none => rfl
      | some r2 =>
        rcases r2 with ⟨s2, a2, c2⟩
        dsimp only
        cases h3 : slRun ora tx idx l2 s2 a2 with
        | none => rfl
        | some r3 => rcases r3 with ⟨s3, a3, c3⟩; simp [Nat.add_assoc]

private theorem stepOne_eq_stepActive_of_pure {st : VmState} {op : Opcode}
    (hact : executionIsActive st.controlStack = true) (hpure : isPureSlOp op = true) :
    stepOne st op = stepActive st op := by
  unfold stepOne
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases op <;> first | rfl | (simp [isPureSlOp] at hpure)

theorem slStep_sound {ops : Array Opcode} {ip : Nat} {op : Opcode}
    (hip : ip < ops.size) (hop : ops[ip]'hip = op)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {ora : M2CalleeOracle} (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    {cs : Nat} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {stk alt stk' alt' : List ByteArray} {cost : Nat}
    (hstep : slStep ora tx idx op stk alt = some (stk', alt', cost)) :
    RunsTo cost
      { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := stk', altStack := alt',
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  by_cases hinv : op = .opInvoke
  · subst hinv
    unfold slStep at hstep
    cases hstk : stk with
    | nil => simp [hstk] at hstep
    | cons fnId srest =>
      simp only [hstk] at hstep
      cases ho : ora tx idx fnId srest alt with
      | none => simp [ho] at hstep
      | some r =>
        rcases r with ⟨s1, a1, c1⟩
        simp only [ho, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        obtain ⟨body, bodyOps, hlk, hdec, hrun⟩ := hora tx idx fnId srest alt s1 a1 c1 ho
        exact invoke_spec
          { ops := ops, ip := ip, codeSep := cs, stack := fnId :: srest, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          fnId body bodyOps srest s1 a1 fn c1 rfl hact hip hop rfl hlk hdec
          (hrun cs (.callFrame ops (ip + 1) cs :: ctrl) (by simp [executionIsActive, hact]))
  · have hsl : slStep ora tx idx op stk alt =
        if isPureSlOp op then
          let res := stepActive (mkSlBase tx idx stk alt) op
          if res.error.isNone then some (res.stack, res.altStack, 1) else none
        else none := by
      cases op <;> first | (exact absurd rfl hinv) | rfl
    rw [hsl] at hstep
    by_cases hpure : isPureSlOp op = true
    · simp only [hpure, ↓reduceIte] at hstep
      by_cases hnone : (stepActive (mkSlBase tx idx stk alt) op).error.isNone = true
      · simp only [hnone, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        have hok : (stepActive (mkSlBase tx idx stk alt) op).error = none :=
          Option.isNone_iff_eq_none.mp hnone
        apply runsTo_step_eq _ _ op rfl hip hop
        rw [stepOne_eq_stepActive_of_pure hact hpure]
        exact stepActive_pure_mono op hpure
          { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          hcfg hok
      · simp [hnone] at hstep
    · simp [hpure] at hstep

/-- **Main Verified Straight-Line Soundness Theorem:**
    Any opcode slice `[ip0 .. ip0 + slice.length)` that succeeds under `slRun`
    (with pure `OkCfg` CashVM steps + certified `OracleSound` `OP_INVOKE`s)
    satisfies `RunsTo cost` in the exact `CashVM.runLoop` semantics! -/
theorem slRun_sound {ops : Array Opcode} {ip0 : Nat} {slice : List Opcode}
    (hslice : (ops.toList.drop ip0).take slice.length = slice)
    (hlen : ip0 + slice.length ≤ ops.size)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {ora : M2CalleeOracle} (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    {cs : Nat} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {stk alt stk' alt' : List ByteArray} {cost : Nat}
    (hrun : slRun ora tx idx slice stk alt = some (stk', alt', cost)) :
    RunsTo cost
      { ops := ops, ip := ip0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip0 + slice.length, codeSep := cs, stack := stk', altStack := alt',
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction slice generalizing ip0 stk alt stk' alt' cost with
  | nil =>
    simp only [slRun, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl⟩
    simpa using runsTo_refl
      { ops := ops, ip := ip0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  | cons op rest ih =>
    simp only [slRun] at hrun
    cases hs : slStep ora tx idx op stk alt with
    | none => simp [hs] at hrun
    | some r1 =>
      rcases r1 with ⟨s1, a1, c1⟩
      simp only [hs] at hrun
      cases hr : slRun ora tx idx rest s1 a1 with
      | none => simp [hr] at hrun
      | some r2 =>
        rcases r2 with ⟨s2, a2, c2⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        have hip : ip0 < ops.size := by simp only [List.length_cons] at hlen; omega
        have hop : ops[ip0]'hip = op := by
          have hd : ops.toList.drop ip0 = (ops.toList[ip0]'(by simpa using hip)) :: ops.toList.drop (ip0 + 1) :=
            List.drop_eq_getElem_cons (by simpa using hip)
          rw [hd] at hslice
          simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at hslice
          simpa using hslice.1
        have hdrop : (ops.toList.drop (ip0 + 1)).take rest.length = rest := by
          have hd : ops.toList.drop ip0 = (ops.toList[ip0]'(by simpa using hip)) :: ops.toList.drop (ip0 + 1) :=
            List.drop_eq_getElem_cons (by simpa using hip)
          rw [hd] at hslice
          simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at hslice
          exact hslice.2
        have hstep1 := slStep_sound hip hop hcfg hora (cs := cs) hact hs
        have hrest := ih hdrop (by simp only [List.length_cons] at hlen; omega) hr
        have hcomb := runsTo_trans hstep1 hrest
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcomb

/-- Convenience wrapper for certifying an entire straight-line function `ops` (`ip = 0 .. ops.size`). -/
theorem slRun_full_sound {ops : Array Opcode}
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {ora : M2CalleeOracle} (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    {cs : Nat} {ctrl : List ControlEntry} (hact : executionIsActive ctrl = true)
    {stk alt stk' alt' : List ByteArray} {cost : Nat}
    (hrun : slRun ora tx idx ops.toList stk alt = some (stk', alt', cost)) :
    RunsTo cost
      { ops := ops, ip := 0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ops.size, codeSep := cs, stack := stk', altStack := alt',
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h1 := slRun_sound (ops := ops) (ip0 := 0) (slice := ops.toList) (cs := cs)
    (by simp) (by simp) hcfg hora hact hrun
  simpa using h1

/-! ## Section 4: Full Structured Control-Flow + Oracle Executor (`m2Exec_sound`) -/

theorem executionIsActive_append (l1 l2 : List ControlEntry) :
    executionIsActive (l1 ++ l2) = (executionIsActive l1 && executionIsActive l2) := by
  induction l1 with
  | nil => simp [executionIsActive]
  | cons e rest ih =>
    cases e with
    | cond b =>
      cases b
      · simp [executionIsActive]
      · simp [executionIsActive, ih]
    | loop _ _ => simp [executionIsActive, ih]
    | callFrame _ _ _ => simp [executionIsActive, ih]

/-- Single structured CashVM step (control flow + pure opcodes + certified oracle `OP_INVOKE`). -/
def m2Step1 (ora : M2CalleeOracle) (tx : Tx) (idx : Nat) (ip : Nat) (op : Opcode)
    (stk alt : List ByteArray) (locCtrl : List ControlEntry) :
    Option (Nat × List ByteArray × List ByteArray × List ControlEntry × Nat) :=
  if !executionIsActive locCtrl then
    match op with
    | .opIf | .opNotIf => some (ip + 1, stk, alt, .cond false :: locCtrl, 1)
    | .opElse =>
      match locCtrl with
      | .cond b :: rest => some (ip + 1, stk, alt, .cond (!b) :: rest, 1)
      | _ => none
    | .opEndIf =>
      match locCtrl with
      | .cond _ :: rest => some (ip + 1, stk, alt, rest, 1)
      | _ => none
    | .opBegin => some (ip + 1, stk, alt, .loop 0 true :: locCtrl, 1)
    | .opUntil =>
      match locCtrl with
      | .loop _ true :: rest => some (ip + 1, stk, alt, rest, 1)
      | _ => none
    | _ => some (ip + 1, stk, alt, locCtrl, 1)
  else
    match op with
    | .opIf =>
      match stk with
      | cond :: rest => some (ip + 1, rest, alt, .cond (toBool cond) :: locCtrl, 1)
      | [] => none
    | .opNotIf =>
      match stk with
      | cond :: rest => some (ip + 1, rest, alt, .cond (!toBool cond) :: locCtrl, 1)
      | [] => none
    | .opElse =>
      match locCtrl with
      | .cond b :: rest => some (ip + 1, stk, alt, .cond (!b) :: rest, 1)
      | _ => none
    | .opEndIf =>
      match locCtrl with
      | .cond _ :: rest => some (ip + 1, stk, alt, rest, 1)
      | _ => none
    | .opBegin => some (ip + 1, stk, alt, .loop ip false :: locCtrl, 1)
    | .opUntil =>
      match locCtrl with
      | .loop startIp false :: rest =>
        match stk with
        | cond :: srest =>
          if toBool cond then some (ip + 1, srest, alt, rest, 1)
          else some (startIp + 1, srest, alt, locCtrl, 1)
        | [] => none
      | _ => none
    | _ =>
      match slStep ora tx idx op stk alt with
      | none => none
      | some (s1, a1, c1) => some (ip + 1, s1, a1, locCtrl, c1)

/-- Full structured CashVM evaluator (handling `IF`/`NOTIF`/`ELSE`/`ENDIF`, `BEGIN`/`UNTIL`,
    all pure opcodes under `VmConfig.bch2026`, and `OP_INVOKE` via a certified `M2CalleeOracle`). -/
def m2Exec (ora : M2CalleeOracle) (ops : Array Opcode) (tx : Tx) (idx : Nat) :
    Nat → Nat → List ByteArray → List ByteArray → List ControlEntry →
      Option (List ByteArray × List ByteArray × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, ip, stk, alt, locCtrl =>
    if hip : ip < ops.size then
      match m2Step1 ora tx idx ip (ops[ip]'hip) stk alt locCtrl with
      | none => none
      | some (ip1, s1, a1, ctrl1, c1) =>
        match m2Exec ora ops tx idx fuel ip1 s1 a1 ctrl1 with
        | none => none
        | some (s2, a2, c2) => some (s2, a2, c1 + c2)
    else
      if ip == ops.size && locCtrl.isEmpty then some (stk, alt, 0) else none

private def isCtrlOpcode : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => true
  | _ => false

private theorem m2Step1_inactive_nonCtrl {st : VmState} {op : Opcode}
    (hact : executionIsActive st.controlStack = false) (hnc : isCtrlOpcode op = false) :
    stepOne st op = { st with ip := st.ip + 1 } := by
  unfold stepOne
  simp only [hact, Bool.not_false, ↓reduceIte]
  cases op <;> first | rfl | (simp [isCtrlOpcode] at hnc)

private theorem m2Step1_active_nonCtrl_eq (ora : M2CalleeOracle) (tx : Tx) (idx ip : Nat) (op : Opcode)
    (stk alt : List ByteArray) (locCtrl : List ControlEntry)
    (hact : executionIsActive locCtrl = true) (hnc : isCtrlOpcode op = false) :
    m2Step1 ora tx idx ip op stk alt locCtrl =
      match slStep ora tx idx op stk alt with
      | none => none
      | some (s1, a1, c1) => some (ip + 1, s1, a1, locCtrl, c1) := by
  unfold m2Step1
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases op <;> first | rfl | (simp [isCtrlOpcode] at hnc)

private theorem m2Step1_inactive_nonCtrl_eq (ora : M2CalleeOracle) (tx : Tx) (idx ip : Nat) (op : Opcode)
    (stk alt : List ByteArray) (locCtrl : List ControlEntry)
    (hact : executionIsActive locCtrl = false) (hnc : isCtrlOpcode op = false) :
    m2Step1 ora tx idx ip op stk alt locCtrl = some (ip + 1, stk, alt, locCtrl, 1) := by
  unfold m2Step1
  simp only [hact, Bool.not_false, ↓reduceIte]
  cases op <;> first | rfl | (simp [isCtrlOpcode] at hnc)

theorem m2Step1_sound {ora : M2CalleeOracle} {ops : Array Opcode} {tx : Tx} {idx : Nat}
    {cfg : VmConfig} {fn : List (ByteArray × ByteArray)} {cs : Nat} {outerCtrl : List ControlEntry}
    (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    (hOuterAct : executionIsActive outerCtrl = true)
    {ip ip1 : Nat} (hip : ip < ops.size) {op : Opcode} (hop : ops[ip]'hip = op)
    {stk alt s1 a1 : List ByteArray} {locCtrl ctrl1 : List ControlEntry} {c1 : Nat}
    (hstep : m2Step1 ora tx idx ip op stk alt locCtrl = some (ip1, s1, a1, ctrl1, c1)) :
    RunsTo c1
      { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
        controlStack := locCtrl ++ outerCtrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip1, codeSep := cs, stack := s1, altStack := a1,
        controlStack := ctrl1 ++ outerCtrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactEq : executionIsActive (locCtrl ++ outerCtrl) = executionIsActive locCtrl := by
    rw [executionIsActive_append, hOuterAct, Bool.and_true]
  by_cases hact : executionIsActive locCtrl = true
  · have hactFull : executionIsActive (locCtrl ++ outerCtrl) = true := by rw [hactEq]; exact hact
    by_cases hctrl : isCtrlOpcode op = true
    · unfold m2Step1 at hstep
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      cases op with
      | opIf =>
        cases stk with
        | nil => simp at hstep
        | cons cond rest =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
          apply runsTo_step_eq _ _ .opIf rfl hip hop
          unfold stepOne; simp [hactFull]
      | opNotIf =>
        cases stk with
        | nil => simp at hstep
        | cons cond rest =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
          apply runsTo_step_eq _ _ .opNotIf rfl hip hop
          unfold stepOne; simp [hactFull]
      | opElse =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | cond b =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
            apply runsTo_step_eq _ _ .opElse rfl hip hop
            unfold stepOne; simp [hactFull]
          | loop _ _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | opEndIf =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | cond b =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
            apply runsTo_step_eq _ _ .opEndIf rfl hip hop
            unfold stepOne; simp [hactFull]
          | loop _ _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | opBegin =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
        apply runsTo_step_eq _ _ .opBegin rfl hip hop
        unfold stepOne; simp [hactFull]
      | opUntil =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | loop startIp inact =>
            cases inact with
            | true => simp at hstep
            | false =>
              cases stk with
              | nil => simp at hstep
              | cons cond srest =>
                by_cases hb : toBool cond = true
                · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  apply runsTo_step_eq _ _ .opUntil rfl hip hop
                  simp only [List.cons_append] at hactFull
                  unfold stepOne; simp [hactFull, hb]
                · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  apply runsTo_step_eq _ _ .opUntil rfl hip hop
                  simp only [List.cons_append] at hactFull
                  unfold stepOne; simp [hactFull, hb]
          | cond _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | _ => simp [isCtrlOpcode] at hctrl
    · have hnc : isCtrlOpcode op = false := Bool.eq_false_iff.mpr hctrl
      rw [m2Step1_active_nonCtrl_eq ora tx idx ip op stk alt locCtrl hact hnc] at hstep
      cases hs : slStep ora tx idx op stk alt with
      | none => simp [hs] at hstep
      | some r =>
        rcases r with ⟨sx, ax, cx⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact slStep_sound hip hop hcfg hora (cs := cs) hactFull hs
  · have hactF : executionIsActive locCtrl = false := Bool.eq_false_iff.mpr hact
    have hactFullF : executionIsActive (locCtrl ++ outerCtrl) = false := by rw [hactEq]; exact hactF
    by_cases hctrl : isCtrlOpcode op = true
    · unfold m2Step1 at hstep
      simp only [hactF, Bool.not_false, ↓reduceIte] at hstep
      cases op with
      | opIf =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
        apply runsTo_step_eq _ _ .opIf rfl hip hop
        unfold stepOne; simp [hactFullF]
      | opNotIf =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
        apply runsTo_step_eq _ _ .opNotIf rfl hip hop
        unfold stepOne; simp [hactFullF]
      | opElse =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | cond b =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
            apply runsTo_step_eq _ _ .opElse rfl hip hop
            unfold stepOne; simp [hactFullF]
          | loop _ _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | opEndIf =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | cond b =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
            apply runsTo_step_eq _ _ .opEndIf rfl hip hop
            unfold stepOne; simp [hactFullF]
          | loop _ _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | opBegin =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
        apply runsTo_step_eq _ _ .opBegin rfl hip hop
        unfold stepOne; simp [hactFullF]
      | opUntil =>
        cases locCtrl with
        | nil => simp at hstep
        | cons ce rest =>
          cases ce with
          | loop startIp inact =>
            cases inact with
            | false => simp at hstep
            | true =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
              apply runsTo_step_eq _ _ .opUntil rfl hip hop
              simp only [List.cons_append] at hactFullF
              unfold stepOne; simp [hactFullF]
          | cond _ => simp at hstep
          | callFrame _ _ _ => simp at hstep
      | _ => simp [isCtrlOpcode] at hctrl
    · have hnc : isCtrlOpcode op = false := Bool.eq_false_iff.mpr hctrl
      rw [m2Step1_inactive_nonCtrl_eq ora tx idx ip op stk alt locCtrl hactF hnc] at hstep
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      rcases hstep with ⟨rfl, rfl, rfl, rfl, rfl⟩
      apply runsTo_step_eq _ _ op rfl hip hop
      exact m2Step1_inactive_nonCtrl hactFullF hnc

private theorem m2Exec_sound_aux {ora : M2CalleeOracle} {ops : Array Opcode} {tx : Tx} {idx : Nat}
    {cfg : VmConfig} {fn : List (ByteArray × ByteArray)} {cs : Nat} {outerCtrl : List ControlEntry}
    (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    (hOuterAct : executionIsActive outerCtrl = true) :
    ∀ (fuel ip : Nat) (stk alt : List ByteArray) (locCtrl : List ControlEntry)
      (stk' alt' : List ByteArray) (cost : Nat),
      m2Exec ora ops tx idx fuel ip stk alt locCtrl = some (stk', alt', cost) →
      RunsTo cost
        { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
          controlStack := locCtrl ++ outerCtrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ops.size, codeSep := cs, stack := stk', altStack := alt',
          controlStack := outerCtrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [m2Exec] at h
  | succ f ih =>
    intro ip stk alt locCtrl stk' alt' cost hrun
    unfold m2Exec at hrun
    split at hrun
    · rename_i hip
      cases hs : m2Step1 ora tx idx ip (ops[ip]'hip) stk alt locCtrl with
      | none => simp [hs] at hrun
      | some r1 =>
        rcases r1 with ⟨ip1, s1, a1, ctrl1, c1⟩
        simp only [hs] at hrun
        cases hm : m2Exec ora ops tx idx f ip1 s1 a1 ctrl1 with
        | none => simp [hm] at hrun
        | some r2 =>
          rcases r2 with ⟨s2, a2, c2⟩
          simp only [hm, Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl, rfl⟩
          have h1 := m2Step1_sound hcfg hora hOuterAct hip rfl (cs := cs) hs
          exact runsTo_trans h1 (ih ip1 s1 a1 ctrl1 s2 a2 c2 hm)
    · by_cases hdone : (ip == ops.size && locCtrl.isEmpty) = true
      · simp only [hdone, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hdone
        rcases hdone with ⟨rfl, rfl⟩
        simpa using runsTo_refl
          { ops := ops, ip := ops.size, codeSep := cs, stack := stk, altStack := alt,
            controlStack := outerCtrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      · simp [hdone] at hrun

/-- **Main Full Control-Flow + Oracle Soundness Theorem:**
    Any function `ops` whose structured execution under `m2Exec` with a certified `M2CalleeOracle`
    succeeds (`some (stk', alt', cost)`) satisfies `RunsTo cost` in exact `CashVM.runLoop`
    for ALL `OkCfg cfg`, ALL `cs`, and ALL active outer `controlStack`s! -/
theorem m2Exec_sound {ora : M2CalleeOracle} {ops : Array Opcode} {tx : Tx} {idx : Nat}
    {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    (hcfg : OkCfg cfg) (hora : OracleSound fn cfg ora)
    {fuel : Nat} {stk alt stk' alt' : List ByteArray} {cost : Nat}
    (hrun : m2Exec ora ops tx idx fuel 0 stk alt [] = some (stk', alt', cost)) :
    ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := ops, ip := 0, codeSep := cs, stack := stk, altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ops.size, codeSep := cs, stack := stk', altStack := alt',
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cs ctrl hact
  exact m2Exec_sound_aux hcfg hora hact fuel 0 stk alt [] stk' alt' cost hrun

end CashVM.WhirM2Blake3SlExec
