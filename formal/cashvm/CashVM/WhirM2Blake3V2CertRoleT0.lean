import CashVM.WhirM2Blake3V2CertRoleT0Part1
import CashVM.WhirM2Blake3V2CertMerkle

/-!
# Certified `whir-m2-blake3-v2` `ROLE_T0` (`fn93`, `id=0xdf`, 853 ops) — IN 5 (`T0-B+MK0`) & Unified Theorem

Completes full separate-specification certification of `ROLE_T0` (`m2v2FnOps_93`, 853 ops):
1. Exported chunked inactive control-stack skipper (`t0SkipCtrlStep` / `t0SkipCtrlRun` /
   `t0_runsTo_skip_inactive`), reused by `WhirM2Blake3V2CertRoleT1.lean`.
2. `fn93_t0b_phase1` (`ip = 415..647`): witness framing, `READ_HEAD_SHARED`, 5-shard Tree-0
   sibling reassembly (`IN5/IN4/IN1/IN6/IN2`) with `SPLIT_MIN_ZEROPAD` + exhaustion check,
   `PARSE_T0_QLIST`, `nB = max(0, m0 - 11)`, `CHECK_ZEROPAD` on `leavesB`, leaf hashing +
   IN 4 `hashesA` merge, `(q_i, h_i)` interleaving, and height-23 `MERKLE_PRUNED_N` (`fn84`)
   against `shared[0..32)`.
3. `fn93_t0b_phase2` (`ip = 660..750`) & `fn93_t0b_phase3` (`ip = 750..851`): `nB > 0`
   WHIR 6-level base-field fold + 19-iteration `gamma1`-power sum verification against `sumSBB`.
4. `cert_m2v2_fn93_ROLE_T0`: unified `FnSpec m2v2FnOps_93` covering BOTH IN 4 (`idx = 4`,
   `WhirM2V2RoleT0AValid`) and IN 5 (`idx = 5`, `WhirM2V2RoleT0BValid`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: Generic Inactive Control-Stack Skipper (reusable for `fn93` & `fn94`) -/

def t0SkipCtrlStep (op : Opcode) (inner : List ControlEntry) : Option (List ControlEntry) :=
  match op with
  | .opIf | .opNotIf => some (.cond false :: inner)
  | .opElse =>
    match inner with
    | .cond b :: rest => some (.cond (!b) :: rest)
    | _ => none
  | .opEndIf =>
    match inner with
    | .cond _ :: rest => some rest
    | _ => none
  | .opBegin => some (.loop 0 true :: inner)
  | .opUntil =>
    match inner with
    | .loop _ true :: rest => some rest
    | _ => none
  | _ => some inner

def t0SkipCtrlRun (ops : Array Opcode) (ip : Nat) :
    Nat → List ControlEntry → Option (List ControlEntry)
  | 0, inner => some inner
  | k + 1, inner =>
    match ops[ip]? with
    | none => none
    | some op =>
      match t0SkipCtrlStep op inner with
      | none => none
      | some inner' => t0SkipCtrlRun ops (ip + 1) k inner'

theorem t0_execActive_append_false (inner base : List ControlEntry)
    (hbase : executionIsActive base = false) :
    executionIsActive (inner ++ base) = false := by
  induction inner with
  | nil => exact hbase
  | cons e r ih =>
    cases e with
    | cond b =>
      cases b <;> simp [executionIsActive, ih]
    | loop s inact =>
      cases inact <;> simp [executionIsActive, ih]
    | callFrame _ _ _ =>
      simp [executionIsActive, ih]

theorem t0_runsTo_skip_inactive_ctrl (st : VmState) (len : Nat)
    (inner inner' base : List ControlEntry)
    (he : st.error = none)
    (hbase : executionIsActive base = false)
    (hc : st.controlStack = inner ++ base)
    (hrun : t0SkipCtrlRun st.ops st.ip len inner = some inner') :
    RunsTo len st { st with ip := st.ip + len, controlStack := inner' ++ base } := by
  induction len generalizing st inner with
  | zero =>
    simp only [t0SkipCtrlRun, Option.some.injEq] at hrun
    subst hrun
    have hst : { st with ip := st.ip + 0, controlStack := inner ++ base } = st := by
      cases st; simp at hc ⊢; exact hc.symm
    rw [hst]; exact runsTo_refl st
  | succ k ih =>
    simp only [t0SkipCtrlRun] at hrun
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
      cases hstepOpt : t0SkipCtrlStep op inner with
      | none => rw [hstepOpt] at hrun; cases hrun
      | some innerMid =>
        rw [hstepOpt] at hrun
        have hinact' : executionIsActive (inner ++ base) = false :=
          t0_execActive_append_false inner base hbase
        have hinact : executionIsActive st.controlStack = false := by rw [hc]; exact hinact'
        have h1 : RunsTo 1 st { st with ip := st.ip + 1, controlStack := innerMid ++ base } := by
          apply runsTo_step_eq st _ op he hip hop
          cases op with
          | opUntil =>
            cases inner with
            | nil => simp [t0SkipCtrlStep] at hstepOpt
            | cons e rest =>
              cases e with
              | loop s inact =>
                cases inact
                · simp [t0SkipCtrlStep] at hstepOpt
                · simp only [t0SkipCtrlStep, Option.some.injEq] at hstepOpt
                  subst hstepOpt
                  have hrInact : executionIsActive (rest ++ base) = false :=
                    t0_execActive_append_false rest base hbase
                  simp [stepOne, hinact, hinact', hrInact, hc]
              | _ => simp [t0SkipCtrlStep] at hstepOpt
          | opElse =>
            cases inner with
            | nil => simp [t0SkipCtrlStep] at hstepOpt
            | cons e rest =>
              cases e with
              | cond b =>
                simp only [t0SkipCtrlStep, Option.some.injEq] at hstepOpt
                subst hstepOpt; simp [stepOne, hc]
              | _ => simp [t0SkipCtrlStep] at hstepOpt
          | opEndIf =>
            cases inner with
            | nil => simp [t0SkipCtrlStep] at hstepOpt
            | cons e rest =>
              cases e with
              | cond b =>
                simp only [t0SkipCtrlStep, Option.some.injEq] at hstepOpt
                subst hstepOpt; simp [stepOne, hc]
              | _ => simp [t0SkipCtrlStep] at hstepOpt
          | opIf | opNotIf | opBegin =>
            simp only [t0SkipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
          | _ =>
            simp only [t0SkipCtrlStep, Option.some.injEq] at hstepOpt
            subst hstepOpt; simp [stepOne, hinact, hinact', hc]
        have hrest := ih { st with ip := st.ip + 1, controlStack := innerMid ++ base } innerMid he rfl hrun
        have hcomb := runsTo_trans h1 hrest
        have hipEq : st.ip + 1 + k = st.ip + (k + 1) := by omega
        have hcEq : 1 + k = k + 1 := by omega
        rw [hipEq, hcEq] at hcomb
        exact hcomb

theorem t0_runsTo_skip_inactive (st : VmState) (len : Nat)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hrun : t0SkipCtrlRun st.ops st.ip len [] = some []) :
    RunsTo len st { st with ip := st.ip + len } :=
  t0_runsTo_skip_inactive_ctrl st len [] [] st.controlStack he hinact rfl hrun

theorem t0_rt_skip_inactive {ops ip cs sk alt ctrl fn tx idx cfg len c stEnd}
    (hinact : executionIsActive ctrl = false)
    (hrun : t0SkipCtrlRun ops ip len [] = some [])
    (hrest : RunsTo c { ops := ops, ip := ip + len, codeSep := cs, stack := sk, altStack := alt,
                        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                        cfg := cfg, error := none } stEnd) :
    RunsTo (len + c) { ops := ops, ip := ip, codeSep := cs, stack := sk, altStack := alt,
                       controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx,
                       cfg := cfg, error := none } stEnd :=
  runsTo_trans (t0_runsTo_skip_inactive _ len rfl hinact hrun) hrest

theorem t0SkipCtrlRun_add (ops : Array Opcode) (ip k1 k2 : Nat) (s0 s1 s2 : List ControlEntry)
    (h1 : t0SkipCtrlRun ops ip k1 s0 = some s1)
    (h2 : t0SkipCtrlRun ops (ip + k1) k2 s1 = some s2) :
    t0SkipCtrlRun ops ip (k1 + k2) s0 = some s2 := by
  induction k1 generalizing ip s0 with
  | zero =>
    simp only [t0SkipCtrlRun, Option.some.injEq] at h1; subst h1
    simpa [Nat.add_zero] using h2
  | succ m ih =>
    simp only [t0SkipCtrlRun] at h1
    cases hget : ops[ip]? with
    | none => rw [hget] at h1; cases h1
    | some op =>
      rw [hget] at h1; dsimp only at h1
      cases hst : t0SkipCtrlStep op s0 with
      | none => rw [hst] at h1; cases h1
      | some sm =>
        rw [hst] at h1
        rw [show m + 1 + k2 = (m + k2) + 1 by omega]
        simp only [t0SkipCtrlRun, hget, hst]
        exact ih (ip + 1) sm h1 (by rw [show ip + 1 + m = ip + (m + 1) by omega]; exact h2)

theorem t0SkipCtrlRun_chunk (ops chunk : Array Opcode) (base lo len : Nat) (s0 : List ControlEntry)
    (hsz : lo + len ≤ chunk.size)
    (hget : ∀ j (hj : j < chunk.size), ∃ (hip : base + j < ops.size), ops[base + j]'hip = chunk[j]'hj) :
    t0SkipCtrlRun ops (base + lo) len s0 = t0SkipCtrlRun chunk lo len s0 := by
  induction len generalizing lo s0 with
  | zero => rfl
  | succ k ih =>
    simp only [t0SkipCtrlRun]
    have hlo : lo < chunk.size := by omega
    rcases hget lo hlo with ⟨hip, hop⟩
    rw [Array.getElem?_eq_getElem hip, Array.getElem?_eq_getElem hlo, hop]
    dsimp only
    cases hst : t0SkipCtrlStep (chunk[lo]'hlo) s0 with
    | none => rfl
    | some sm =>
      dsimp only
      rw [show base + lo + 1 = base + (lo + 1) by omega]
      exact ih (lo + 1) sm (by omega)

/-! ### Byte/Constant & Wide `fn15` Helpers -/

theorem t0_encodeNatFixed_decodeNatLE_list : ∀ (n : Nat) (l : List UInt8),
    l.length = n → encodeNatFixed n (decodeNatLE l) = l
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, b :: bs, h => by
    simp only [decodeNatLE, encodeNatFixed]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmod : UInt8.ofNat ((b.toNat + 256 * decodeNatLE bs) % 256) = b := by
      have h1 : (b.toNat + 256 * decodeNatLE bs) % 256 = b.toNat := by omega
      rw [h1]; exact UInt8.ofNat_toNat
    have hdiv : (b.toNat + 256 * decodeNatLE bs) / 256 = decodeNatLE bs := by omega
    rw [hmod, hdiv, t0_encodeNatFixed_decodeNatLE_list k bs (by simp at h; omega)]

theorem t0_encodeNatFixed_decodeNatLE_ba (n : Nat) (bs : ByteArray) (h : bs.size = n) :
    ByteArray.mk (encodeNatFixed n (decodeNatLE bs.data.toList)).toArray = bs := by
  apply ba_ext; apply Array.toList_inj.mp
  simp only [List.toList_toArray]
  exact t0_encodeNatFixed_decodeNatLE_list n bs.data.toList h

theorem t0_enc_23 : ByteArray.mk #[0x17] = encodeScriptNum (Int.ofNat 23) :=
  (encodeScriptNum_of_pos_bytes 23 [0x17] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- Wide-total version of `cert_m2v2_fn15_SPLIT_MIN_ZEROPAD` allowing `total ≤ 100000`
    (needed for `tot ≤ 11360` on IN 5's first shard split). -/
theorem cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide :
    FnSpec m2v2FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 33 ∧ fnOut = fn ∧
      ∃ (cap total maxLen : Nat) (blob : ByteArray) (rest : List ByteArray),
        cap ≤ 10000 ∧ total ≤ 100000 ∧ maxLen ≤ 10000 ∧
        blob.size = maxLen ∧ min total cap ≤ maxLen ∧
        blob.extract (min total cap) maxLen = m2v2ZeroBytes (maxLen - min total cap) ∧
        sin = encodeScriptNum (Int.ofNat cap) :: encodeScriptNum (Int.ofNat total) ::
              encodeScriptNum (Int.ofNat total) :: encodeScriptNum (Int.ofNat maxLen) :: blob :: rest ∧
        sout = blob.extract 0 (min total cap) :: rest ∧
        altOut = encodeScriptNum (Int.ofNat (total - min total cap)) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, cap, total, maxLen, blob, rest, hcap, htot, hmax, hbsz, hminLe, hzero, rfl, rfl, rfl⟩
  have hlk85 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_85
  have hfCap : FitsNum (Int.ofNat cap) := fitsNum_small cap (by omega)
  have hfTot : FitsNum (Int.ofNat total) := fitsNum_small total (by omega)
  have hfMin : FitsNum (Int.ofNat (min total cap)) := fitsNum_small (min total cap) (by omega)
  have hfDiff : FitsNum (Int.ofNat (total - min total cap)) := fitsNum_small (total - min total cap) (by omega)
  have hminEq : (if Int.ofNat total < Int.ofNat cap then Int.ofNat total else Int.ofNat cap) = Int.ofNat (min total cap) := by
    by_cases h : total < cap
    · have h1 : Int.ofNat total < Int.ofNat cap := Int.ofNat_lt.mpr h
      rw [ite_eq_left h1, Nat.min_eq_left (Nat.le_of_lt h)]
    · have h1 : ¬ (Int.ofNat total < Int.ofNat cap) := fun hc => h (Int.ofNat_lt.mp hc)
      rw [ite_eq_right h1, Nat.min_eq_right (by omega)]
  have hsubEq : Int.ofNat total - Int.ofNat (min total cap) = Int.ofNat (total - min total cap) :=
    (Int.ofNat_sub (Nat.min_le_left total cap)).symm
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1 + 26 + 0))))))) (by decide)
  apply rt_min hcfg hact (by decide) rfl hfTot hfCap
  rw [hminEq]
  apply rt_swap hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfTot hfMin (by rw [hsubEq]; exact hfDiff)
  rw [hsubEq]
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_fnSpec hact (by decide) rfl hlk85 decode_m2v2FnBody_85
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, min total cap, maxLen, rest, hbsz, hmax, hminLe, hzero, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 2: IN 5 (`idx = 5`, `T0-B+MK0`) Phases 1–3 (`ip = 415..851`) -/

/-- Phase 1A of IN 5 (`ip = 415..537`): framing checks, `READ_HEAD_SHARED`, 5-shard Tree-0
    sibling reassembly (`IN5/IN4/IN1/IN6/IN2`) with `SPLIT_MIN_ZEROPAD` + exhaustion check,
    pushing active shards `[sh0Act..sh4Act]` onto `altStack`. -/
theorem fn93_t0b_phase1a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp0 inp1 inp2 inp4 inp6 : TxInput) (mk0Shard0 sCount2 leavesB sumSBB : ByteArray) (alt : List ByteArray)
    (hSh0Sz : mk0Shard0.size = 4640) (hScSz : sCount2.size = 2) (hLvSz : leavesB.size = 4224) (hSumSz : sumSBB.size = 24)
    (hIn0 : tx.inputs[0]? = some inp0) (hIn0Sz : 9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000)
    (hIn0Pref : inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04])
    (hIn4 : tx.inputs[4]? = some inp4) (hIn4Sz : 9929 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000)
    (hIn4Pref : inp4.unlockingBytecode.extract 6214 6217 = ByteArray.mk #[0x4d, 0x80, 0x0e])
    (hIn1 : tx.inputs[1]? = some inp1) (hIn1Sz : 9671 ≤ inp1.unlockingBytecode.size ∧ inp1.unlockingBytecode.size ≤ 10000)
    (hIn1Pref : inp1.unlockingBytecode.extract 8932 8935 = ByteArray.mk #[0x4d, 0xe0, 0x02])
    (hIn6 : tx.inputs[6]? = some inp6) (hIn6Sz : 9894 ≤ inp6.unlockingBytecode.size ∧ inp6.unlockingBytecode.size ≤ 10000)
    (hIn6Pref : inp6.unlockingBytecode.extract 7875 7878 = ByteArray.mk #[0x4d, 0xe0, 0x07])
    (hIn2 : tx.inputs[2]? = some inp2) (hIn2Sz : 8863 ≤ inp2.unlockingBytecode.size ∧ inp2.unlockingBytecode.size ≤ 10000)
    (hIn2Pref : inp2.unlockingBytecode.extract 8604 8607 = ByteArray.mk #[0x4d, 0x00, 0x01])
    (hTotLe : decodeNatLE sCount2.data.toList * 32 ≤ 11360)
    (hRem5Zero :
      let tot := decodeNatLE sCount2.data.toList * 32
      let rem1 := tot - min tot 4640
      let rem2 := rem1 - min rem1 3712
      let rem3 := rem2 - min rem2 736
      let rem4 := rem3 - min rem3 2016
      rem4 - min rem4 256 = 0)
    (hPad0 : mk0Shard0.extract (min (decodeNatLE sCount2.data.toList * 32) 4640) 4640 =
             m2v2ZeroBytes (4640 - min (decodeNatLE sCount2.data.toList * 32) 4640))
    (hPad1 :
      let rem1 := decodeNatLE sCount2.data.toList * 32 - min (decodeNatLE sCount2.data.toList * 32) 4640
      (inp4.unlockingBytecode.extract 6217 9929).extract (min rem1 3712) 3712 = m2v2ZeroBytes (3712 - min rem1 3712))
    (hPad2 :
      let rem1 := decodeNatLE sCount2.data.toList * 32 - min (decodeNatLE sCount2.data.toList * 32) 4640
      let rem2 := rem1 - min rem1 3712
      (inp1.unlockingBytecode.extract 8935 9671).extract (min rem2 736) 736 = m2v2ZeroBytes (736 - min rem2 736))
    (hPad3 :
      let rem1 := decodeNatLE sCount2.data.toList * 32 - min (decodeNatLE sCount2.data.toList * 32) 4640
      let rem2 := rem1 - min rem1 3712
      let rem3 := rem2 - min rem2 736
      (inp6.unlockingBytecode.extract 7878 9894).extract (min rem3 2016) 2016 = m2v2ZeroBytes (2016 - min rem3 2016))
    (hPad4 :
      let rem1 := decodeNatLE sCount2.data.toList * 32 - min (decodeNatLE sCount2.data.toList * 32) 4640
      let rem2 := rem1 - min rem1 3712
      let rem3 := rem2 - min rem2 736
      let rem4 := rem3 - min rem3 2016
      (inp2.unlockingBytecode.extract 8607 8863).extract (min rem4 256) 256 = m2v2ZeroBytes (256 - min rem4 256)) :
    let shared := inp0.unlockingBytecode.extract 8122 9273
    let tot := decodeNatLE sCount2.data.toList * 32
    let t0 := min tot 4640
    let rem1 := tot - t0
    let t1 := min rem1 3712
    let rem2 := rem1 - t1
    let t2 := min rem2 736
    let rem3 := rem2 - t2
    let t3 := min rem3 2016
    let rem4 := rem3 - t3
    let t4 := min rem4 256
    let sh0Act := mk0Shard0.extract 0 t0
    let sh1Act := (inp4.unlockingBytecode.extract 6217 9929).extract 0 t1
    let sh2Act := (inp1.unlockingBytecode.extract 8935 9671).extract 0 t2
    let sh3Act := (inp6.unlockingBytecode.extract 7878 9894).extract 0 t3
    let sh4Act := (inp2.unlockingBytecode.extract 8607 8863).extract 0 t4
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 415, codeSep := cs,
        stack := [mk0Shard0, sCount2, leavesB, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 537, codeSep := cs,
        stack := [shared, leavesB, sumSBB],
        altStack := [sh0Act, sh1Act, sh2Act, sh3Act, sh4Act] ++ alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let sCount := decodeNatLE sCount2.data.toList
  let tot := sCount * 32
  let t0 := min tot 4640
  let rem1 := tot - t0
  let t1 := min rem1 3712
  let rem2 := rem1 - t1
  let t2 := min rem2 736
  let rem3 := rem2 - t2
  let t3 := min rem3 2016
  let rem4 := rem3 - t3
  let t4 := min rem4 256
  have hlkB9 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_37
  have hlkA3 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_15
  have hDecSc : decodeScriptNum (sCount2 ++ ByteArray.mk #[0x00]) = Int.ofNat sCount := by
    change decodeScriptNum (sCount2 ++ zeroByte) = Int.ofNat sCount
    rw [decodeScriptNum_append_zero]
  have hSliceHelper : ∀ (u : ByteArray) (off len : Nat), off + 3 + len ≤ u.size →
      (u.extract off u.size).extract 0 3 = u.extract off (off + 3) ∧
      ((u.extract off u.size).extract 3 (u.extract off u.size).size).extract 0 len = u.extract (off + 3) (off + 3 + len) ∧
      (u.extract (off + 3) (off + 3 + len)).size = len ∧
      len ≤ ((u.extract off u.size).extract 3 (u.extract off u.size).size).size := by
    intro u off len hle
    have hs1 : (u.extract off u.size).size = u.size - off := by rw [ba_size_extract _ off u.size (by omega)]; omega
    have h1 : (u.extract off u.size).extract 0 3 = u.extract off (off + 3) := by
      have h := ba_extract_extract u off u.size 0 3 (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero] at h; exact h
    have hmid : (u.extract off u.size).extract 3 (u.extract off u.size).size = u.extract (off + 3) u.size := by
      rw [hs1]
      have h := ba_extract_extract u off u.size 3 (u.size - off - 3) (by omega) (by omega)
      rw [show 3 + (u.size - off - 3) = u.size - off by omega, show off + 3 + (u.size - off - 3) = u.size by omega] at h
      exact h
    have h2 : ((u.extract off u.size).extract 3 (u.extract off u.size).size).extract 0 len = u.extract (off + 3) (off + 3 + len) := by
      rw [hmid]
      have h := ba_extract_extract u (off + 3) u.size 0 len (by omega) (by omega)
      rw [Nat.zero_add, Nat.add_zero] at h; exact h
    have h3 : (u.extract (off + 3) (off + 3 + len)).size = len := by rw [ba_size_extract _ (off + 3) _ (by omega)]; omega
    have h4 : len ≤ ((u.extract off u.size).extract 3 (u.extract off u.size).size).size := by
      rw [hmid, ba_size_extract _ (off + 3) u.size (by omega)]; omega
    exact ⟨h1, h2, h3, h4⟩
  have ⟨h4P, h4B, h4S, h4T⟩ := hSliceHelper inp4.unlockingBytecode 6214 3712 (by omega)
  have ⟨h1P, h1B, h1S, h1T⟩ := hSliceHelper inp1.unlockingBytecode 8932 736 (by omega)
  have ⟨h6P, h6B, h6S, h6T⟩ := hSliceHelper inp6.unlockingBytecode 7875 2016 (by omega)
  have ⟨h2P, h2B, h2S, h2T⟩ := hSliceHelper inp2.unlockingBytecode 8604 256 (by omega)
  rw [show 6214 + 3 = 6217 by omega] at h4P h4B h4S; rw [show 6217 + 3712 = 9929 by omega] at h4B h4S
  rw [show 8932 + 3 = 8935 by omega] at h1P h1B h1S; rw [show 8935 + 736 = 9671 by omega] at h1B h1S
  rw [show 7875 + 3 = 7878 by omega] at h6P h6B h6S; rw [show 7878 + 2016 = 9894 by omega] at h6B h6S
  rw [show 8604 + 3 = 8607 by omega] at h2P h2B h2S; rw [show 8607 + 256 = 8863 by omega] at h2B h2S
  apply Exists.intro
  apply rt_depth hact (ip93 415 (by decide)) (by rw [fn93_op_c10 15 (by decide)]; rfl)
  apply rt_smallInt 4 hact (ip93 416 (by decide)) (by rw [fn93_op_c10 16 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip93 417 (by decide)) (by rw [fn93_op_c10 17 (by decide)]; rfl)
    (fitsNum_small 4 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (ip93 418 (by decide)) (by rw [fn93_op_c10 18 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 419 (by decide)) (by rw [fn93_op_c10 19 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_size hact (ip93 420 (by decide)) (by rw [fn93_op_c10 20 (by decide)]; rfl)
  rw [show sumSBB.data.size = 24 from hSumSz]
  apply rt_nip hact (ip93 421 (by decide)) (by rw [fn93_op_c10 21 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 422 (by decide)) (by rw [fn93_op_c10 22 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_24]
  apply rt_numEqVerify hcfg hact (ip93 423 (by decide)) (by rw [fn93_op_c10 23 (by decide)]; rfl)
    (fitsNum_small 24 (by decide)) (fitsNum_small 24 (by decide)) rfl
  apply rt_smallInt 2 hact (ip93 424 (by decide)) (by rw [fn93_op_c10 24 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 425 (by decide)) (by rw [fn93_op_c10 25 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_size hact (ip93 426 (by decide)) (by rw [fn93_op_c10 26 (by decide)]; rfl)
  rw [show leavesB.data.size = 4224 from hLvSz]
  apply rt_nip hact (ip93 427 (by decide)) (by rw [fn93_op_c10 27 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 428 (by decide)) (by rw [fn93_op_c10 28 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_4224]
  apply rt_numEqVerify hcfg hact (ip93 429 (by decide)) (by rw [fn93_op_c10 29 (by decide)]; rfl)
    (fitsNum_small 4224 (by decide)) (fitsNum_small 4224 (by decide)) rfl
  apply rt_smallInt 1 hact (ip93 430 (by decide)) (by rw [fn93_op_c10 30 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 431 (by decide)) (by rw [fn93_op_c10 31 (by decide)]; rfl) (fitsNum_small 1 (by decide)) rfl
  apply rt_size hact (ip93 432 (by decide)) (by rw [fn93_op_c10 32 (by decide)]; rfl)
  rw [show sCount2.data.size = 2 from hScSz]
  apply rt_nip hact (ip93 433 (by decide)) (by rw [fn93_op_c10 33 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip93 434 (by decide)) (by rw [fn93_op_c10 34 (by decide)]; rfl)
  apply rt_numEqVerify hcfg hact (ip93 435 (by decide)) (by rw [fn93_op_c10 35 (by decide)]; rfl)
    (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip93 436 (by decide)) (by rw [fn93_op_c10 36 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn37_READ_HEAD_SHARED hact (ip93 437 (by decide)) (by rw [fn93_op_c10 37 (by decide)]; rfl) hlkB9 decode_m2v2FnBody_37
    ⟨hcfg, rfl, rfl, rfl, inp0, _, hIn0, hIn0Sz.1, hIn0Sz.2, hIn0Pref, rfl, rfl⟩
  apply rt_smallInt 2 hact (ip93 438 (by decide)) (by rw [fn93_op_c10 38 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip93 439 (by decide)) (by rw [fn93_op_c10 39 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip93 440 (by decide)) (by rw [fn93_op_c11 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_cat hcfg hact (ip93 441 (by decide)) (by rw [fn93_op_c11 1 (by decide)]; rfl)
    (by rw [t0_ba_data_size_append, hScSz]; decide)
  apply rt_bin2num hcfg hact (ip93 442 (by decide)) (by rw [fn93_op_c11 2 (by decide)]; rfl)
    (by rw [t0_ba_data_size_append, hScSz]; decide)
    (by rw [hDecSc]; exact fitsNum_small sCount (by omega))
  rw [hDecSc]
  apply rt_smallInt 5 hact (ip93 443 (by decide)) (by rw [fn93_op_c11 3 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip93 444 (by decide)) (by rw [fn93_op_c11 4 (by decide)]; rfl)
    (fitsNum_small sCount (by omega)) (fitsNum_small 5 (by decide)) (by decide)
    (by rw [t0_ofNat_mul, show sCount * 2 ^ 5 = tot by omega]; exact fitsNum_small tot (by omega))
  rw [t0_ofNat_mul, show sCount * 2 ^ 5 = tot by omega]
  apply rt_toAlt hact (ip93 445 (by decide)) (by rw [fn93_op_c11 5 (by decide)]; rfl)
  -- Shard 0 (IN 5, 4640 B)
  apply rt_swap hact (ip93 446 (by decide)) (by rw [fn93_op_c11 6 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 447 (by decide)) (by rw [fn93_op_c11 7 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_4640]
  apply rt_fromAlt hact (ip93 448 (by decide)) (by rw [fn93_op_c11 8 (by decide)]; rfl)
  apply rt_dup hact (ip93 449 (by decide)) (by rw [fn93_op_c11 9 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 450 (by decide)) (by rw [fn93_op_c11 10 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_4640]
  apply rt_push (.direct 1) _ hcfg hact (ip93 451 (by decide)) (by rw [fn93_op_c11 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide hact (ip93 452 (by decide)) (by rw [fn93_op_c11 12 (by decide)]; rfl) hlkA3 decode_m2v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 4640, tot, 4640, mk0Shard0, _, by decide, by omega, by decide, hSh0Sz, by omega, hPad0, rfl, rfl, rfl⟩
  -- Shard 1 (IN 4 @ 6214, 3712 B)
  apply rt_smallInt 4 hact (ip93 453 (by decide)) (by rw [fn93_op_c11 13 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip93 454 (by decide)) (by rw [fn93_op_c11 14 (by decide)]; rfl) (fitsNum_small 4 (by decide)) hIn4 hIn4Sz.2
  apply rt_push (.direct 2) _ hcfg hact (ip93 455 (by decide)) (by rw [fn93_op_c11 15 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_6214]
  apply rt_split hcfg hact (ip93 456 (by decide)) (by rw [fn93_op_c11 16 (by decide)]; rfl) (fitsNum_small 6214 (by decide)) (by omega)
  apply rt_nip hact (ip93 457 (by decide)) (by rw [fn93_op_c11 17 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip93 458 (by decide)) (by rw [fn93_op_c11 18 (by decide)]; rfl)
  apply rt_split hcfg hact (ip93 459 (by decide)) (by rw [fn93_op_c11 19 (by decide)]; rfl) (fitsNum_small 3 (by decide))
    (by rw [ba_size_extract _ 6214 _ (by omega)]; omega)
  apply rt_swap hact (ip93 460 (by decide)) (by rw [fn93_op_c11 20 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip93 461 (by decide)) (by rw [fn93_op_c11 21 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip93 462 (by decide)) (by rw [fn93_op_c11 22 (by decide)]; rfl) (by rw [h4P]; exact hIn4Pref)
  apply rt_push (.direct 2) _ hcfg hact (ip93 463 (by decide)) (by rw [fn93_op_c11 23 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_3712]
  apply rt_split hcfg hact (ip93 464 (by decide)) (by rw [fn93_op_c11 24 (by decide)]; rfl) (fitsNum_small 3712 (by decide)) h4T
  rw [h4B]
  apply rt_drop hact (ip93 465 (by decide)) (by rw [fn93_op_c11 25 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 466 (by decide)) (by rw [fn93_op_c11 26 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_3712]
  apply rt_fromAlt hact (ip93 467 (by decide)) (by rw [fn93_op_c11 27 (by decide)]; rfl)
  apply rt_dup hact (ip93 468 (by decide)) (by rw [fn93_op_c11 28 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 469 (by decide)) (by rw [fn93_op_c11 29 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_3712]
  apply rt_push (.direct 1) _ hcfg hact (ip93 470 (by decide)) (by rw [fn93_op_c11 30 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide hact (ip93 471 (by decide)) (by rw [fn93_op_c11 31 (by decide)]; rfl) hlkA3 decode_m2v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 3712, rem1, 3712, inp4.unlockingBytecode.extract 6217 9929, _, by decide, by omega, by decide, h4S, by omega, hPad1, rfl, rfl, rfl⟩
  -- Shard 2 (IN 1 @ 8932, 736 B)
  apply rt_smallInt 1 hact (ip93 472 (by decide)) (by rw [fn93_op_c11 32 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip93 473 (by decide)) (by rw [fn93_op_c11 33 (by decide)]; rfl) (fitsNum_small 1 (by decide)) hIn1 hIn1Sz.2
  apply rt_push (.direct 2) _ hcfg hact (ip93 474 (by decide)) (by rw [fn93_op_c11 34 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_8932]
  apply rt_split hcfg hact (ip93 475 (by decide)) (by rw [fn93_op_c11 35 (by decide)]; rfl) (fitsNum_small 8932 (by decide)) (by omega)
  apply rt_nip hact (ip93 476 (by decide)) (by rw [fn93_op_c11 36 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip93 477 (by decide)) (by rw [fn93_op_c11 37 (by decide)]; rfl)
  apply rt_split hcfg hact (ip93 478 (by decide)) (by rw [fn93_op_c11 38 (by decide)]; rfl) (fitsNum_small 3 (by decide))
    (by rw [ba_size_extract _ 8932 _ (by omega)]; omega)
  apply rt_swap hact (ip93 479 (by decide)) (by rw [fn93_op_c11 39 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip93 480 (by decide)) (by rw [fn93_op_c12 0 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip93 481 (by decide)) (by rw [fn93_op_c12 1 (by decide)]; rfl) (by rw [h1P]; exact hIn1Pref)
  apply rt_push (.direct 2) _ hcfg hact (ip93 482 (by decide)) (by rw [fn93_op_c12 2 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_736]
  apply rt_split hcfg hact (ip93 483 (by decide)) (by rw [fn93_op_c12 3 (by decide)]; rfl) (fitsNum_small 736 (by decide)) h1T
  rw [h1B]
  apply rt_drop hact (ip93 484 (by decide)) (by rw [fn93_op_c12 4 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 485 (by decide)) (by rw [fn93_op_c12 5 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_736]
  apply rt_fromAlt hact (ip93 486 (by decide)) (by rw [fn93_op_c12 6 (by decide)]; rfl)
  apply rt_dup hact (ip93 487 (by decide)) (by rw [fn93_op_c12 7 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 488 (by decide)) (by rw [fn93_op_c12 8 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_736]
  apply rt_push (.direct 1) _ hcfg hact (ip93 489 (by decide)) (by rw [fn93_op_c12 9 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide hact (ip93 490 (by decide)) (by rw [fn93_op_c12 10 (by decide)]; rfl) hlkA3 decode_m2v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 736, rem2, 736, inp1.unlockingBytecode.extract 8935 9671, _, by decide, by omega, by decide, h1S, by omega, hPad2, rfl, rfl, rfl⟩
  -- Shard 3 (IN 6 @ 7875, 2016 B)
  apply rt_smallInt 6 hact (ip93 491 (by decide)) (by rw [fn93_op_c12 11 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip93 492 (by decide)) (by rw [fn93_op_c12 12 (by decide)]; rfl) (fitsNum_small 6 (by decide)) hIn6 hIn6Sz.2
  apply rt_push (.direct 2) _ hcfg hact (ip93 493 (by decide)) (by rw [fn93_op_c12 13 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_7875]
  apply rt_split hcfg hact (ip93 494 (by decide)) (by rw [fn93_op_c12 14 (by decide)]; rfl) (fitsNum_small 7875 (by decide)) (by omega)
  apply rt_nip hact (ip93 495 (by decide)) (by rw [fn93_op_c12 15 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip93 496 (by decide)) (by rw [fn93_op_c12 16 (by decide)]; rfl)
  apply rt_split hcfg hact (ip93 497 (by decide)) (by rw [fn93_op_c12 17 (by decide)]; rfl) (fitsNum_small 3 (by decide))
    (by rw [ba_size_extract _ 7875 _ (by omega)]; omega)
  apply rt_swap hact (ip93 498 (by decide)) (by rw [fn93_op_c12 18 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip93 499 (by decide)) (by rw [fn93_op_c12 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip93 500 (by decide)) (by rw [fn93_op_c12 20 (by decide)]; rfl) (by rw [h6P]; exact hIn6Pref)
  apply rt_push (.direct 2) _ hcfg hact (ip93 501 (by decide)) (by rw [fn93_op_c12 21 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_2016]
  apply rt_split hcfg hact (ip93 502 (by decide)) (by rw [fn93_op_c12 22 (by decide)]; rfl) (fitsNum_small 2016 (by decide)) h6T
  rw [h6B]
  apply rt_drop hact (ip93 503 (by decide)) (by rw [fn93_op_c12 23 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 504 (by decide)) (by rw [fn93_op_c12 24 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_2016]
  apply rt_fromAlt hact (ip93 505 (by decide)) (by rw [fn93_op_c12 25 (by decide)]; rfl)
  apply rt_dup hact (ip93 506 (by decide)) (by rw [fn93_op_c12 26 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 507 (by decide)) (by rw [fn93_op_c12 27 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_2016]
  apply rt_push (.direct 1) _ hcfg hact (ip93 508 (by decide)) (by rw [fn93_op_c12 28 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide hact (ip93 509 (by decide)) (by rw [fn93_op_c12 29 (by decide)]; rfl) hlkA3 decode_m2v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 2016, rem3, 2016, inp6.unlockingBytecode.extract 7878 9894, _, by decide, by omega, by decide, h6S, by omega, hPad3, rfl, rfl, rfl⟩
  -- Shard 4 (IN 2 @ 8604, 256 B)
  apply rt_smallInt 2 hact (ip93 510 (by decide)) (by rw [fn93_op_c12 30 (by decide)]; rfl)
  apply rt_inputBytecode hcfg hact (ip93 511 (by decide)) (by rw [fn93_op_c12 31 (by decide)]; rfl) (fitsNum_small 2 (by decide)) hIn2 hIn2Sz.2
  apply rt_push (.direct 2) _ hcfg hact (ip93 512 (by decide)) (by rw [fn93_op_c12 32 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_8604]
  apply rt_split hcfg hact (ip93 513 (by decide)) (by rw [fn93_op_c12 33 (by decide)]; rfl) (fitsNum_small 8604 (by decide)) (by omega)
  apply rt_nip hact (ip93 514 (by decide)) (by rw [fn93_op_c12 34 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip93 515 (by decide)) (by rw [fn93_op_c12 35 (by decide)]; rfl)
  apply rt_split hcfg hact (ip93 516 (by decide)) (by rw [fn93_op_c12 36 (by decide)]; rfl) (fitsNum_small 3 (by decide))
    (by rw [ba_size_extract _ 8604 _ (by omega)]; omega)
  apply rt_swap hact (ip93 517 (by decide)) (by rw [fn93_op_c12 37 (by decide)]; rfl)
  apply rt_push (.direct 3) _ hcfg hact (ip93 518 (by decide)) (by rw [fn93_op_c12 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_eqVerify hact (ip93 519 (by decide)) (by rw [fn93_op_c12 39 (by decide)]; rfl) (by rw [h2P]; exact hIn2Pref)
  apply rt_push (.direct 2) _ hcfg hact (ip93 520 (by decide)) (by rw [fn93_op_c13 0 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_256]
  apply rt_split hcfg hact (ip93 521 (by decide)) (by rw [fn93_op_c13 1 (by decide)]; rfl) (fitsNum_small 256 (by decide)) h2T
  rw [h2B]
  apply rt_drop hact (ip93 522 (by decide)) (by rw [fn93_op_c13 2 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 523 (by decide)) (by rw [fn93_op_c13 3 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_256]
  apply rt_fromAlt hact (ip93 524 (by decide)) (by rw [fn93_op_c13 4 (by decide)]; rfl)
  apply rt_dup hact (ip93 525 (by decide)) (by rw [fn93_op_c13 5 (by decide)]; rfl)
  apply rt_push (.direct 2) _ hcfg hact (ip93 526 (by decide)) (by rw [fn93_op_c13 6 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_256]
  apply rt_push (.direct 1) _ hcfg hact (ip93 527 (by decide)) (by rw [fn93_op_c13 7 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn15_SPLIT_MIN_ZEROPAD_wide hact (ip93 528 (by decide)) (by rw [fn93_op_c13 8 (by decide)]; rfl) hlkA3 decode_m2v2FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 256, rem4, 256, inp2.unlockingBytecode.extract 8607 8863, _, by decide, by omega, by decide, h2S, by omega, hPad4, rfl, rfl, rfl⟩
  -- Exhaustion check + move 5 active shards to altStack
  apply rt_fromAlt hact (ip93 529 (by decide)) (by rw [fn93_op_c13 9 (by decide)]; rfl)
  rw [show rem4 - t4 = 0 from hRem5Zero]
  apply rt_not hcfg hact (ip93 530 (by decide)) (by rw [fn93_op_c13 10 (by decide)]; rfl) (fitsNum_small 0 (by decide))
  apply rt_verify hact (ip93 531 (by decide)) (by rw [fn93_op_c13 11 (by decide)]; rfl)
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide]; exact toBool_one_true)
  apply rt_toAlt hact (ip93 532 (by decide)) (by rw [fn93_op_c13 12 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 533 (by decide)) (by rw [fn93_op_c13 13 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 534 (by decide)) (by rw [fn93_op_c13 14 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 535 (by decide)) (by rw [fn93_op_c13 15 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 536 (by decide)) (by rw [fn93_op_c13 16 (by decide)]; rfl)
  exact runsTo_refl _

/-- Phase 1B of IN 5 (`ip = 537..647`): `PARSE_T0_QLIST`, `nB = max(0, m0 - 11)`, `CHECK_ZEROPAD`
    on `leavesB`, leaf SHA-256 loop, `READ_IN4_T0A_OUT` merge, `(q_i, h_i)` interleave loop,
    height-23 `MERKLE_PRUNED_N` (`fn84`), and slicing `qB = q0Blob[4*nA..4*m0)`. -/
theorem fn93_t0b_phase1b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (inp4 : TxInput) (m0 : Nat) (shared leavesB sumSBB : ByteArray)
    (sh0Act sh1Act sh2Act sh3Act sh4Act : ByteArray) (alt : List ByteArray)
    (hSharedSz : shared.size = 1151) (hLvSz : leavesB.size = 4224)
    (hIn4 : tx.inputs[4]? = some inp4) (hIn4Sz : 403 ≤ inp4.unlockingBytecode.size ∧ inp4.unlockingBytecode.size ≤ 10000)
    (hIn4Pref0 : inp4.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x90, 0x01])
    (hm0Lo : 1 ≤ m0) (hm0Hi : m0 ≤ 19)
    (hm0Dec : decodeNatLE (shared.extract 984 985).data.toList = m0)
    (hm0Pad : shared.extract (985 + 4 * m0) 1061 = m2v2ZeroBytes (76 - 4 * m0))
    (hLvPad : leavesB.extract (528 * (m0 - min m0 11)) 4224 = m2v2ZeroBytes (4224 - 528 * (m0 - min m0 11)))
    (hShSz : ∀ b ∈ [sh4Act, sh3Act, sh2Act, sh1Act, sh0Act], b.size ≤ 10000 ∧ b.size % 32 = 0)
    (hQLt : ∀ i < m0, readU32LE (shared.extract 985 (985 + 4 * m0)) (4 * i) < 8388608)
    (hMerkle :
      let q0Blob := shared.extract 985 (985 + 4 * m0)
      let nA := min m0 11
      let nB := m0 - nA
      let hashesA := (inp4.unlockingBytecode.extract 3 403).extract 48 (48 + 32 * nA)
      let hashesB := m2v2HashChunks 528 (leavesB.extract 0 (528 * nB)) 0 nB
      merkleDfsAux 23 (m2v2ZipMerkleLeaves q0Blob (hashesA ++ hashesB) 0 m0)
        (concatBytes [sh0Act, sh1Act, sh2Act, sh3Act, sh4Act]) [] = some (shared.extract 0 32)) :
    let q0Blob := shared.extract 985 (985 + 4 * m0)
    let mults := shared.extract 1061 1080
    let nA := min m0 11
    let nB := m0 - nA
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 537, codeSep := cs,
        stack := [shared, leavesB, sumSBB],
        altStack := [sh0Act, sh1Act, sh2Act, sh3Act, sh4Act] ++ alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 647, codeSep := cs,
        stack := [leavesB.extract 0 (528 * nB), q0Blob.extract (4 * nA) (4 * m0),
                  encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let q0Blob := shared.extract 985 (985 + 4 * m0)
  let mults := shared.extract 1061 1080
  let nA := min m0 11
  let nB := m0 - nA
  let leavesAct := leavesB.extract 0 (528 * nB)
  let altS := [sh0Act, sh1Act, sh2Act, sh3Act, sh4Act] ++ alt
  have hQ0Sz : q0Blob.size = 4 * m0 := by rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega), hSharedSz]; omega
  have hLvActSz : leavesAct.size = 528 * nB := by rw [ba_size_extract _ 0 (528 * nB) (Nat.zero_le _), hLvSz]; omega
  have hlkBC := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_40
  have hlkB2 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
  have hlkA8 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_20
  have hlk31 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_84
  -- 1) 537..560: PARSE_T0_QLIST, nB, CHECK_ZEROPAD, enter BEGIN
  have hPre : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 537, codeSep := cs,
        stack := [shared, leavesB, sumSBB], altStack := altS,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 561, codeSep := cs,
        stack := [leavesAct, ByteArray.empty, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
        altStack := altS, controlStack := .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply Exists.intro
    apply rt_dup hact (ip93 537 (by decide)) (by rw [fn93_op_c13 17 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip93 538 (by decide)) (by rw [fn93_op_c13 18 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn40_PARSE_T0_QLIST hact (ip93 539 (by decide)) (by rw [fn93_op_c13 19 (by decide)]; rfl) hlkBC decode_m2v2FnBody_40
      ⟨hcfg, htbl, rfl, rfl, shared, m0, _, by omega, hm0Lo, hm0Hi, hm0Dec, hm0Pad, rfl, rfl, rfl⟩
    apply rt_fromAlt hact (ip93 540 (by decide)) (by rw [fn93_op_c13 20 (by decide)]; rfl)
    apply rt_over hact (ip93 541 (by decide)) (by rw [fn93_op_c13 21 (by decide)]; rfl)
    apply rt_size hact (ip93 542 (by decide)) (by rw [fn93_op_c13 22 (by decide)]; rfl)
    rw [show q0Blob.data.size = 4 * m0 from hQ0Sz]
    apply rt_nip hact (ip93 543 (by decide)) (by rw [fn93_op_c13 23 (by decide)]; rfl)
    apply rt_smallInt 2 hact (ip93 544 (by decide)) (by rw [fn93_op_c13 24 (by decide)]; rfl)
    apply rt_rshift hcfg hact (ip93 545 (by decide)) (by rw [fn93_op_c13 25 (by decide)]; rfl)
      (fitsNum_small (4 * m0) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
      (by rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]; exact fitsNum_small m0 (by omega))
    rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]
    apply rt_smallInt 11 hact (ip93 546 (by decide)) (by rw [fn93_op_c13 26 (by decide)]; rfl)
    have hSubFit : FitsNum (Int.ofNat m0 - Int.ofNat 11) :=
      fitsNum_of_natAbs_lt _ 2 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)
    apply rt_sub hcfg hact (ip93 547 (by decide)) (by rw [fn93_op_c13 27 (by decide)]; rfl)
      (fitsNum_small m0 (by omega)) (fitsNum_small 11 (by decide)) hSubFit
    apply rt_push .op0 ByteArray.empty hcfg hact (ip93 548 (by decide)) (by rw [fn93_op_c13 28 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_0]
    apply rt_max hcfg hact (ip93 549 (by decide)) (by rw [fn93_op_c13 29 (by decide)]; rfl) hSubFit (fitsNum_small 0 (by decide))
    rw [show (if Int.ofNat m0 - Int.ofNat 11 > Int.ofNat 0 then Int.ofNat m0 - Int.ofNat 11 else Int.ofNat 0) = Int.ofNat nB by
      simp only [nB, nA, Int.ofNat_eq_natCast]; split <;> omega]
    apply rt_dup hact (ip93 550 (by decide)) (by rw [fn93_op_c13 30 (by decide)]; rfl)
    apply rt_push (.direct 2) _ hcfg hact (ip93 551 (by decide)) (by rw [fn93_op_c13 31 (by decide)]; rfl) (by decide) (by decide)
    rw [t0_enc_528]
    apply rt_mul hcfg hact (ip93 552 (by decide)) (by rw [fn93_op_c13 32 (by decide)]; rfl)
      (fitsNum_small nB (by omega)) (fitsNum_small 528 (by decide))
      (by rw [t0_ofNat_mul, show nB * 528 = 528 * nB by omega]; exact fitsNum_small (528 * nB) (by omega))
    rw [t0_ofNat_mul, show nB * 528 = 528 * nB by omega]
    apply rt_smallInt 5 hact (ip93 553 (by decide)) (by rw [fn93_op_c13 33 (by decide)]; rfl)
    apply rt_roll hcfg hact (ip93 554 (by decide)) (by rw [fn93_op_c13 34 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
    apply rt_swap hact (ip93 555 (by decide)) (by rw [fn93_op_c13 35 (by decide)]; rfl)
    apply rt_push (.direct 1) _ hcfg hact (ip93 556 (by decide)) (by rw [fn93_op_c13 36 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn30_CHECK_ZEROPAD_fnSpec hact (ip93 557 (by decide)) (by rw [fn93_op_c13 37 (by decide)]; rfl) hlkB2 decode_m2v2FnBody_30
      ⟨hcfg, rfl, rfl, rfl, leavesB, 528 * nB, _, by omega, by omega, by rw [hLvSz]; exact hLvPad, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (ip93 558 (by decide)) (by rw [fn93_op_c13 38 (by decide)]; rfl) (by decide) (by decide)
    apply rt_over hact (ip93 559 (by decide)) (by rw [fn93_op_c13 39 (by decide)]; rfl)
    apply t0_rt_begin hact (ip93 560 (by decide)) (by rw [fn93_op_c14 0 (by decide)]; rfl)
    exact runsTo_refl _
  -- 2) 561..578: SHA-256 leaf hashing loop over `nB` chunks of 528 B
  have hactL : executionIsActive (.loop 560 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hHashLoop : ∀ (k off : Nat) (acc : ByteArray),
      off + k = nB → acc.size ≤ 32 * off →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 561, codeSep := cs,
          stack := [leavesAct.extract (528 * off) (528 * nB), acc, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
          altStack := altS, controlStack := .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 578, codeSep := cs,
          stack := [ByteArray.empty, acc ++ m2v2HashChunks 528 leavesAct off k, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
          altStack := altS, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero =>
      intro off acc hoff _
      have hoffEq : off = nB := by omega
      subst hoffEq
      rw [t0_ba_extract_zero]; simp only [m2v2HashChunks, t0_ba_append_empty]
      apply Exists.intro
      apply rt_dup hactL (ip93 561 (by decide)) (by rw [fn93_op_c14 1 (by decide)]; rfl)
      apply rt_size hactL (ip93 562 (by decide)) (by rw [fn93_op_c14 2 (by decide)]; rfl)
      apply rt_nip hactL (ip93 563 (by decide)) (by rw [fn93_op_c14 3 (by decide)]; rfl)
      apply t0_rt_if hactL (ip93 564 (by decide)) (by rw [fn93_op_c14 4 (by decide)]; rfl)
      rw [show toBool (encodeScriptNum (Int.ofNat ByteArray.empty.data.size)) = false by decide]
      have hSkip : RunsTo 9
          { ops := m2v2FnOps_93, ip := 565, codeSep := cs,
            stack := [ByteArray.empty, acc, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .cond false :: .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 574, codeSep := cs,
            stack := [ByteArray.empty, acc, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .cond false :: .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply t0_runsTo_skip_inactive _ 9 rfl rfl
        have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c14 560 5 9 [] (by rw [m2v2Fn_93__sz_c14]; decide)
          (fun j hj => ⟨ip93 (560 + j) (by rw [m2v2Fn_93__sz_c14] at hj; omega), fn93_op_c14 j (by rw [m2v2Fn_93__sz_c14] at hj; exact hj)⟩)
        rw [hc]; rfl
      apply runsTo_trans hSkip
      apply t0_rt_else (ip93 574 (by decide)) (by rw [fn93_op_c14 14 (by decide)]; rfl)
      have hactT : executionIsActive (.cond (!false) :: .loop 560 false :: ctrl) = true := by simp [executionIsActive, hact]
      apply rt_smallInt 1 hactT (ip93 575 (by decide)) (by rw [fn93_op_c14 15 (by decide)]; rfl)
      apply t0_rt_endif (ip93 576 (by decide)) (by rw [fn93_op_c14 16 (by decide)]; rfl)
      apply t0_rt_until_exit hact (ip93 577 (by decide)) (by rw [fn93_op_c14 17 (by decide)]; rfl) toBool_one_true
      exact runsTo_refl _
    | succ k' ih =>
      intro off acc hoff hAccSz
      let rem := leavesAct.extract (528 * off) (528 * nB)
      have hRemSz : rem.size = 528 * (k' + 1) := by rw [ba_size_extract _ (528 * off) (528 * nB) (by omega), hLvActSz]; omega
      have hChunk : rem.extract 0 528 = leavesAct.extract (528 * off) (528 * (off + 1)) := by
        have h := ba_extract_extract leavesAct (528 * off) (528 * nB) 0 528 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero, show 528 * off + 528 = 528 * (off + 1) by omega] at h; exact h
      have hTail : rem.extract 528 rem.size = leavesAct.extract (528 * (off + 1)) (528 * nB) := by
        rw [hRemSz]
        have h := ba_extract_extract leavesAct (528 * off) (528 * nB) 528 (528 * k') (by omega) (by omega)
        rw [show 528 + 528 * k' = 528 * (k' + 1) by omega, show 528 * off + 528 = 528 * (off + 1) by omega,
            show 528 * (off + 1) + 528 * k' = 528 * nB by omega] at h; exact h
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 561, codeSep := cs,
            stack := [rem, acc, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 561, codeSep := cs,
            stack := [leavesAct.extract (528 * (off + 1)) (528 * nB),
                      acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1))),
                      leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .loop 560 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_dup hactL (ip93 561 (by decide)) (by rw [fn93_op_c14 1 (by decide)]; rfl)
        apply rt_size hactL (ip93 562 (by decide)) (by rw [fn93_op_c14 2 (by decide)]; rfl)
        rw [show rem.data.size = 528 * (k' + 1) from hRemSz]
        apply rt_nip hactL (ip93 563 (by decide)) (by rw [fn93_op_c14 3 (by decide)]; rfl)
        apply t0_rt_if hactL (ip93 564 (by decide)) (by rw [fn93_op_c14 4 (by decide)]; rfl)
        rw [show toBool (encodeScriptNum (Int.ofNat (528 * (k' + 1)))) = true from (toBool_encode_iff _).mpr (by simp; omega)]
        have hactT : executionIsActive (.cond true :: .loop 560 false :: ctrl) = true := by simp [executionIsActive, hact]
        apply rt_push (.direct 2) _ hcfg hactT (ip93 565 (by decide)) (by rw [fn93_op_c14 5 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_528]
        apply rt_split hcfg hactT (ip93 566 (by decide)) (by rw [fn93_op_c14 6 (by decide)]; rfl)
          (fitsNum_small 528 (by decide)) (by omega)
        rw [hChunk, hTail]
        apply rt_swap hactT (ip93 567 (by decide)) (by rw [fn93_op_c14 7 (by decide)]; rfl)
        apply rt_sha256 hactT (ip93 568 (by decide)) (by rw [fn93_op_c14 8 (by decide)]; rfl)
        apply rt_rot hactT (ip93 569 (by decide)) (by rw [fn93_op_c14 9 (by decide)]; rfl)
        apply rt_swap hactT (ip93 570 (by decide)) (by rw [fn93_op_c14 10 (by decide)]; rfl)
        apply rt_cat hcfg hactT (ip93 571 (by decide)) (by rw [fn93_op_c14 11 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, sha256_size]; omega)
        apply rt_swap hactT (ip93 572 (by decide)) (by rw [fn93_op_c14 12 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactT (ip93 573 (by decide)) (by rw [fn93_op_c14 13 (by decide)]; rfl) (by decide) (by decide)
        apply t0_rt_else (ip93 574 (by decide)) (by rw [fn93_op_c14 14 (by decide)]; rfl)
        apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 575 (by decide)) (by rw [fn93_op_c14 15 (by decide)]; rfl))
        apply t0_rt_endif (ip93 576 (by decide)) (by rw [fn93_op_c14 16 (by decide)]; rfl)
        apply t0_rt_until_cont hact (ip93 577 (by decide)) (by rw [fn93_op_c14 17 (by decide)]; rfl) rfl
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      obtain ⟨c2, h2⟩ := ih (off + 1) (acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1))))
        (by omega) (by rw [t0_ba_size_append, sha256_size]; omega)
      have hAssoc : (acc ++ Sha256.sha256 (leavesAct.extract (528 * off) (528 * (off + 1)))) ++
          m2v2HashChunks 528 leavesAct (off + 1) k' = acc ++ m2v2HashChunks 528 leavesAct off (k' + 1) := by
        simp only [m2v2HashChunks, t0_ba_append_assoc]
      rw [hAssoc] at h2
      exact ⟨c1 + c2, runsTo_trans h1 h2⟩
  -- 3) 602..618: (q_i, h_i) interleave loop (`m0` iterations, `m0 ≥ 1`)
  let hashesA := (inp4.unlockingBytecode.extract 3 403).extract 48 (48 + 32 * nA)
  let hashesB := m2v2HashChunks 528 leavesAct 0 nB
  let hashesAll := hashesA ++ hashesB
  have hHashesBSz : hashesB.size = 32 * nB := by
    have hsz : ∀ k off, (m2v2HashChunks 528 leavesAct off k).size = 32 * k := fun k => by
      induction k with | zero => intro _; rfl | succ r ihr => intro off; simp only [m2v2HashChunks, t0_ba_size_append, sha256_size, ihr]; omega
    exact hsz nB 0
  have hHashesASz : hashesA.size = 32 * nA := by
    rw [ba_size_extract _ 48 (48 + 32 * nA) (by omega), ba_size_extract _ 3 403 (by omega)]; omega
  have hHashesAllSz : hashesAll.size = 32 * m0 := by rw [t0_ba_size_append, hHashesASz, hHashesBSz]; omega
  have hZipLoop : ∀ (k off : Nat) (acc : ByteArray),
      1 ≤ k → off + k = m0 → acc.size ≤ 36 * off →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 603, codeSep := cs,
          stack := [hashesAll.extract (32 * off) (32 * m0), q0Blob.extract (4 * off) (4 * m0), acc,
                    leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
          altStack := altS, controlStack := .loop 602 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 618, codeSep := cs,
          stack := [ByteArray.empty, ByteArray.empty, acc ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q0Blob hashesAll off k),
                    leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
          altStack := altS, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off acc _ hoff hAccSz
      have hactZ : executionIsActive (.loop 602 false :: ctrl) = true := by simp [executionIsActive, hact]
      let remH := hashesAll.extract (32 * off) (32 * m0)
      let remQ := q0Blob.extract (4 * off) (4 * m0)
      have hRemHSz : remH.size = 32 * (m + 1) := by rw [ba_size_extract _ (32 * off) (32 * m0) (by omega), hHashesAllSz]; omega
      have hRemQSz : remQ.size = 4 * (m + 1) := by rw [ba_size_extract _ (4 * off) (4 * m0) (by omega), hQ0Sz]; omega
      have hHHd : remH.extract 0 32 = hashesAll.extract (32 * off) (32 * (off + 1)) := by
        have h := ba_extract_extract hashesAll (32 * off) (32 * m0) 0 32 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero, show 32 * off + 32 = 32 * (off + 1) by omega] at h; exact h
      have hHTl : remH.extract 32 remH.size = hashesAll.extract (32 * (off + 1)) (32 * m0) := by
        rw [hRemHSz]
        have h := ba_extract_extract hashesAll (32 * off) (32 * m0) 32 (32 * m) (by omega) (by omega)
        rw [show 32 + 32 * m = 32 * (m + 1) by omega, show 32 * off + 32 = 32 * (off + 1) by omega,
            show 32 * (off + 1) + 32 * m = 32 * m0 by omega] at h; exact h
      have hQHd : remQ.extract 0 4 = q0Blob.extract (4 * off) (4 * off + 4) := by
        have h := ba_extract_extract q0Blob (4 * off) (4 * m0) 0 4 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hQTl : remQ.extract 4 remQ.size = q0Blob.extract (4 * (off + 1)) (4 * m0) := by
        rw [hRemQSz]
        have h := ba_extract_extract q0Blob (4 * off) (4 * m0) 4 (4 * m) (by omega) (by omega)
        rw [show 4 + 4 * m = 4 * (m + 1) by omega, show 4 * off + 4 = 4 * (off + 1) by omega,
            show 4 * (off + 1) + 4 * m = 4 * m0 by omega] at h; exact h
      have hQEnc : ByteArray.mk (encodeNatFixed 4 (readU32LE q0Blob (4 * off))).toArray = q0Blob.extract (4 * off) (4 * off + 4) :=
        t0_encodeNatFixed_decodeNatLE_ba 4 (q0Blob.extract (4 * off) (4 * off + 4))
          (by rw [ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQ0Sz]; omega)
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 603, codeSep := cs,
            stack := [remH, remQ, acc, leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .loop 602 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 617, codeSep := cs,
            stack := [encodeScriptNum (if (Int.ofNat (32 * m) == 0) = true then 1 else 0),
                      hashesAll.extract (32 * (off + 1)) (32 * m0), q0Blob.extract (4 * (off + 1)) (4 * m0),
                      acc ++ (q0Blob.extract (4 * off) (4 * off + 4) ++ hashesAll.extract (32 * off) (32 * (off + 1))),
                      leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
            altStack := altS, controlStack := .loop 602 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_push (.direct 1) _ hcfg hactZ (ip93 603 (by decide)) (by rw [fn93_op_c15 3 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_32]
        apply rt_split hcfg hactZ (ip93 604 (by decide)) (by rw [fn93_op_c15 4 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by omega)
        rw [hHHd, hHTl]
        apply rt_toAlt hactZ (ip93 605 (by decide)) (by rw [fn93_op_c15 5 (by decide)]; rfl)
        apply rt_swap hactZ (ip93 606 (by decide)) (by rw [fn93_op_c15 6 (by decide)]; rfl)
        apply rt_smallInt 4 hactZ (ip93 607 (by decide)) (by rw [fn93_op_c15 7 (by decide)]; rfl)
        apply rt_split hcfg hactZ (ip93 608 (by decide)) (by rw [fn93_op_c15 8 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by omega)
        rw [hQHd, hQTl]
        apply rt_toAlt hactZ (ip93 609 (by decide)) (by rw [fn93_op_c15 9 (by decide)]; rfl)
        apply rt_swap hactZ (ip93 610 (by decide)) (by rw [fn93_op_c15 10 (by decide)]; rfl)
        apply rt_cat hcfg hactZ (ip93 611 (by decide)) (by rw [fn93_op_c15 11 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) _ (by omega), ba_size_extract _ (32 * off) _ (by omega), hQ0Sz, hHashesAllSz]; omega)
        apply rt_cat hcfg hactZ (ip93 612 (by decide)) (by rw [fn93_op_c15 12 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, t0_ba_size_append, ba_size_extract _ (4 * off) _ (by omega), ba_size_extract _ (32 * off) _ (by omega), hQ0Sz, hHashesAllSz]; omega)
        apply rt_fromAlt hactZ (ip93 613 (by decide)) (by rw [fn93_op_c15 13 (by decide)]; rfl)
        apply rt_fromAlt hactZ (ip93 614 (by decide)) (by rw [fn93_op_c15 14 (by decide)]; rfl)
        apply rt_size hactZ (ip93 615 (by decide)) (by rw [fn93_op_c15 15 (by decide)]; rfl)
        have hTSz : (hashesAll.extract (32 * (off + 1)) (32 * m0)).data.size = 32 * m := by
          change (hashesAll.extract (32 * (off + 1)) (32 * m0)).size = 32 * m
          rw [ba_size_extract _ (32 * (off + 1)) (32 * m0) (by omega), hHashesAllSz]; omega
        rw [hTSz]
        apply rt_not hcfg hactZ (ip93 616 (by decide)) (by rw [fn93_op_c15 16 (by decide)]; rfl) (fitsNum_small (32 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (32 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = m0 by omega, t0_ba_extract_zero, t0_ba_extract_zero] at h1
        have hEndAcc : acc ++ (q0Blob.extract (4 * off) (4 * off + 4) ++ hashesAll.extract (32 * off) (32 * m0)) =
            acc ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q0Blob hashesAll off (0 + 1)) := by
          rw [show m0 = off + 1 by omega]
          simp only [m2v2ZipMerkleLeaves, encodeMerkleLeaves, t0_ba_append_empty, hQEnc]
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 617 (by decide)) (by rw [fn93_op_c15 17 (by decide)]; rfl) toBool_one_true
        rw [hEndAcc]
        exact runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (32 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hNewAccSz : (acc ++ (q0Blob.extract (4 * off) (4 * off + 4) ++ hashesAll.extract (32 * off) (32 * (off + 1)))).size ≤ 36 * (off + 1) := by
          rw [t0_ba_size_append, t0_ba_size_append, ba_size_extract _ (4 * off) _ (by omega),
              ba_size_extract _ (32 * off) _ (by omega), hQ0Sz, hHashesAllSz]; omega
        obtain ⟨c2, h2⟩ := ih (off + 1) (acc ++ (q0Blob.extract (4 * off) (4 * off + 4) ++ hashesAll.extract (32 * off) (32 * (off + 1))))
          (by omega) (by omega) hNewAccSz
        have hEqAcc : (acc ++ (q0Blob.extract (4 * off) (4 * off + 4) ++ hashesAll.extract (32 * off) (32 * (off + 1)))) ++
            encodeMerkleLeaves (m2v2ZipMerkleLeaves q0Blob hashesAll (off + 1) (m' + 1)) =
            acc ++ encodeMerkleLeaves (m2v2ZipMerkleLeaves q0Blob hashesAll off (m' + 2)) := by
          simp only [m2v2ZipMerkleLeaves, encodeMerkleLeaves, hQEnc, t0_ba_append_assoc]
        rw [hEqAcc] at h2
        apply Exists.intro
        apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 617 (by decide)) (by rw [fn93_op_c15 17 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  -- Stitch Phase 1B together!
  obtain ⟨c1, h1⟩ := hPre
  obtain ⟨c2, h2⟩ := hHashLoop nB 0 ByteArray.empty (by omega) (by decide)
  rw [Nat.mul_zero, ← hLvActSz, t0_ba_extract_full, t0_ba_empty_append] at h2
  obtain ⟨c3, h3⟩ := hZipLoop m0 0 ByteArray.empty hm0Lo (by omega) (by decide)
  rw [Nat.mul_zero, ← hHashesAllSz, ← hQ0Sz, t0_ba_extract_full, t0_ba_extract_full, t0_ba_empty_append] at h3
  have hOut4Split : ((inp4.unlockingBytecode.extract 3 403).extract 48 (inp4.unlockingBytecode.extract 3 403).size).extract 0 (32 * nA) = hashesA := by
    have hs : (inp4.unlockingBytecode.extract 3 403).size = 400 := by rw [ba_size_extract _ 3 403 (by omega)]; omega
    rw [hs]
    have h := ba_extract_extract (inp4.unlockingBytecode.extract 3 403) 48 400 0 (32 * nA) (by omega) (by omega)
    rw [Nat.zero_add, Nat.add_zero] at h; exact h
  have hLeavesNonEmpty : m2v2ZipMerkleLeaves q0Blob hashesAll 0 m0 ≠ [] := by
    cases m0 with | zero => omega | succ _ => simp [m2v2ZipMerkleLeaves]
  have hLeavesValid : ∀ p ∈ m2v2ZipMerkleLeaves q0Blob hashesAll 0 m0, p.1 < 2 ^ 23 ∧ p.2.size = 32 := by
    have hgen : ∀ k off, off + k = m0 → ∀ p ∈ m2v2ZipMerkleLeaves q0Blob hashesAll off k, p.1 < 2 ^ 23 ∧ p.2.size = 32 := fun k => by
      induction k with
      | zero => intro _ _ _ hp; simp [m2v2ZipMerkleLeaves] at hp
      | succ r ihr =>
        intro off hoff p hp
        simp only [m2v2ZipMerkleLeaves, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · refine ⟨hQLt off (by omega), ?_⟩
          rw [ba_size_extract _ (32 * off) (32 * (off + 1)) (by omega), hHashesAllSz]; omega
        · exact ihr (off + 1) (by omega) p hp'
    exact hgen m0 0 (by omega)
  have hBufsRev : [sh4Act, sh3Act, sh2Act, sh1Act, sh0Act].reverse = [sh0Act, sh1Act, sh2Act, sh3Act, sh4Act] := rfl
  apply Exists.intro
  apply runsTo_trans h1
  apply runsTo_trans h2
  apply rt_drop hact (ip93 578 (by decide)) (by rw [fn93_op_c14 18 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 579 (by decide)) (by rw [fn93_op_c14 19 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn20_READ_IN4_T0A_OUT hact (ip93 580 (by decide)) (by rw [fn93_op_c14 20 (by decide)]; rfl) hlkA8 decode_m2v2FnBody_20
    ⟨hcfg, rfl, rfl, rfl, inp4, _, hIn4, hIn4Sz.1, hIn4Sz.2, hIn4Pref0, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (ip93 581 (by decide)) (by rw [fn93_op_c14 21 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_48]
  apply rt_split hcfg hact (ip93 582 (by decide)) (by rw [fn93_op_c14 22 (by decide)]; rfl)
    (fitsNum_small 48 (by decide)) (by rw [ba_size_extract _ 3 403 (by omega)]; omega)
  apply rt_nip hact (ip93 583 (by decide)) (by rw [fn93_op_c14 23 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip93 584 (by decide)) (by rw [fn93_op_c14 24 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 585 (by decide)) (by rw [fn93_op_c14 25 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_size hact (ip93 586 (by decide)) (by rw [fn93_op_c14 26 (by decide)]; rfl)
  rw [show q0Blob.data.size = 4 * m0 from hQ0Sz]
  apply rt_nip hact (ip93 587 (by decide)) (by rw [fn93_op_c14 27 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip93 588 (by decide)) (by rw [fn93_op_c14 28 (by decide)]; rfl)
  apply rt_rshift hcfg hact (ip93 589 (by decide)) (by rw [fn93_op_c14 29 (by decide)]; rfl)
    (fitsNum_small (4 * m0) (by omega)) (fitsNum_small 2 (by decide)) (Int.natCast_nonneg _)
    (by rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]; exact fitsNum_small m0 (by omega))
  rw [t0_ofNat_fdiv, show 4 * m0 / 2 ^ 2 = m0 by omega]
  apply rt_smallInt 11 hact (ip93 590 (by decide)) (by rw [fn93_op_c14 30 (by decide)]; rfl)
  apply rt_min hcfg hact (ip93 591 (by decide)) (by rw [fn93_op_c14 31 (by decide)]; rfl)
    (fitsNum_small m0 (by omega)) (fitsNum_small 11 (by decide))
  rw [show (if Int.ofNat m0 < Int.ofNat 11 then Int.ofNat m0 else Int.ofNat 11) = Int.ofNat nA by simp only [nA, Int.ofNat_eq_natCast]; split <;> omega]
  apply rt_smallInt 5 hact (ip93 592 (by decide)) (by rw [fn93_op_c14 32 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip93 593 (by decide)) (by rw [fn93_op_c14 33 (by decide)]; rfl)
    (fitsNum_small nA (by omega)) (fitsNum_small 5 (by decide)) (by decide)
    (by rw [t0_ofNat_mul, show nA * 2 ^ 5 = 32 * nA by omega]; exact fitsNum_small (32 * nA) (by omega))
  rw [t0_ofNat_mul, show nA * 2 ^ 5 = 32 * nA by omega]
  apply rt_split hcfg hact (ip93 594 (by decide)) (by rw [fn93_op_c14 34 (by decide)]; rfl)
    (fitsNum_small (32 * nA) (by omega))
    (by rw [ba_size_extract _ 48 _ (by rw [ba_size_extract _ 3 403 (by omega)]; omega), ba_size_extract _ 3 403 (by omega)]; omega)
  rw [hOut4Split]
  apply rt_drop hact (ip93 595 (by decide)) (by rw [fn93_op_c14 35 (by decide)]; rfl)
  apply rt_swap hact (ip93 596 (by decide)) (by rw [fn93_op_c14 36 (by decide)]; rfl)
  apply rt_cat hcfg hact (ip93 597 (by decide)) (by rw [fn93_op_c14 37 (by decide)]; rfl)
    (by rw [t0_ba_data_size_append, hHashesASz, hHashesBSz]; omega)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 598 (by decide)) (by rw [fn93_op_c14 38 (by decide)]; rfl) (by decide) (by decide)
  apply rt_smallInt 5 hact (ip93 599 (by decide)) (by rw [fn93_op_c14 39 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 600 (by decide)) (by rw [fn93_op_c15 0 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_rot hact (ip93 601 (by decide)) (by rw [fn93_op_c15 1 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 602 (by decide)) (by rw [fn93_op_c15 2 (by decide)]; rfl)
  apply runsTo_trans h3
  apply rt_2drop hact (ip93 618 (by decide)) (by rw [fn93_op_c15 18 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip93 619 (by decide)) (by rw [fn93_op_c15 19 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 620 (by decide)) (by rw [fn93_op_c15 20 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (ip93 621 (by decide)) (by rw [fn93_op_c15 21 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_32]
  apply rt_split hcfg hact (ip93 622 (by decide)) (by rw [fn93_op_c15 22 (by decide)]; rfl) (fitsNum_small 32 (by decide)) (by omega)
  apply rt_drop hact (ip93 623 (by decide)) (by rw [fn93_op_c15 23 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 624 (by decide)) (by rw [fn93_op_c15 24 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_23]
  apply rt_rot hact (ip93 625 (by decide)) (by rw [fn93_op_c15 25 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 626 (by decide)) (by rw [fn93_op_c15 26 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 627 (by decide)) (by rw [fn93_op_c15 27 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 628 (by decide)) (by rw [fn93_op_c15 28 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 629 (by decide)) (by rw [fn93_op_c15 29 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 630 (by decide)) (by rw [fn93_op_c15 30 (by decide)]; rfl)
  apply rt_smallInt 5 hact (ip93 631 (by decide)) (by rw [fn93_op_c15 31 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 632 (by decide)) (by rw [fn93_op_c15 32 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn84_MERKLE_PRUNED_N hact (ip93 633 (by decide)) (by rw [fn93_op_c15 33 (by decide)]; rfl) hlk31 decode_m2v2FnBody_84
    ⟨hcfg, rfl, rfl, shared.extract 0 32, 23, m2v2ZipMerkleLeaves q0Blob hashesAll 0 m0,
     [sh4Act, sh3Act, sh2Act, sh1Act, sh0Act], [leavesAct, encodeScriptNum (Int.ofNat nB), mults, q0Blob, shared, sumSBB],
     by decide, by decide, hLeavesNonEmpty, hLeavesValid, by simp, by simp, hShSz, by rw [hBufsRev]; exact hMerkle, rfl, rfl, rfl⟩
  -- 634..647: extract qB = q0Blob[4*nA..4*m0)
  apply rt_smallInt 3 hact (ip93 634 (by decide)) (by rw [fn93_op_c15 34 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip93 635 (by decide)) (by rw [fn93_op_c15 35 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_dup hact (ip93 636 (by decide)) (by rw [fn93_op_c15 36 (by decide)]; rfl)
  apply rt_size hact (ip93 637 (by decide)) (by rw [fn93_op_c15 37 (by decide)]; rfl)
  rw [show q0Blob.data.size = 4 * m0 from hQ0Sz]
  apply rt_nip hact (ip93 638 (by decide)) (by rw [fn93_op_c15 38 (by decide)]; rfl)
  apply rt_smallInt 3 hact (ip93 639 (by decide)) (by rw [fn93_op_c15 39 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 640 (by decide)) (by rw [fn93_op_c16 0 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 2 hact (ip93 641 (by decide)) (by rw [fn93_op_c16 1 (by decide)]; rfl)
  apply rt_lshift hcfg hact (ip93 642 (by decide)) (by rw [fn93_op_c16 2 (by decide)]; rfl)
    (fitsNum_small nB (by omega)) (fitsNum_small 2 (by decide)) (by decide)
    (by rw [t0_ofNat_mul, show nB * 2 ^ 2 = 4 * nB by omega]; exact fitsNum_small (4 * nB) (by omega))
  rw [t0_ofNat_mul, show nB * 2 ^ 2 = 4 * nB by omega]
  apply rt_sub hcfg hact (ip93 643 (by decide)) (by rw [fn93_op_c16 3 (by decide)]; rfl)
    (fitsNum_small (4 * m0) (by omega)) (fitsNum_small (4 * nB) (by omega))
    (by rw [t0_ofNat_sub (by omega), show 4 * m0 - 4 * nB = 4 * nA by omega]; exact fitsNum_small (4 * nA) (by omega))
  rw [t0_ofNat_sub (by omega), show 4 * m0 - 4 * nB = 4 * nA by omega]
  apply rt_split hcfg hact (ip93 644 (by decide)) (by rw [fn93_op_c16 4 (by decide)]; rfl)
    (fitsNum_small (4 * nA) (by omega)) (by omega)
  apply rt_nip hact (ip93 645 (by decide)) (by rw [fn93_op_c16 5 (by decide)]; rfl)
  rw [hQ0Sz]
  apply rt_swap hact (ip93 646 (by decide)) (by rw [fn93_op_c16 6 (by decide)]; rfl)
  exact runsTo_refl _

set_option maxHeartbeats 800000 in
/-- Phase 2 of IN 5 (`ip = 660..750`, when `1 ≤ nB ≤ 8`): `INIT_POW_TABLE`, `ybi` loop,
    leaf pairing, `LOAD_T0_PAIR_PK` + 4-iter `COLSK`, `FOLD_T0_BASE_K6` + `CANON17` loop,
    drop 15 hoisted items, and pop `[pk(f_0), ..., pk(f_{nB-1})]` from `altStack`. -/
theorem fn93_t0b_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nB : Nat) (leavesAct qB mults shared sumSBB : ByteArray) (alt : List ByteArray)
    (hnBLo : 1 ≤ nB) (hnBHi : nB ≤ 8)
    (hLvSz : leavesAct.size = 528 * nB) (hQBSz : qB.size = 4 * nB) (hSharedSz : shared.size = 1151)
    (hQLt : ∀ i < nB, readU32LE qB (4 * i) < 8388608)
    (hAlpCan : ∀ i < 6, (decodeEF3_24 (shared.extract (144 + 24 * i) (144 + 24 * (i + 1)))).canonical)
    (hLeafCan : ∀ i < nB, ∀ j < 64, FpCanon (readU64LE (leavesAct.extract (528 * i) (528 * i + 512)) (8 * j))) :
    let a0 := decodeEF3_24 (shared.extract 144 168)
    let a1 := decodeEF3_24 (shared.extract 168 192)
    let a2 := decodeEF3_24 (shared.extract 192 216)
    let a3 := decodeEF3_24 (shared.extract 216 240)
    let a4 := decodeEF3_24 (shared.extract 240 264)
    let a5 := decodeEF3_24 (shared.extract 264 288)
    let fs := (List.range nB).map (fun i =>
      encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
        (leavesAct.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qB (4 * i))))))
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 660, codeSep := cs,
        stack := [leavesAct, qB, encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 750, codeSep := cs,
        stack := fs ++ [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk9A := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_6
  have hlk1B := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_67
  have hlkB3 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_31
  have hlk16 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk07 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_53
  have hlk2F := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_82
  have hlk01 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_47
  have hW24C : FpCanon M2V2_W24_INV := ⟨by decide, by unfold M2V2_W24_INV P pGoldilocks; decide⟩
  have hCosetInvC : FpCanon M2V2_COSET_INV := ⟨by decide, by unfold M2V2_COSET_INV P pGoldilocks; decide⟩
  rcases t0_mkPowTablesSpec_6 M2V2_W24_INV hW24C with ⟨t5, t4, t3, t2, t1, t0, hmkEq, ht5, ht4, ht3, ht2, ht1, ht0⟩
  have hW24Eq : m2v2W24InvTables = [t5, t4, t3, t2, t1, t0] := hmkEq
  let baseRest := [leavesAct, qB, encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB]
  let tbls := [t5, t4, t3, t2, t1, t0]
  -- 1) 662..680: ybi loop
  have hYbiStep : ∀ (k off : Nat) (accAlt : List ByteArray),
      1 ≤ k → off + k = nB →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 663, codeSep := cs,
          stack := qB.extract (4 * off) (4 * nB) :: (tbls ++ baseRest),
          altStack := accAlt, controlStack := .loop 662 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 681, codeSep := cs,
          stack := ByteArray.empty :: (tbls ++ baseRest),
          altStack := ((List.range k).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j)))))).reverse ++ accAlt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off accAlt _ hoff
      have hactL : executionIsActive (.loop 662 false :: ctrl) = true := by simp [executionIsActive, hact]
      let rem := qB.extract (4 * off) (4 * nB)
      have hRemSz : rem.size = 4 * (m + 1) := by rw [ba_size_extract _ (4 * off) (4 * nB) (by omega), hQBSz]; omega
      let qi := readU32LE qB (4 * off)
      have hqiLt : qi < 8388608 := hQLt off (by omega)
      have hHead : rem.extract 0 4 = qB.extract (4 * off) (4 * off + 4) := by
        have h := ba_extract_extract qB (4 * off) (4 * nB) 0 4 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hTail : rem.extract 4 rem.size = qB.extract (4 * (off + 1)) (4 * nB) := by
        rw [hRemSz]
        have h := ba_extract_extract qB (4 * off) (4 * nB) 4 (4 * m) (by omega) (by omega)
        rw [show 4 + 4 * m = 4 * (m + 1) by omega, show 4 * off + 4 = 4 * (off + 1) by omega,
            show 4 * (off + 1) + 4 * m = 4 * nB by omega] at h; exact h
      have hDecQi : decodeScriptNum (qB.extract (4 * off) (4 * off + 4) ++ ByteArray.mk #[0x00]) = Int.ofNat qi := by
        change decodeScriptNum (qB.extract (4 * off) (4 * off + 4) ++ zeroByte) = Int.ofNat qi
        rw [decodeScriptNum_append_zero]; rfl
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 663, codeSep := cs,
            stack := rem :: (tbls ++ baseRest), altStack := accAlt,
            controlStack := .loop 662 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 680, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (4 * m) == 0) = true then 1 else 0) ::
                     qB.extract (4 * (off + 1)) (4 * nB) :: (tbls ++ baseRest),
            altStack := encodeScriptNum (m2v2T0Ybi qi) :: accAlt,
            controlStack := .loop 662 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_smallInt 4 hactL (ip93 663 (by decide)) (by rw [fn93_op_c16 23 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip93 664 (by decide)) (by rw [fn93_op_c16 24 (by decide)]; rfl) (fitsNum_small 4 (by decide)) (by omega)
        rw [hHead, hTail]
        apply rt_toAlt hactL (ip93 665 (by decide)) (by rw [fn93_op_c16 25 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (ip93 666 (by decide)) (by rw [fn93_op_c16 26 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactL (ip93 667 (by decide)) (by rw [fn93_op_c16 27 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQBSz]; change min (4 * off + 4) (4 * nB) - 4 * off + 1 ≤ 10000; omega)
        apply rt_bin2num hcfg hactL (ip93 668 (by decide)) (by rw [fn93_op_c16 28 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ (4 * off) (4 * off + 4) (by omega), hQBSz]; change min (4 * off + 4) (4 * nB) - 4 * off + 1 ≤ 10000; omega)
          (by rw [hDecQi]; exact fitsNum_small qi (by omega))
        rw [hDecQi]
        apply rt_push (.direct 1) _ hcfg hactL (ip93 669 (by decide)) (by rw [fn93_op_c16 29 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn67_POW_LOOKUP_24 hactL (ip93 670 (by decide)) (by rw [fn93_op_c16 30 (by decide)]; rfl) hlk1B decode_m2v2FnBody_67
          ⟨hcfg, rfl, rfl, rfl, qi, t5, t4, t3, t2, t1, t0, _, _, _, _, _, _, baseRest,
           by omega, ht5, ht4, ht3, ht2, ht1, ht0, rfl, rfl⟩
        rw [t0_pow6_recombine M2V2_W24_INV qi (by omega)]
        apply rt_push (.direct 8) _ hcfg hactL (ip93 671 (by decide)) (by rw [fn93_op_c16 31 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_cosetInv]
        have hwC : FpCanon ((M2V2_W24_INV ^ qi) % P) := t0_fpCanon_mod _
        apply rt_mul hcfg hactL (ip93 672 (by decide)) (by rw [fn93_op_c16 32 (by decide)]; rfl)
          (t0_fitsNum_canon hwC) (t0_fitsNum_canon hCosetInvC) (t0_fitsNum_mul_canon hwC hCosetInvC)
        apply rt_push (.direct 9) _ hcfg hactL (ip93 673 (by decide)) (by rw [fn93_op_c16 33 (by decide)]; rfl) (by decide) (by decide)
        rw [m2v2_enc_P]
        have htm : Int.tmod (((M2V2_W24_INV ^ qi) % P) * M2V2_COSET_INV) P = m2v2T0Ybi qi :=
          t0_tmod_eq_emod (Int.mul_nonneg hwC.1 hCosetInvC.1)
        apply rt_mod hcfg hactL (ip93 674 (by decide)) (by rw [fn93_op_c16 34 (by decide)]; rfl)
          (t0_fitsNum_mul_canon hwC hCosetInvC) m2v2_fitsNum_P (by decide)
          (by rw [htm]; exact t0_fitsNum_canon (t0_fpCanon_mod _))
        rw [htm]
        apply rt_fromAlt hactL (ip93 675 (by decide)) (by rw [fn93_op_c16 35 (by decide)]; rfl)
        apply rt_swap hactL (ip93 676 (by decide)) (by rw [fn93_op_c16 36 (by decide)]; rfl)
        apply rt_toAlt hactL (ip93 677 (by decide)) (by rw [fn93_op_c16 37 (by decide)]; rfl)
        apply rt_size hactL (ip93 678 (by decide)) (by rw [fn93_op_c16 38 (by decide)]; rfl)
        have hTailSz : (qB.extract (4 * (off + 1)) (4 * nB)).data.size = 4 * m := by
          change (qB.extract (4 * (off + 1)) (4 * nB)).size = 4 * m
          rw [ba_size_extract _ (4 * (off + 1)) (4 * nB) (by omega), hQBSz]; omega
        rw [hTailSz]
        apply rt_not hcfg hactL (ip93 679 (by decide)) (by rw [fn93_op_c16 39 (by decide)]; rfl) (fitsNum_small (4 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (4 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = nB by omega, t0_ba_extract_zero] at h1
        apply Exists.intro; apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 680 (by decide)) (by rw [fn93_op_c17 0 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (4 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨c2, h2⟩ := ih (off + 1) (encodeScriptNum (m2v2T0Ybi qi) :: accAlt) (by omega) (by omega)
        have hRev : ((List.range (m' + 1)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j)))))).reverse ++
            encodeScriptNum (m2v2T0Ybi qi) :: accAlt =
            ((List.range (m' + 2)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j)))))).reverse ++ accAlt := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append]
          have hmap : List.map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j))))) (List.range (m' + 1)) =
              List.map ((fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j))))) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap, Nat.add_zero]; rfl
        rw [hRev] at h2
        apply Exists.intro; apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 680 (by decide)) (by rw [fn93_op_c17 0 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  -- 2) 688..700: leaf pairing loop
  let postPairTail := [ByteArray.empty, encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB]
  have hPairLoop : ∀ (k : Nat) (accPairs : List ByteArray),
      1 ≤ k → k ≤ nB →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 689, codeSep := cs,
          stack := leavesAct.extract 0 (528 * k) :: accPairs,
          altStack := ((List.range k).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 688 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 701, codeSep := cs,
          stack := ByteArray.empty ::
            (((List.range k).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
              leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ accPairs),
          altStack := ByteArray.mk #[0x81] :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro accPairs _ hmLe
      have hactL : executionIsActive (.loop 688 false :: ctrl) = true := by simp [executionIsActive, hact]
      let cur := leavesAct.extract 0 (528 * (m + 1))
      have hCurSz : cur.size = 528 * (m + 1) := by rw [ba_size_extract _ 0 (528 * (m + 1)) (Nat.zero_le _), hLvSz]; omega
      have hSplitL : cur.extract 0 (528 * m) = leavesAct.extract 0 (528 * m) := by
        have h := ba_extract_extract leavesAct 0 (528 * (m + 1)) 0 (528 * m) (Nat.zero_le _) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hSplitR : cur.extract (528 * m) cur.size = leavesAct.extract (528 * m) (528 * (m + 1)) := by
        rw [hCurSz]
        have h := ba_extract_extract leavesAct 0 (528 * (m + 1)) (528 * m) 528 (Nat.zero_le _) (by omega)
        rw [Nat.zero_add, show 528 * m + 528 = 528 * (m + 1) by omega] at h; exact h
      have hLeaf512 : (leavesAct.extract (528 * m) (528 * (m + 1))).extract 0 512 =
          leavesAct.extract (528 * m) (528 * m + 512) := by
        have h := ba_extract_extract leavesAct (528 * m) (528 * (m + 1)) 0 512 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hAltSplit : ((List.range (m + 1)).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt) =
          encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * m))) ::
          (((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt)) := by
        rw [List.range_succ, List.map_append, List.reverse_append]; simp
      rw [hAltSplit]
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 689, codeSep := cs, stack := cur :: accPairs,
            altStack := encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * m))) ::
              (((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt)),
            controlStack := .loop 688 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 700, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (528 * m) == 0) = true then 1 else 0) ::
                     leavesAct.extract 0 (528 * m) ::
                     encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * m))) ::
                     leavesAct.extract (528 * m) (528 * m + 512) :: accPairs,
            altStack := ((List.range m).map (fun j => encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))))).reverse ++ (ByteArray.mk #[0x81] :: alt),
            controlStack := .loop 688 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_size hactL (ip93 689 (by decide)) (by rw [fn93_op_c17 9 (by decide)]; rfl)
        rw [show cur.data.size = 528 * (m + 1) from hCurSz]
        apply rt_push (.direct 2) _ hcfg hactL (ip93 690 (by decide)) (by rw [fn93_op_c17 10 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_528]
        apply rt_sub hcfg hactL (ip93 691 (by decide)) (by rw [fn93_op_c17 11 (by decide)]; rfl)
          (fitsNum_small (528 * (m + 1)) (by omega)) (fitsNum_small 528 (by decide))
          (by rw [t0_ofNat_sub (by omega), show 528 * (m + 1) - 528 = 528 * m by omega]; exact fitsNum_small (528 * m) (by omega))
        rw [t0_ofNat_sub (by omega), show 528 * (m + 1) - 528 = 528 * m by omega]
        apply rt_split hcfg hactL (ip93 692 (by decide)) (by rw [fn93_op_c17 12 (by decide)]; rfl)
          (fitsNum_small (528 * m) (by omega)) (by omega)
        rw [hSplitL, hSplitR]
        apply rt_push (.direct 2) _ hcfg hactL (ip93 693 (by decide)) (by rw [fn93_op_c17 13 (by decide)]; rfl) (by decide) (by decide)
        rw [t0_enc_512]
        apply rt_split hcfg hactL (ip93 694 (by decide)) (by rw [fn93_op_c17 14 (by decide)]; rfl)
          (fitsNum_small 512 (by decide))
          (by rw [ba_size_extract _ (528 * m) (528 * (m + 1)) (by omega), hLvSz]; omega)
        rw [hLeaf512]
        apply rt_drop hactL (ip93 695 (by decide)) (by rw [fn93_op_c17 15 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip93 696 (by decide)) (by rw [fn93_op_c17 16 (by decide)]; rfl)
        apply rt_rot hactL (ip93 697 (by decide)) (by rw [fn93_op_c17 17 (by decide)]; rfl)
        apply rt_size hactL (ip93 698 (by decide)) (by rw [fn93_op_c17 18 (by decide)]; rfl)
        have hLSz : (leavesAct.extract 0 (528 * m)).data.size = 528 * m := by
          change (leavesAct.extract 0 (528 * m)).size = 528 * m
          rw [ba_size_extract _ 0 (528 * m) (Nat.zero_le _), hLvSz]; omega
        rw [hLSz]
        apply rt_not hcfg hactL (ip93 699 (by decide)) (by rw [fn93_op_c17 19 (by decide)]; rfl) (fitsNum_small (528 * m) (by omega))
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        rw [show (if (Int.ofNat (528 * 0) == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            Nat.mul_zero, t0_ba_extract_zero] at h1
        apply Exists.intro; apply runsTo_trans h1
        apply t0_rt_until_exit hact (ip93 700 (by decide)) (by rw [fn93_op_c17 20 (by decide)]; rfl) toBool_one_true
        simpa [List.range_succ] using runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (528 * (m' + 1)) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨c2, h2⟩ := ih (encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (m' + 1)))) ::
          leavesAct.extract (528 * (m' + 1)) (528 * (m' + 1) + 512) :: accPairs) (by omega) (by omega)
        have hFlat : ((List.range (m' + 1)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
            leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++
            (encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (m' + 1)))) ::
             leavesAct.extract (528 * (m' + 1)) (528 * (m' + 1) + 512) :: accPairs) =
            ((List.range (m' + 2)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
            leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ accPairs := by
          rw [show List.range (m' + 2) = List.range (m' + 1) ++ [m' + 1] from List.range_succ]
          simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
        rw [hFlat] at h2
        apply Exists.intro; apply runsTo_trans h1
        apply t0_rt_until_cont hact (ip93 700 (by decide)) (by rw [fn93_op_c17 20 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h2
  -- 3) 701..716: LOAD_T0_PAIR_PK + 4-iter COLSK
  let a0 := decodeEF3_24 (shared.extract 144 168)
  let a1 := decodeEF3_24 (shared.extract 168 192)
  let a2 := decodeEF3_24 (shared.extract 192 216)
  let a3 := decodeEF3_24 (shared.extract 216 240)
  let a4 := decodeEF3_24 (shared.extract 240 264)
  let a5 := decodeEF3_24 (shared.extract 264 288)
  let pairsStack := ((List.range nB).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
    leavesAct.extract (528 * j) (528 * j + 512)])).flatten ++ postPairTail
  let hoisted : List ByteArray :=
    [encodeScriptNum (colsk a5).2.2, encodeScriptNum (colsk a5).2.1, encodeScriptNum (colsk a5).1,
     encodeScriptNum (colsk a4).2.2, encodeScriptNum (colsk a4).2.1, encodeScriptNum (colsk a4).1,
     encodeScriptNum (colsk a3).2.2, encodeScriptNum (colsk a3).2.1, encodeScriptNum (colsk a3).1,
     encodeScriptNum (colsk a2).2.2, encodeScriptNum (colsk a2).2.1, encodeScriptNum (colsk a2).1,
     encodeScriptNum (pack17 a1), encodeScriptNum (pack17 a0)]
  have hHoist : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 701, codeSep := cs, stack := ByteArray.empty :: pairsStack,
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 716, codeSep := cs, stack := hoisted ++ pairsStack,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hPairsLen : ((List.range nB).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
        leavesAct.extract (528 * j) (528 * j + 512)])).flatten.length = 2 * nB := by
      have h : ∀ l : List Nat, (l.map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * j))),
          leavesAct.extract (528 * j) (528 * j + 512)])).flatten.length = 2 * l.length := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
      rw [h, List.length_range]
    have hPairsLen2 : pairsStack.length = 2 * nB + 5 := by dsimp only [pairsStack]; rw [List.length_append, hPairsLen]; rfl
    have hShPick : pairsStack[pairsStack.length - 2]? = some shared := by
      rw [hPairsLen2]; dsimp only [pairsStack]
      rw [List.getElem?_append_right (by omega), hPairsLen]
      simp [postPairTail, show 2 * nB + 5 - 2 - 2 * nB = 3 by omega]
    have hColIter : ∀ (i : Nat) (remA : ByteArray) (accC : List ByteArray),
        i < 4 → remA = shared.extract (192 + 24 * i) 288 →
        let a := decodeEF3_24 (shared.extract (192 + 24 * i) (192 + 24 * (i + 1)))
        ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 704, codeSep := cs, stack := remA :: accC,
            altStack := alt, controlStack := .loop 703 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 714, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * (3 - i)) == 0) = true then 1 else 0) ::
                     shared.extract (192 + 24 * (i + 1)) 288 ::
                     encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: accC,
            altStack := alt, controlStack := .loop 703 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro i remA accC hi hrem; subst hrem
      have hactL : executionIsActive (.loop 703 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hSz : (shared.extract (192 + 24 * i) 288).size = 24 * (4 - i) := by
        rw [ba_size_extract _ (192 + 24 * i) 288 (by omega), hSharedSz]; omega
      have hHd : (shared.extract (192 + 24 * i) 288).extract 0 24 = shared.extract (192 + 24 * i) (192 + 24 * (i + 1)) := by
        have h := ba_extract_extract shared (192 + 24 * i) 288 0 24 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero, show 192 + 24 * i + 24 = 192 + 24 * (i + 1) by omega] at h; exact h
      have hTl : (shared.extract (192 + 24 * i) 288).extract 24 (shared.extract (192 + 24 * i) 288).size =
          shared.extract (192 + 24 * (i + 1)) 288 := by
        rw [hSz]
        have h := ba_extract_extract shared (192 + 24 * i) 288 24 (24 * (3 - i)) (by omega) (by omega)
        rw [show 24 + 24 * (3 - i) = 24 * (4 - i) by omega,
            show 192 + 24 * i + 24 = 192 + 24 * (i + 1) by omega,
            show 192 + 24 * (i + 1) + 24 * (3 - i) = 288 by omega] at h; exact h
      have hACan : (decodeEF3_24 (shared.extract (192 + 24 * i) (192 + 24 * (i + 1)))).canonical := by
        have h := hAlpCan (i + 2) (by omega)
        rw [show 144 + 24 * (i + 2) = 192 + 24 * i by omega,
            show 144 + 24 * (i + 2 + 1) = 192 + 24 * (i + 1) by omega] at h; exact h
      apply Exists.intro
      apply rt_push (.direct 1) _ hcfg hactL (ip93 704 (by decide)) (by rw [fn93_op_c17 24 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_24]
      apply rt_split hcfg hactL (ip93 705 (by decide)) (by rw [fn93_op_c17 25 (by decide)]; rfl) (fitsNum_small 24 (by decide)) (by omega)
      rw [hHd, hTl]
      apply rt_toAlt hactL (ip93 706 (by decide)) (by rw [fn93_op_c17 26 (by decide)]; rfl)
      apply rt_push (.direct 1) _ hcfg hactL (ip93 707 (by decide)) (by rw [fn93_op_c17 27 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn61_UNP_EF hactL (ip93 708 (by decide)) (by rw [fn93_op_c17 28 (by decide)]; rfl) hlk16 decode_m2v2FnBody_61
        ⟨hcfg, rfl, rfl, rfl, _, _, by rw [ba_size_extract _ (192 + 24 * i) (192 + 24 * (i + 1)) (by omega), hSharedSz]; omega, hACan, rfl, rfl⟩
      apply rt_smallInt 7 hactL (ip93 709 (by decide)) (by rw [fn93_op_c17 29 (by decide)]; rfl)
      rw [t0_enc_small7]
      apply rt_invoke cert_m2v2_fn53_COLSK hactL (ip93 710 (by decide)) (by rw [fn93_op_c17 30 (by decide)]; rfl) hlk07 decode_m2v2FnBody_53
        ⟨hcfg, rfl, rfl, rfl, _, _, hACan, rfl, rfl⟩
      apply rt_fromAlt hactL (ip93 711 (by decide)) (by rw [fn93_op_c17 31 (by decide)]; rfl)
      apply rt_size hactL (ip93 712 (by decide)) (by rw [fn93_op_c17 32 (by decide)]; rfl)
      have hTlSz : (shared.extract (192 + 24 * (i + 1)) 288).data.size = 24 * (3 - i) := by
        change (shared.extract (192 + 24 * (i + 1)) 288).size = 24 * (3 - i)
        rw [ba_size_extract _ (192 + 24 * (i + 1)) 288 (by omega), hSharedSz]; omega
      rw [hTlSz]
      apply rt_not hcfg hactL (ip93 713 (by decide)) (by rw [fn93_op_c17 33 (by decide)]; rfl) (fitsNum_small (24 * (3 - i)) (by omega))
      exact runsTo_refl _
    obtain ⟨ci0, hi0⟩ := hColIter 0 _ (encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: pairsStack) (by decide) rfl
    obtain ⟨ci1, hi1⟩ := hColIter 1 _ _ (by decide) rfl
    obtain ⟨ci2, hi2⟩ := hColIter 2 _ _ (by decide) rfl
    obtain ⟨ci3, hi3⟩ := hColIter 3 _ _ (by decide) rfl
    apply Exists.intro
    apply rt_push (.direct 1) _ hcfg hact (ip93 701 (by decide)) (by rw [fn93_op_c17 21 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn31_LOAD_T0_PAIR_PK hact (ip93 702 (by decide)) (by rw [fn93_op_c17 22 (by decide)]; rfl) hlkB3 decode_m2v2FnBody_31
      ⟨hcfg, htbl, rfl, rfl, ByteArray.empty, ByteArray.mk #[0x81], shared, pairsStack, alt,
       by rw [hPairsLen2]; omega, by rw [hPairsLen2]; omega,
       hShPick, by omega, hAlpCan 0 (by decide), hAlpCan 1 (by decide), rfl, rfl, rfl, rfl⟩
    apply t0_rt_begin hact (ip93 703 (by decide)) (by rw [fn93_op_c17 23 (by decide)]; rfl)
    apply runsTo_trans hi0
    apply t0_rt_until_cont hact (ip93 714 (by decide)) (by rw [fn93_op_c17 34 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi1
    apply t0_rt_until_cont hact (ip93 714 (by decide)) (by rw [fn93_op_c17 34 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi2
    apply t0_rt_until_cont hact (ip93 714 (by decide)) (by rw [fn93_op_c17 34 (by decide)]; rfl) (by decide)
    apply runsTo_trans hi3
    apply t0_rt_until_exit hact (ip93 714 (by decide)) (by rw [fn93_op_c17 34 (by decide)]; rfl) toBool_one_true
    apply rt_drop hact (ip93 715 (by decide)) (by rw [fn93_op_c17 35 (by decide)]; rfl)
    exact runsTo_refl _
  -- 4) 718..733: FOLD_T0_BASE_K6 + CANON17 loop (`nB` iterations)
  have hFoldLoop : ∀ (k off : Nat) (accF : List ByteArray),
      1 ≤ k → off + k = nB →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 719, codeSep := cs,
          stack := hoisted ++ (((List.range k).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j)))),
            leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)])).flatten ++ postPairTail),
          altStack := accF, controlStack := .loop 718 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 734, codeSep := cs,
          stack := hoisted ++ postPairTail,
          altStack := ((List.range k).map (fun j =>
            encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512))
              (m2v2T0Ybi (readU32LE qB (4 * (off + j)))))))).reverse ++ accF,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro off accF _ hoff
      have hactL : executionIsActive (.loop 718 false :: ctrl) = true := by simp [executionIsActive, hact]
      let ybi := m2v2T0Ybi (readU32LE qB (4 * off))
      let leaf := leavesAct.extract (528 * off) (528 * off + 512)
      let tailPairs := ((List.range m).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j)))),
        leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)])).flatten ++ postPairTail
      have hSplit : ((List.range (m + 1)).map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j)))),
          leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)])).flatten ++ postPairTail =
          encodeScriptNum ybi :: leaf :: tailPairs := by
        rw [show List.range (m + 1) = 0 :: (List.range m).map Nat.succ from List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map, List.flatten_cons, List.cons_append, List.nil_append, Nat.add_zero]
        have hmap : List.map ((fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + j)))),
            leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)]) ∘ Nat.succ) (List.range m) =
            List.map (fun j => [encodeScriptNum (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j)))),
            leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)]) (List.range m) := by
          apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
        rw [hmap]
      rw [hSplit]
      have hLeafSz : leaf.size = 512 := by rw [ba_size_extract _ (528 * off) (528 * off + 512) (by omega), hLvSz]; omega
      have hLeafC : ∀ j < 64, FpCanon (readU64LE leaf (8 * j)) := hLeafCan off (by omega)
      have ha0C := hAlpCan 0 (by decide); have ha1C := hAlpCan 1 (by decide)
      have ha2C := hAlpCan 2 (by decide); have ha3C := hAlpCan 3 (by decide)
      have ha4C := hAlpCan 4 (by decide); have ha5C := hAlpCan 5 (by decide)
      have hpbF : PackedBound (128 * 256 ^ 16) (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 :=
        t0_pb_mono (foldT0BaseK6Spec_packedBound a0 a1 a2 a3 a4 a5 leaf ybi ha2C ha3C ha4C ha5C hLeafSz hLeafC) (by decide)
      have hunpF : unpack17 (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 =
          foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi :=
        unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi ha2C ha3C ha4C ha5C hLeafSz hLeafC
      have hRoll1 : removeAt 15 (hoisted ++ encodeScriptNum ybi :: leaf :: tailPairs) =
          some (leaf, hoisted ++ encodeScriptNum ybi :: tailPairs) := rfl
      have hRoll2 : removeAt 15 (leaf :: (hoisted ++ encodeScriptNum ybi :: tailPairs)) =
          some (encodeScriptNum ybi, leaf :: (hoisted ++ tailPairs)) := rfl
      have hOne : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 719, codeSep := cs,
            stack := hoisted ++ encodeScriptNum ybi :: leaf :: tailPairs,
            altStack := accF, controlStack := .loop 718 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 728, codeSep := cs,
            stack := hoisted ++ tailPairs,
            altStack := encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF,
            controlStack := .loop 718 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_smallInt 15 hactL (ip93 719 (by decide)) (by rw [fn93_op_c17 39 (by decide)]; rfl)
        apply rt_roll hcfg hactL (ip93 720 (by decide)) (by rw [fn93_op_c18 0 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hRoll1
        apply rt_smallInt 15 hactL (ip93 721 (by decide)) (by rw [fn93_op_c18 1 (by decide)]; rfl)
        apply rt_roll hcfg hactL (ip93 722 (by decide)) (by rw [fn93_op_c18 2 (by decide)]; rfl) (fitsNum_small 15 (by decide)) hRoll2
        apply rt_push (.direct 1) _ hcfg hactL (ip93 723 (by decide)) (by rw [fn93_op_c18 3 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn82_FOLD_T0_BASE_K6 hactL (ip93 724 (by decide)) (by rw [fn93_op_c18 4 (by decide)]; rfl) hlk2F decode_m2v2FnBody_82
          ⟨hcfg, htbl, rfl, rfl, rfl, a0, a1, a2, a3, a4, a5, leaf, ybi, tailPairs,
           ha0C, ha1C, ha2C, ha3C, ha4C, ha5C, hLeafSz, hLeafC, t0_fpCanon_mod _, rfl, rfl⟩
        apply rt_smallInt 1 hactL (ip93 725 (by decide)) (by rw [fn93_op_c18 5 (by decide)]; rfl)
        rw [t0_enc_small1]
        apply rt_invoke cert_m2v2_fn47_CANON17_pb hactL (ip93 726 (by decide)) (by rw [fn93_op_c18 6 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
          ⟨hcfg, rfl, rfl, rfl, _, hoisted ++ tailPairs, hpbF, rfl, rfl⟩
        rw [hunpF]
        apply rt_toAlt hactL (ip93 727 (by decide)) (by rw [fn93_op_c18 7 (by decide)]; rfl)
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hOne
      cases m with
      | zero =>
        have hPick14 : (hoisted ++ tailPairs)[14]? = some ByteArray.empty := rfl
        apply Exists.intro; apply runsTo_trans h1
        apply rt_smallInt 14 hactL (ip93 728 (by decide)) (by rw [fn93_op_c18 8 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 729 (by decide)) (by rw [fn93_op_c18 9 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hPick14
        apply rt_size hactL (ip93 730 (by decide)) (by rw [fn93_op_c18 10 (by decide)]; rfl)
        apply rt_nip hactL (ip93 731 (by decide)) (by rw [fn93_op_c18 11 (by decide)]; rfl)
        apply rt_not hcfg hactL (ip93 732 (by decide)) (by rw [fn93_op_c18 12 (by decide)]; rfl) (fitsNum_small 0 (by decide))
        apply t0_rt_until_exit hact (ip93 733 (by decide)) (by rw [fn93_op_c18 13 (by decide)]; rfl)
          (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide]; exact toBool_one_true)
        simpa [List.range_succ, tailPairs] using runsTo_refl _
      | succ m' =>
        let ybiNext := m2v2T0Ybi (readU32LE qB (4 * (off + 1)))
        have hPick14 : (hoisted ++ tailPairs)[14]? = some (encodeScriptNum ybiNext) := by
          dsimp only [tailPairs]
          rw [show List.range (m' + 1) = 0 :: (List.range m').map Nat.succ from List.range_succ_eq_map]
          simp [hoisted, ybiNext]
        have hSzNe0 : (encodeScriptNum ybiNext).data.size ≠ 0 := t0_pos_size_ne_zero ybiNext (t0_ybi_pos _)
        have hSzFits : FitsNum (Int.ofNat (encodeScriptNum ybiNext).data.size) :=
          t0_fpCanon_encSize_fits ybiNext (t0_fpCanon_mod _)
        obtain ⟨c3, h3⟩ := ih (off + 1) (encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF) (by omega) (by omega)
        have hRev : ((List.range (m' + 1)).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
            (leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)) (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j)))))))).reverse ++
            encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf ybi)) :: accF =
            ((List.range (m' + 2)).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
            (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)) (m2v2T0Ybi (readU32LE qB (4 * (off + j)))))))).reverse ++ accF := by
          rw [show List.range (m' + 2) = 0 :: (List.range (m' + 1)).map Nat.succ from List.range_succ_eq_map]
          simp only [List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_zero]
          have hmap : List.map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + 1 + j)) (528 * (off + 1 + j) + 512)) (m2v2T0Ybi (readU32LE qB (4 * (off + 1 + j))))))) (List.range (m' + 1)) =
              List.map ((fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
              (leavesAct.extract (528 * (off + j)) (528 * (off + j) + 512)) (m2v2T0Ybi (readU32LE qB (4 * (off + j))))))) ∘ Nat.succ) (List.range (m' + 1)) := by
            apply List.map_congr_left; intro j _; simp only [Function.comp]; rw [show off + j.succ = off + 1 + j by omega]
          rw [hmap]
        rw [hRev] at h3
        apply Exists.intro; apply runsTo_trans h1
        apply rt_smallInt 14 hactL (ip93 728 (by decide)) (by rw [fn93_op_c18 8 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 729 (by decide)) (by rw [fn93_op_c18 9 (by decide)]; rfl) (fitsNum_small 14 (by decide)) hPick14
        apply rt_size hactL (ip93 730 (by decide)) (by rw [fn93_op_c18 10 (by decide)]; rfl)
        apply rt_nip hactL (ip93 731 (by decide)) (by rw [fn93_op_c18 11 (by decide)]; rfl)
        apply rt_not hcfg hactL (ip93 732 (by decide)) (by rw [fn93_op_c18 12 (by decide)]; rfl) hSzFits
        have hne0 : (Int.ofNat (encodeScriptNum ybiNext).data.size == 0) = false :=
          beq_false_of_ne (fun h => hSzNe0 (Int.ofNat.inj h))
        rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply t0_rt_until_cont hact (ip93 733 (by decide)) (by rw [fn93_op_c18 13 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h3
  -- 5) 734..750: drop 15 items + pop `fs` from altStack
  let altF := ((List.range nB).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
    (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qB (4 * j))))))).reverse ++ (ByteArray.mk #[0x81] :: alt)
  have hDrop15 : ∀ (k : Nat) (xs rest : List ByteArray),
      1 ≤ k → k ≤ 15 → xs.length = k →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 736, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (xs ++ rest), altStack := altF,
          controlStack := .loop 735 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 742, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: rest, altStack := altF,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro xs rest _ hmLe hxsLen
      cases xs with
      | nil => simp at hxsLen
      | cons x xs' =>
        have hactL : executionIsActive (.loop 735 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hOne : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 736, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (m + 1)) :: x :: (xs' ++ rest), altStack := altF,
              controlStack := .loop 735 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 741, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) :: encodeScriptNum (Int.ofNat m) :: (xs' ++ rest),
              altStack := altF, controlStack := .loop 735 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_swap hactL (ip93 736 (by decide)) (by rw [fn93_op_c18 16 (by decide)]; rfl)
          apply rt_drop hactL (ip93 737 (by decide)) (by rw [fn93_op_c18 17 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip93 738 (by decide)) (by rw [fn93_op_c18 18 (by decide)]; rfl)
            (fitsNum_small (m + 1) (by omega)) (by rw [t0_ofNat_1sub]; exact fitsNum_small m (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip93 739 (by decide)) (by rw [fn93_op_c18 19 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 740 (by decide)) (by rw [fn93_op_c18 20 (by decide)]; rfl) (fitsNum_small m (by omega))
          exact runsTo_refl _
        obtain ⟨c1, h1⟩ := hOne
        cases m with
        | zero =>
          cases xs' with
          | nil =>
            rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide] at h1
            apply Exists.intro; apply runsTo_trans h1
            apply t0_rt_until_exit hact (ip93 741 (by decide)) (by rw [fn93_op_c18 21 (by decide)]; rfl) toBool_one_true
            exact runsTo_refl _
          | cons _ _ => simp at hxsLen
        | succ m' =>
          have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
          rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨c2, h2⟩ := ih xs' rest (by omega) (by omega) (by simp at hxsLen; omega)
          apply Exists.intro; apply runsTo_trans h1
          apply t0_rt_until_cont hact (ip93 741 (by decide)) (by rw [fn93_op_c18 21 (by decide)]; rfl)
            (htb := (by decide : toBool (encodeScriptNum 0) = false))
          exact h2
  have hPopAlt : ∀ (items acc : List ByteArray),
      (∀ b ∈ items, ∃ e : EF3, e.canonical ∧ b = encodeScriptNum (pack17 e)) →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 744, codeSep := cs, stack := acc,
          altStack := items ++ (ByteArray.mk #[0x81] :: alt),
          controlStack := .loop 743 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 749, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: (items.reverse ++ acc), altStack := alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro items
    induction items with
    | nil =>
      intro acc _
      have hactL : executionIsActive (.loop 743 false :: ctrl) = true := by simp [executionIsActive, hact]
      apply Exists.intro
      apply rt_fromAlt hactL (ip93 744 (by decide)) (by rw [fn93_op_c18 24 (by decide)]; rfl)
      apply rt_dup hactL (ip93 745 (by decide)) (by rw [fn93_op_c18 25 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 746 (by decide)) (by rw [fn93_op_c18 26 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0, t0_enc_neg1]
      apply rt_lt hcfg hactL (ip93 747 (by decide)) (by rw [fn93_op_c18 27 (by decide)]; rfl)
        (fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)) (fitsNum_small 0 (by decide))
      rw [show decide ((-1 : Int) < Int.ofNat 0) = true by decide]
      apply t0_rt_until_exit hact (ip93 748 (by decide)) (by rw [fn93_op_c18 28 (by decide)]; rfl) rfl
      exact runsTo_refl _
    | cons b bs ih =>
      intro acc hItems
      rcases hItems b (by simp) with ⟨e, heC, rfl⟩
      have hactL : executionIsActive (.loop 743 false :: ctrl) = true := by simp [executionIsActive, hact]
      obtain ⟨c2, h2⟩ := ih (encodeScriptNum (pack17 e) :: acc) (fun x hx => hItems x (by simp [hx]))
      apply Exists.intro
      apply rt_fromAlt hactL (ip93 744 (by decide)) (by rw [fn93_op_c18 24 (by decide)]; rfl)
      apply rt_dup hactL (ip93 745 (by decide)) (by rw [fn93_op_c18 25 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 746 (by decide)) (by rw [fn93_op_c18 26 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0]
      apply rt_lt hcfg hactL (ip93 747 (by decide)) (by rw [fn93_op_c18 27 (by decide)]; rfl)
        (t0_pack17_fits e heC) (fitsNum_small 0 (by decide))
      have hGe0 := t0_pack17_nonneg e heC
      rw [show decide (pack17 e < Int.ofNat 0) = false from decide_eq_false (by change ¬ (pack17 e < 0); omega)]
      apply t0_rt_until_cont hact (ip93 748 (by decide)) (by rw [fn93_op_c18 28 (by decide)]; rfl) rfl
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; exact h2
  -- Stitch Phase 2 together!
  obtain ⟨cy, hy⟩ := hYbiStep nB 0 (ByteArray.mk #[0x81] :: alt) hnBLo (by omega)
  rw [Nat.mul_zero, ← hQBSz, t0_ba_extract_full] at hy; simp only [Nat.zero_add] at hy
  obtain ⟨cp, hp⟩ := hPairLoop nB postPairTail hnBLo (Nat.le_refl _)
  rw [← hLvSz, t0_ba_extract_full] at hp
  obtain ⟨ch, hh⟩ := hHoist
  obtain ⟨cf, hf⟩ := hFoldLoop nB 0 (ByteArray.mk #[0x81] :: alt) hnBLo (by omega)
  simp only [Nat.zero_add] at hf
  obtain ⟨cd, hd⟩ := hDrop15 15 (hoisted ++ [ByteArray.empty]) [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB] (by decide) (by decide) rfl
  obtain ⟨cpop, hpop⟩ := hPopAlt
    (((List.range nB).map (fun j => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
      (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qB (4 * j))))))).reverse)
    [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB]
    (by
      intro b hb; rw [List.mem_reverse, List.mem_map] at hb
      rcases hb with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
      refine ⟨_, ?_, rfl⟩
      rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 (leavesAct.extract (528 * j) (528 * j + 512)) (m2v2T0Ybi (readU32LE qB (4 * j)))
        (hAlpCan 2 (by decide)) (hAlpCan 3 (by decide)) (hAlpCan 4 (by decide)) (hAlpCan 5 (by decide))
        (by rw [ba_size_extract _ (528 * j) (528 * j + 512) (by omega), hLvSz]; omega) (hLeafCan j hj)]
      unfold unpack17; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩)
  rw [List.reverse_reverse] at hpop
  apply Exists.intro
  apply rt_push (.direct 1) _ hcfg hact (ip93 660 (by decide)) (by rw [fn93_op_c16 20 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn6_INIT_POW_TABLE hact (ip93 661 (by decide)) (by rw [fn93_op_c16 21 (by decide)]; rfl) hlk9A decode_m2v2FnBody_6
    ⟨hcfg, htbl, rfl, rfl, leavesAct, qB, [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB], rfl, rfl, rfl⟩
  rw [hW24Eq]
  apply t0_rt_begin hact (ip93 662 (by decide)) (by rw [fn93_op_c16 22 (by decide)]; rfl)
  apply runsTo_trans hy
  apply rt_drop hact (ip93 681 (by decide)) (by rw [fn93_op_c17 1 (by decide)]; rfl)
  apply rt_2drop hact (ip93 682 (by decide)) (by rw [fn93_op_c17 2 (by decide)]; rfl)
  apply rt_2drop hact (ip93 683 (by decide)) (by rw [fn93_op_c17 3 (by decide)]; rfl)
  apply rt_2drop hact (ip93 684 (by decide)) (by rw [fn93_op_c17 4 (by decide)]; rfl)
  apply rt_nip hact (ip93 685 (by decide)) (by rw [fn93_op_c17 5 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 686 (by decide)) (by rw [fn93_op_c17 6 (by decide)]; rfl) (by decide) (by decide)
  apply rt_swap hact (ip93 687 (by decide)) (by rw [fn93_op_c17 7 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 688 (by decide)) (by rw [fn93_op_c17 8 (by decide)]; rfl)
  apply runsTo_trans hp
  apply runsTo_trans hh
  apply rt_op1Negate hact (ip93 716 (by decide)) (by rw [fn93_op_c17 36 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 717 (by decide)) (by rw [fn93_op_c17 37 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 718 (by decide)) (by rw [fn93_op_c17 38 (by decide)]; rfl)
  have hf' : RunsTo cf
      { ops := m2v2FnOps_93, ip := 719, codeSep := cs, stack := hoisted ++ pairsStack,
        altStack := ByteArray.mk #[0x81] :: alt, controlStack := .loop 718 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 734, codeSep := cs, stack := hoisted ++ postPairTail,
        altStack := altF, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [pairsStack, altF] using hf
  apply runsTo_trans hf'
  apply rt_smallInt 15 hact (ip93 734 (by decide)) (by rw [fn93_op_c18 14 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 735 (by decide)) (by rw [fn93_op_c18 15 (by decide)]; rfl)
  have hd' : RunsTo cd
      { ops := m2v2FnOps_93, ip := 736, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 15) :: (hoisted ++ postPairTail), altStack := altF,
        controlStack := .loop 735 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 742, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB], altStack := altF,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa [postPairTail, List.append_assoc] using hd
  apply runsTo_trans hd'
  apply rt_drop hact (ip93 742 (by decide)) (by rw [fn93_op_c18 22 (by decide)]; rfl)
  apply t0_rt_begin hact (ip93 743 (by decide)) (by rw [fn93_op_c18 23 (by decide)]; rfl)
  apply runsTo_trans hpop
  apply rt_drop hact (ip93 749 (by decide)) (by rw [fn93_op_c18 29 (by decide)]; rfl)
  exact runsTo_refl _

/-- Phase 3 of IN 5 (`ip = 750..851`, when `1 ≤ nB ≤ 8`): `LOAD_SHARED_960_PK`, 19-iteration
    `gamma1`-power sum over `11 ≤ u < 11 + nB`, drop `nB` items, verify `sumS · 64^{-1} = sumSBB`,
    drain stack, push `1`. -/
theorem fn93_t0b_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (nB : Nat) (mults shared sumSBB : ByteArray) (fsE : List EF3) (alt : List ByteArray)
    (hnBLo : 1 ≤ nB) (hnBHi : nB ≤ 8) (hFsLen : fsE.length = nB)
    (hFsCan : ∀ e ∈ fsE, e.canonical)
    (hMultsSz : mults.size = 19) (hSharedSz : shared.size = 1151)
    (hGam1Can : (decodeEF3_24 (shared.extract 960 984)).canonical)
    (hSumSEq :
      let gam1 := decodeEF3_24 (shared.extract 960 984)
      let sumS := m2v2T0BGamAccum mults 11 (11 + nB) gam1 fsE 0 19 (EF3.mul gam1 gam1) EF3.zero
      encodeEF3_24 (EF3.scale sumS M2V2_INV_64) = sumSBB) :
    let fs := fsE.map (fun e => encodeScriptNum (pack17 e))
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 750, codeSep := cs,
        stack := fs ++ [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 851, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let fs := fsE.map (fun e => encodeScriptNum (pack17 e))
  let tail4 := [encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB]
  let fStack := fs ++ tail4
  let gam1 := decodeEF3_24 (shared.extract 960 984)
  have hlk9D := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_9
  have hlk00 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk01 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_47
  have hlk03 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_49
  have hlk05 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_51
  have hFsSLen : fs.length = nB := by simp [fs, hFsLen]
  have hFLen : fStack.length = nB + 4 := by simp [fStack, tail4, hFsSLen]
  -- 1) 19-iteration gamma1 loop (774..822)
  have hGamLoop : ∀ (k off : Nat) (gPow acc : EF3),
      1 ≤ k → off + k = 19 → gPow.canonical → acc.canonical →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 775, codeSep := cs,
          stack := encodeScriptNum (pack17 acc) :: encodeScriptNum (pack17 gPow) ::
                   encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                   encodeScriptNum (Int.ofNat (11 + nB)) :: fStack,
          altStack := mults.extract off 19 :: alt,
          controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 822, codeSep := cs,
          stack := encodeScriptNum (pack17 (m2v2T0BGamAccum mults 11 (11 + nB) gam1 fsE off k gPow acc)) ::
                   encodeScriptNum (pack17 (t0MulPow gam1 k gPow)) ::
                   encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                   encodeScriptNum (Int.ofNat (11 + nB)) :: fStack,
          altStack := ByteArray.empty :: alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro off gPow acc _ hoff hgC haC
      have hactL : executionIsActive (.loop 774 false :: ctrl) = true := by simp [executionIsActive, hact]
      let remM := mults.extract off 19
      have hRemSz : remM.size = m + 1 := by rw [ba_size_extract _ off 19 (by omega), hMultsSz]; omega
      let u := decodeNatLE (mults.extract off (off + 1)).data.toList
      have huLt256 : u < 256 := by
        have h1 : (mults.extract off (off + 1)).data.toList.length = 1 := by
          change (mults.extract off (off + 1)).size = 1
          rw [ba_size_extract _ off (off + 1) (by omega), hMultsSz]; omega
        cases hL : (mults.extract off (off + 1)).data.toList with
        | nil => rw [hL] at h1; simp at h1
        | cons b bs =>
          cases bs with
          | cons _ _ => rw [hL] at h1; simp at h1
          | nil => dsimp [u]; rw [hL]; simp [decodeNatLE]; exact b.toNat_lt
      have hHd : remM.extract 0 1 = mults.extract off (off + 1) := by
        have h := ba_extract_extract mults off 19 0 1 (by omega) (by omega)
        rw [Nat.zero_add, Nat.add_zero] at h; exact h
      have hTl : remM.extract 1 remM.size = mults.extract (off + 1) 19 := by
        rw [hRemSz]
        have h := ba_extract_extract mults off 19 1 m (by omega) (by omega)
        rw [show 1 + m = m + 1 by omega, show off + 1 + m = 19 by omega] at h; exact h
      have hDecU : decodeScriptNum (mults.extract off (off + 1) ++ ByteArray.mk #[0x00]) = Int.ofNat u := by
        change decodeScriptNum (mults.extract off (off + 1) ++ zeroByte) = Int.ofNat u
        rw [decodeScriptNum_append_zero]
      let cond := decide (11 ≤ u) && decide (u < 11 + nB)
      let acc1 := if 11 ≤ u ∧ u < 11 + nB then EF3.add acc (EF3.mul (fsE.getD (u - 11) EF3.zero) gPow) else acc
      let base5 := [encodeScriptNum (pack17 acc), encodeScriptNum (pack17 gPow),
                    encodeScriptNum (pack17 gam1), encodeScriptNum (Int.ofNat 11), encodeScriptNum (Int.ofNat (11 + nB))] ++ fStack
      have hHead : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 775, codeSep := cs, stack := base5, altStack := remM :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 791, codeSep := cs,
            stack := encodeBool cond :: encodeScriptNum (Int.ofNat u) :: base5,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_fromAlt hactL (ip93 775 (by decide)) (by rw [fn93_op_c19 15 (by decide)]; rfl)
        apply rt_smallInt 1 hactL (ip93 776 (by decide)) (by rw [fn93_op_c19 16 (by decide)]; rfl)
        apply rt_split hcfg hactL (ip93 777 (by decide)) (by rw [fn93_op_c19 17 (by decide)]; rfl) (fitsNum_small 1 (by decide)) (by omega)
        rw [hHd, hTl]
        apply rt_toAlt hactL (ip93 778 (by decide)) (by rw [fn93_op_c19 18 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (ip93 779 (by decide)) (by rw [fn93_op_c19 19 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactL (ip93 780 (by decide)) (by rw [fn93_op_c19 20 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ off (off + 1) (by omega), hMultsSz]; change min (off + 1) 19 - off + 1 ≤ 10000; omega)
        apply rt_bin2num hcfg hactL (ip93 781 (by decide)) (by rw [fn93_op_c19 21 (by decide)]; rfl)
          (by rw [t0_ba_data_size_append, ba_size_extract _ off (off + 1) (by omega), hMultsSz]; change min (off + 1) 19 - off + 1 ≤ 10000; omega)
          (by rw [hDecU]; exact fitsNum_small u (by omega))
        rw [hDecU]
        apply rt_dup hactL (ip93 782 (by decide)) (by rw [fn93_op_c19 22 (by decide)]; rfl)
        apply rt_smallInt 5 hactL (ip93 783 (by decide)) (by rw [fn93_op_c19 23 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 784 (by decide)) (by rw [fn93_op_c19 24 (by decide)]; rfl) (fitsNum_small 5 (by decide)) rfl
        apply t0_rt_ge hcfg hactL (ip93 785 (by decide)) (by rw [fn93_op_c19 25 (by decide)]; rfl)
          (fitsNum_small u (by omega)) (fitsNum_small 11 (by decide))
        apply rt_over hactL (ip93 786 (by decide)) (by rw [fn93_op_c19 26 (by decide)]; rfl)
        apply rt_smallInt 7 hactL (ip93 787 (by decide)) (by rw [fn93_op_c19 27 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 788 (by decide)) (by rw [fn93_op_c19 28 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
        apply rt_lt hcfg hactL (ip93 789 (by decide)) (by rw [fn93_op_c19 29 (by decide)]; rfl)
          (fitsNum_small u (by omega)) (fitsNum_small (11 + nB) (by omega))
        rw [t0_encodeBool_eq (decide (Int.ofNat u ≥ Int.ofNat 11)), t0_encodeBool_eq (decide (Int.ofNat u < Int.ofNat (11 + nB)))]
        apply t0_rt_boolAnd hcfg hactL (ip93 790 (by decide)) (by rw [fn93_op_c19 30 (by decide)]; rfl)
          (by split <;> exact fitsNum_small _ (by decide))
          (by split <;> exact fitsNum_small _ (by decide))
        have hbEq : ((if decide (Int.ofNat u ≥ Int.ofNat 11) = true then Int.ofNat 1 else Int.ofNat 0) != 0 &&
                     (if decide (Int.ofNat u < Int.ofNat (11 + nB)) = true then Int.ofNat 1 else Int.ofNat 0) != 0) = cond := by
          have h1 : decide (Int.ofNat u ≥ Int.ofNat 11) = decide (11 ≤ u) := by simp only [ge_iff_le, Int.ofNat_eq_natCast, Int.ofNat_le]
          have h2 : decide (Int.ofNat u < Int.ofNat (11 + nB)) = decide (u < 11 + nB) := by simp only [Int.ofNat_eq_natCast, Int.ofNat_lt]
          rw [h1, h2]; dsimp [cond]
          cases decide (11 ≤ u) <;> cases decide (u < 11 + nB) <;> rfl
        rw [hbEq]; exact runsTo_refl _
      have hBranch : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 791, codeSep := cs,
            stack := encodeBool cond :: encodeScriptNum (Int.ofNat u) :: base5,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 808, codeSep := cs,
            stack := encodeScriptNum (pack17 acc1) :: encodeScriptNum (pack17 gPow) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + nB)) :: fStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        by_cases hu : 11 ≤ u ∧ u < 11 + nB
        · have hcondT : cond = true := by
            dsimp [cond]
            rw [decide_eq_true hu.1, decide_eq_true hu.2]; rfl
          have hacc1 : acc1 = EF3.add acc (EF3.mul (fsE.getD (u - 11) EF3.zero) gPow) := ite_eq_left hu
          rw [hcondT, hacc1]
          have hactT : executionIsActive (.cond true :: .loop 774 false :: ctrl) = true := by simp [executionIsActive, hact]
          let fu := fsE.getD (u - 11) EF3.zero
          have hfuC : fu.canonical := by
            have hmem : fsE[u - 11]'(by omega) ∈ fsE := List.getElem_mem _
            have hget : fu = fsE[u - 11]'(by omega) := by simp [fu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u - 11 < fsE.length by omega)]
            rw [hget]; exact hFsCan _ hmem
          have hPickF : base5[u - 11 + 5]? = some (encodeScriptNum (pack17 fu)) := by
            have hsub : base5[u - 11 + 5]? = fStack[u - 11]? := rfl
            rw [hsub]; simp only [fStack]
            rw [List.getElem?_append_left (show u - 11 < fs.length by omega)]
            simp [fs, fu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u - 11 < fsE.length by omega)]
          have ⟨hpbF, hunpF⟩ := t0_add_mulUnredPk_spec acc fu gPow haC hfuC hgC
          have hpbMul : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 fu) (pack17 gPow)) :=
            m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound fu hfuC) (by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC)
          apply Exists.intro
          apply t0_rt_if hactL (ip93 791 (by decide)) (by rw [fn93_op_c19 31 (by decide)]; rfl)
          rw [show toBool (encodeBool true) = true by decide]
          apply rt_smallInt 4 hactT (ip93 792 (by decide)) (by rw [fn93_op_c19 32 (by decide)]; rfl)
          apply rt_pick hcfg hactT (ip93 793 (by decide)) (by rw [fn93_op_c19 33 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
          apply rt_sub hcfg hactT (ip93 794 (by decide)) (by rw [fn93_op_c19 34 (by decide)]; rfl)
            (fitsNum_small u (by omega)) (fitsNum_small 11 (by decide))
            (by rw [t0_ofNat_sub hu.1]; exact fitsNum_small (u - 11) (by omega))
          rw [t0_ofNat_sub hu.1]
          apply rt_smallInt 5 hactT (ip93 795 (by decide)) (by rw [fn93_op_c19 35 (by decide)]; rfl)
          apply rt_add hcfg hactT (ip93 796 (by decide)) (by rw [fn93_op_c19 36 (by decide)]; rfl)
            (fitsNum_small (u - 11) (by omega)) (fitsNum_small 5 (by decide))
            (by rw [t0_ofNat_add]; exact fitsNum_small (u - 11 + 5) (by omega))
          rw [t0_ofNat_add]
          apply rt_pick hcfg hactT (ip93 797 (by decide)) (by rw [fn93_op_c19 37 (by decide)]; rfl) (fitsNum_small (u - 11 + 5) (by omega)) hPickF
          apply rt_smallInt 2 hactT (ip93 798 (by decide)) (by rw [fn93_op_c19 38 (by decide)]; rfl)
          apply rt_pick hcfg hactT (ip93 799 (by decide)) (by rw [fn93_op_c19 39 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
          apply rt_smallInt 3 hactT (ip93 800 (by decide)) (by rw [fn93_op_c20 0 (by decide)]; rfl)
          rw [t0_enc_small3]
          apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hactT (ip93 801 (by decide)) (by rw [fn93_op_c20 1 (by decide)]; rfl) hlk03 decode_m2v2FnBody_49
            ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 fu, pack17 gPow, _, by decide, by decide, by decide,
             by simpa only [Nat.one_mul] using pack17_packedBound fu hfuC, by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC, rfl, rfl⟩
          apply rt_add hcfg hactT (ip93 802 (by decide)) (by rw [fn93_op_c20 2 (by decide)]; rfl)
            (t0_pack17_fits acc haC) (packedBound_fitsNum (by unfold PNat; decide) hpbMul)
            (packedBound_fitsNum (Nat.le_refl _) hpbF)
          apply rt_smallInt 1 hactT (ip93 803 (by decide)) (by rw [fn93_op_c20 3 (by decide)]; rfl)
          rw [t0_enc_small1]
          apply rt_invoke cert_m2v2_fn47_CANON17_pb hactT (ip93 804 (by decide)) (by rw [fn93_op_c20 4 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
            ⟨hcfg, rfl, rfl, rfl, _, _, hpbF, rfl, rfl⟩
          rw [hunpF]
          apply t0_rt_else (ip93 805 (by decide)) (by rw [fn93_op_c20 5 (by decide)]; rfl)
          apply runsTo_trans (t0_step_inactive_nonCtrl _ rfl rfl (ip93 806 (by decide)) (by rw [fn93_op_c20 6 (by decide)]; rfl))
          apply t0_rt_endif (ip93 807 (by decide)) (by rw [fn93_op_c20 7 (by decide)]; rfl)
          exact runsTo_refl _
        · have hcondF : cond = false := by
            dsimp [cond]
            by_cases h1 : 11 ≤ u
            · have h2 : ¬ (u < 11 + nB) := fun hc => hu ⟨h1, hc⟩
              rw [decide_eq_false h2]; simp
            · rw [decide_eq_false h1]; rfl
          have hacc1 : acc1 = acc := ite_eq_right hu
          rw [hcondF, hacc1]
          have hSkip : RunsTo 13
              { ops := m2v2FnOps_93, ip := 792, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                controlStack := .cond false :: .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := m2v2FnOps_93, ip := 805, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat u) :: base5, altStack := mults.extract (off + 1) 19 :: alt,
                controlStack := .cond false :: .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply t0_runsTo_skip_inactive _ 13 rfl rfl
            have ha := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c19 760 32 8 [] (by rw [m2v2Fn_93__sz_c19]; decide)
              (fun j hj => ⟨ip93 (760 + j) (by rw [m2v2Fn_93__sz_c19] at hj; omega), fn93_op_c19 j (by rw [m2v2Fn_93__sz_c19] at hj; exact hj)⟩)
            have hb := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c20 800 0 5 [] (by rw [m2v2Fn_93__sz_c20]; decide)
              (fun j hj => ⟨ip93 (800 + j) (by rw [m2v2Fn_93__sz_c20] at hj; omega), fn93_op_c20 j (by rw [m2v2Fn_93__sz_c20] at hj; exact hj)⟩)
            have h1 : t0SkipCtrlRun m2v2FnOps_93 792 8 [] = some [] := by rw [ha]; rfl
            have h2 : t0SkipCtrlRun m2v2FnOps_93 800 5 [] = some [] := by rw [hb]; rfl
            exact t0SkipCtrlRun_add m2v2FnOps_93 792 8 5 [] [] [] h1 h2
          apply Exists.intro
          apply t0_rt_if hactL (ip93 791 (by decide)) (by rw [fn93_op_c19 31 (by decide)]; rfl)
          rw [show toBool (encodeBool false) = false by decide]
          apply runsTo_trans hSkip
          apply t0_rt_else (ip93 805 (by decide)) (by rw [fn93_op_c20 5 (by decide)]; rfl)
          have hactT : executionIsActive (.cond (!false) :: .loop 774 false :: ctrl) = true := by simp [executionIsActive, hact]
          apply rt_drop hactT (ip93 806 (by decide)) (by rw [fn93_op_c20 6 (by decide)]; rfl)
          apply t0_rt_endif (ip93 807 (by decide)) (by rw [fn93_op_c20 7 (by decide)]; rfl)
          exact runsTo_refl _
      have hTail : ∃ c, RunsTo c
          { ops := m2v2FnOps_93, ip := 808, codeSep := cs,
            stack := encodeScriptNum (pack17 acc1) :: encodeScriptNum (pack17 gPow) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + nB)) :: fStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_93, ip := 821, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) ::
                     encodeScriptNum (pack17 acc1) :: encodeScriptNum (pack17 (EF3.mul gPow gam1)) ::
                     encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) ::
                     encodeScriptNum (Int.ofNat (11 + nB)) :: fStack,
            altStack := mults.extract (off + 1) 19 :: alt,
            controlStack := .loop 774 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply Exists.intro
        apply rt_swap hactL (ip93 808 (by decide)) (by rw [fn93_op_c20 8 (by decide)]; rfl)
        apply rt_smallInt 2 hactL (ip93 809 (by decide)) (by rw [fn93_op_c20 9 (by decide)]; rfl)
        apply rt_pick hcfg hactL (ip93 810 (by decide)) (by rw [fn93_op_c20 10 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
        apply rt_push .op0 ByteArray.empty hcfg hactL (ip93 811 (by decide)) (by rw [fn93_op_c20 11 (by decide)]; rfl) (by decide) (by decide)
        apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hactL (ip93 812 (by decide)) (by rw [fn93_op_c20 12 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
          ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 gPow, pack17 gam1, _, by decide, by decide, by decide,
           by simpa only [Nat.one_mul] using pack17_packedBound gPow hgC, by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
        rw [unpack17_pack17 gPow hgC, unpack17_pack17 gam1 hGam1Can]
        apply rt_swap hactL (ip93 813 (by decide)) (by rw [fn93_op_c20 13 (by decide)]; rfl)
        apply rt_fromAlt hactL (ip93 814 (by decide)) (by rw [fn93_op_c20 14 (by decide)]; rfl)
        apply rt_dup hactL (ip93 815 (by decide)) (by rw [fn93_op_c20 15 (by decide)]; rfl)
        apply rt_size hactL (ip93 816 (by decide)) (by rw [fn93_op_c20 16 (by decide)]; rfl)
        have hMSz : (mults.extract (off + 1) 19).data.size = m := by
          change (mults.extract (off + 1) 19).size = m
          rw [ba_size_extract _ (off + 1) 19 (by omega), hMultsSz]; omega
        rw [hMSz]
        apply rt_nip hactL (ip93 817 (by decide)) (by rw [fn93_op_c20 17 (by decide)]; rfl)
        apply rt_not hcfg hactL (ip93 818 (by decide)) (by rw [fn93_op_c20 18 (by decide)]; rfl) (fitsNum_small m (by omega))
        apply rt_swap hactL (ip93 819 (by decide)) (by rw [fn93_op_c20 19 (by decide)]; rfl)
        apply rt_toAlt hactL (ip93 820 (by decide)) (by rw [fn93_op_c20 20 (by decide)]; rfl)
        exact runsTo_refl _
      obtain ⟨c1, h1⟩ := hHead; obtain ⟨c2, h2⟩ := hBranch; obtain ⟨c3, h3⟩ := hTail
      have hStep := runsTo_trans (runsTo_trans h1 h2) h3
      cases m with
      | zero =>
        rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
            show off + 1 = 19 by omega, t0_ba_extract_zero] at hStep
        apply Exists.intro; apply runsTo_trans hStep
        apply t0_rt_until_exit hact (ip93 821 (by decide)) (by rw [fn93_op_c20 21 (by decide)]; rfl) toBool_one_true
        exact runsTo_refl _
      | succ m' =>
        have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
        rw [hne] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
        have hAcc1C : acc1.canonical := by
          dsimp [acc1]; split
          · exact t0_ef3_add_canon _ _
          · exact haC
        obtain ⟨c4, h4⟩ := ih (off + 1) (EF3.mul gPow gam1) acc1 (by omega) (by omega) (t0_ef3_mul_canon _ _) hAcc1C
        have hAccEq : m2v2T0BGamAccum mults 11 (11 + nB) gam1 fsE (off + 1) (m' + 1) (EF3.mul gPow gam1) acc1 =
            m2v2T0BGamAccum mults 11 (11 + nB) gam1 fsE off (m' + 2) gPow acc := rfl
        rw [hAccEq] at h4
        apply Exists.intro; apply runsTo_trans hStep
        apply t0_rt_until_cont hact (ip93 821 (by decide)) (by rw [fn93_op_c20 21 (by decide)]; rfl)
          (htb := (by decide : toBool (encodeScriptNum 0) = false))
        exact h4
  -- 2) Drop nB loop (827..834)
  have hDropN : ∀ (k : Nat) (xs rest alt0 : List ByteArray),
      1 ≤ k → k ≤ 8 → xs.length = k →
      ∃ c, RunsTo c
        { ops := m2v2FnOps_93, ip := 828, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (xs ++ rest), altStack := alt0,
          controlStack := .loop 827 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_93, ip := 834, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: rest, altStack := alt0,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro xs rest alt0 _ hmLe hxsLen
      cases xs with
      | nil => simp at hxsLen
      | cons x xs' =>
        have hactL : executionIsActive (.loop 827 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hOne : ∃ c, RunsTo c
            { ops := m2v2FnOps_93, ip := 828, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (m + 1)) :: x :: (xs' ++ rest), altStack := alt0,
              controlStack := .loop 827 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_93, ip := 833, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat m == 0) = true then 1 else 0) :: encodeScriptNum (Int.ofNat m) :: (xs' ++ rest),
              altStack := alt0, controlStack := .loop 827 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply Exists.intro
          apply rt_swap hactL (ip93 828 (by decide)) (by rw [fn93_op_c20 28 (by decide)]; rfl)
          apply rt_drop hactL (ip93 829 (by decide)) (by rw [fn93_op_c20 29 (by decide)]; rfl)
          apply rt_1sub hcfg hactL (ip93 830 (by decide)) (by rw [fn93_op_c20 30 (by decide)]; rfl)
            (fitsNum_small (m + 1) (by omega)) (by rw [t0_ofNat_1sub]; exact fitsNum_small m (by omega))
          rw [t0_ofNat_1sub]
          apply rt_dup hactL (ip93 831 (by decide)) (by rw [fn93_op_c20 31 (by decide)]; rfl)
          apply rt_not hcfg hactL (ip93 832 (by decide)) (by rw [fn93_op_c20 32 (by decide)]; rfl) (fitsNum_small m (by omega))
          exact runsTo_refl _
        obtain ⟨c1, h1⟩ := hOne
        cases m with
        | zero =>
          cases xs' with
          | nil =>
            rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide] at h1
            apply Exists.intro; apply runsTo_trans h1
            apply t0_rt_until_exit hact (ip93 833 (by decide)) (by rw [fn93_op_c20 33 (by decide)]; rfl) toBool_one_true
            exact runsTo_refl _
          | cons _ _ => simp at hxsLen
        | succ m' =>
          have hne : (Int.ofNat (m' + 1) == 0) = false := beq_false_of_ne (by simp; omega)
          rw [hne] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨c2, h2⟩ := ih xs' rest alt0 (by omega) (by omega) (by simp at hxsLen; omega)
          apply Exists.intro; apply runsTo_trans h1
          apply t0_rt_until_cont hact (ip93 833 (by decide)) (by rw [fn93_op_c20 33 (by decide)]; rfl)
            (htb := (by decide : toBool (encodeScriptNum 0) = false))
          exact h2
  -- Stitch Phase 3 together!
  have hPickNB : fStack[nB]? = some (encodeScriptNum (Int.ofNat nB)) := by
    simp only [fStack]; rw [List.getElem?_append_right (by omega), hFsSLen]; simp [tail4]
  have hPickSh : (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack)[nB + 4]? = some shared := by
    have hsub : (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack)[nB + 4]? = fStack[nB + 2]? := rfl
    rw [hsub]; simp only [fStack]; rw [List.getElem?_append_right (by omega), hFsSLen]; simp [tail4]
  have hPickMults : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack)[nB + 4]? = some mults := by
    have hsub : (encodeScriptNum (pack17 gam1) :: encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack)[nB + 4]? = fStack[nB + 1]? := rfl
    rw [hsub]; simp only [fStack]; rw [List.getElem?_append_right (by omega), hFsSLen]; simp [tail4]
  have hZeroPk : ByteArray.empty = encodeScriptNum (pack17 EF3.zero) := rfl
  let sumS := m2v2T0BGamAccum mults 11 (11 + nB) gam1 fsE 0 19 (EF3.mul gam1 gam1) EF3.zero
  have hSumSC : sumS.canonical := t0_gam1_accumB_canon mults 11 (11 + nB) gam1 fsE 0 19 (EF3.mul gam1 gam1) EF3.zero t0_ef3_zero_canon
  have ⟨hScaleFits, hScalePb, hScaleUnp⟩ := t0_scale_inv64_spec sumS hSumSC
  obtain ⟨cg, hg⟩ := hGamLoop 19 0 (EF3.mul gam1 gam1) EF3.zero (by decide) rfl (t0_ef3_mul_canon _ _) t0_ef3_zero_canon
  rw [show mults.extract 0 19 = mults by rw [← hMultsSz, t0_ba_extract_full]] at hg
  obtain ⟨cd, hd⟩ := hDropN nB fs tail4 (encodeScriptNum (pack17 sumS) :: alt) hnBLo hnBHi hFsSLen
  apply Exists.intro
  apply rt_depth hact (ip93 750 (by decide)) (by rw [fn93_op_c18 30 (by decide)]; rfl)
  rw [hFLen]
  apply rt_smallInt 4 hact (ip93 751 (by decide)) (by rw [fn93_op_c18 31 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 752 (by decide)) (by rw [fn93_op_c18 32 (by decide)]; rfl)
    (fitsNum_small (nB + 4) (by omega)) (fitsNum_small 4 (by decide))
    (by rw [t0_ofNat_sub (by omega), show nB + 4 - 4 = nB by omega]; exact fitsNum_small nB (by omega))
  rw [t0_ofNat_sub (by omega), show nB + 4 - 4 = nB by omega]
  apply rt_pick hcfg hact (ip93 753 (by decide)) (by rw [fn93_op_c18 33 (by decide)]; rfl) (fitsNum_small nB (by omega)) hPickNB
  apply rt_smallInt 11 hact (ip93 754 (by decide)) (by rw [fn93_op_c18 34 (by decide)]; rfl)
  apply rt_depth hact (ip93 755 (by decide)) (by rw [fn93_op_c18 35 (by decide)]; rfl)
  rw [show (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack).length = nB + 6 by simp [hFLen]]
  apply rt_smallInt 2 hact (ip93 756 (by decide)) (by rw [fn93_op_c18 36 (by decide)]; rfl)
  apply rt_push (.direct 1) _ hcfg hact (ip93 757 (by decide)) (by rw [fn93_op_c18 37 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn9_LOAD_SHARED_960_PK hact (ip93 758 (by decide)) (by rw [fn93_op_c18 38 (by decide)]; rfl) hlk9D decode_m2v2FnBody_9
    ⟨hcfg, htbl, rfl, rfl, rfl, nB + 6, 2, shared, encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack,
     by omega, by omega, by simp [hFLen]; omega, by rw [show nB + 6 - 2 = nB + 4 by omega]; exact hPickSh,
     by omega, hGam1Can, rfl, rfl⟩
  rw [show (encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat nB) :: fStack).length + 1 = nB + 7 by simp [hFLen]]
  apply rt_smallInt 3 hact (ip93 759 (by decide)) (by rw [fn93_op_c18 39 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 760 (by decide)) (by rw [fn93_op_c19 0 (by decide)]; rfl)
    (fitsNum_small (nB + 7) (by omega)) (fitsNum_small 3 (by decide))
    (by rw [t0_ofNat_sub (by omega), show nB + 7 - 3 = nB + 4 by omega]; exact fitsNum_small (nB + 4) (by omega))
  rw [t0_ofNat_sub (by omega), show nB + 7 - 3 = nB + 4 by omega]
  apply rt_pick hcfg hact (ip93 761 (by decide)) (by rw [fn93_op_c19 1 (by decide)]; rfl) (fitsNum_small (nB + 4) (by omega)) hPickMults
  apply rt_toAlt hact (ip93 762 (by decide)) (by rw [fn93_op_c19 2 (by decide)]; rfl)
  apply rt_rot hact (ip93 763 (by decide)) (by rw [fn93_op_c19 3 (by decide)]; rfl)
  apply rt_smallInt 2 hact (ip93 764 (by decide)) (by rw [fn93_op_c19 4 (by decide)]; rfl)
  apply rt_pick hcfg hact (ip93 765 (by decide)) (by rw [fn93_op_c19 5 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
  apply rt_add hcfg hact (ip93 766 (by decide)) (by rw [fn93_op_c19 6 (by decide)]; rfl)
    (fitsNum_small nB (by omega)) (fitsNum_small 11 (by decide))
    (by rw [t0_ofNat_add, show nB + 11 = 11 + nB by omega]; exact fitsNum_small (11 + nB) (by omega))
  rw [t0_ofNat_add, show nB + 11 = 11 + nB by omega]
  apply rt_rot hact (ip93 767 (by decide)) (by rw [fn93_op_c19 7 (by decide)]; rfl)
  apply rt_rot hact (ip93 768 (by decide)) (by rw [fn93_op_c19 8 (by decide)]; rfl)
  apply rt_dup hact (ip93 769 (by decide)) (by rw [fn93_op_c19 9 (by decide)]; rfl)
  apply rt_dup hact (ip93 770 (by decide)) (by rw [fn93_op_c19 10 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 771 (by decide)) (by rw [fn93_op_c19 11 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (ip93 772 (by decide)) (by rw [fn93_op_c19 12 (by decide)]; rfl) hlk00 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 gam1, pack17 gam1, _, by decide, by decide, by decide,
     by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, by simpa only [Nat.one_mul] using pack17_packedBound gam1 hGam1Can, rfl, rfl⟩
  rw [unpack17_pack17 gam1 hGam1Can]
  apply rt_push .op0 ByteArray.empty hcfg hact (ip93 773 (by decide)) (by rw [fn93_op_c19 13 (by decide)]; rfl) (by decide) (by decide)
  rw [hZeroPk]
  apply t0_rt_begin hact (ip93 774 (by decide)) (by rw [fn93_op_c19 14 (by decide)]; rfl)
  apply runsTo_trans hg
  apply rt_fromAlt hact (ip93 822 (by decide)) (by rw [fn93_op_c20 22 (by decide)]; rfl)
  apply rt_drop hact (ip93 823 (by decide)) (by rw [fn93_op_c20 23 (by decide)]; rfl)
  apply rt_toAlt hact (ip93 824 (by decide)) (by rw [fn93_op_c20 24 (by decide)]; rfl)
  apply rt_2drop hact (ip93 825 (by decide)) (by rw [fn93_op_c20 25 (by decide)]; rfl)
  apply rt_sub hcfg hact (ip93 826 (by decide)) (by rw [fn93_op_c20 26 (by decide)]; rfl)
    (fitsNum_small (11 + nB) (by omega)) (fitsNum_small 11 (by decide))
    (by rw [t0_ofNat_sub (by omega), show 11 + nB - 11 = nB by omega]; exact fitsNum_small nB (by omega))
  rw [t0_ofNat_sub (by omega), show 11 + nB - 11 = nB by omega]
  apply t0_rt_begin hact (ip93 827 (by decide)) (by rw [fn93_op_c20 27 (by decide)]; rfl)
  apply runsTo_trans hd
  apply rt_drop hact (ip93 834 (by decide)) (by rw [fn93_op_c20 34 (by decide)]; rfl)
  apply rt_fromAlt hact (ip93 835 (by decide)) (by rw [fn93_op_c20 35 (by decide)]; rfl)
  apply rt_push (.direct 9) _ hcfg hact (ip93 836 (by decide)) (by rw [fn93_op_c20 36 (by decide)]; rfl) (by decide) (by decide)
  rw [t0_enc_inv64]
  apply rt_mul hcfg hact (ip93 837 (by decide)) (by rw [fn93_op_c20 37 (by decide)]; rfl)
    (t0_pack17_fits sumS hSumSC) (t0_fitsNum_canon ⟨by decide, by unfold M2V2_INV_64 P pGoldilocks; decide⟩) hScaleFits
  apply rt_smallInt 1 hact (ip93 838 (by decide)) (by rw [fn93_op_c20 38 (by decide)]; rfl)
  rw [t0_enc_small1]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (ip93 839 (by decide)) (by rw [fn93_op_c20 39 (by decide)]; rfl) hlk01 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, hScalePb, rfl, rfl⟩
  rw [hScaleUnp]
  apply rt_smallInt 5 hact (ip93 840 (by decide)) (by rw [fn93_op_c21 0 (by decide)]; rfl)
  rw [t0_enc_small5]
  apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (ip93 841 (by decide)) (by rw [fn93_op_c21 1 (by decide)]; rfl) hlk05 decode_m2v2FnBody_51
    ⟨hcfg, rfl, rfl, rfl, EF3.scale sumS M2V2_INV_64, _, t0_ef3_scale_canon _ _, rfl, rfl⟩
  apply rt_smallInt 4 hact (ip93 842 (by decide)) (by rw [fn93_op_c21 2 (by decide)]; rfl)
  apply rt_roll hcfg hact (ip93 843 (by decide)) (by rw [fn93_op_c21 3 (by decide)]; rfl) (fitsNum_small 4 (by decide)) rfl
  apply rt_eqVerify hact (ip93 844 (by decide)) (by rw [fn93_op_c21 4 (by decide)]; rfl) hSumSEq
  apply rt_2drop hact (ip93 845 (by decide)) (by rw [fn93_op_c21 5 (by decide)]; rfl)
  apply rt_drop hact (ip93 846 (by decide)) (by rw [fn93_op_c21 6 (by decide)]; rfl)
  apply rt_depth hact (ip93 847 (by decide)) (by rw [fn93_op_c21 7 (by decide)]; rfl)
  apply rt_not hcfg hact (ip93 848 (by decide)) (by rw [fn93_op_c21 8 (by decide)]; rfl) (fitsNum_small 0 (by decide))
  apply rt_verify hact (ip93 849 (by decide)) (by rw [fn93_op_c21 9 (by decide)]; rfl)
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide]; exact toBool_one_true)
  apply rt_smallInt 1 hact (ip93 850 (by decide)) (by rw [fn93_op_c21 10 (by decide)]; rfl)
  rw [t0_enc_small1]; exact runsTo_refl _

/-! ## Section 3: Chunked Inactive Branch Skips & Unified `cert_m2v2_fn93_ROLE_T0` -/

private theorem fn93_skip_651_658 : t0SkipCtrlRun m2v2FnOps_93 651 8 [] = some [] := by
  have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c16 640 11 8 [] (by rw [m2v2Fn_93__sz_c16]; decide)
    (fun j hj => ⟨ip93 (640 + j) (by rw [m2v2Fn_93__sz_c16] at hj; omega), fn93_op_c16 j (by rw [m2v2Fn_93__sz_c16] at hj; exact hj)⟩)
  rw [hc]; rfl

private theorem fn93_skip_660_850 : t0SkipCtrlRun m2v2FnOps_93 660 191 [] = some [] := by
  have h16 : t0SkipCtrlRun m2v2FnOps_93 660 20 [] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c16 640 20 20 [] (by rw [m2v2Fn_93__sz_c16]; decide)
      (fun j hj => ⟨ip93 (640 + j) (by rw [m2v2Fn_93__sz_c16] at hj; omega), fn93_op_c16 j (by rw [m2v2Fn_93__sz_c16] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h17 : t0SkipCtrlRun m2v2FnOps_93 680 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c17 680 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c17]; decide)
      (fun j hj => ⟨ip93 (680 + j) (by rw [m2v2Fn_93__sz_c17] at hj; omega), fn93_op_c17 j (by rw [m2v2Fn_93__sz_c17] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h18 : t0SkipCtrlRun m2v2FnOps_93 720 40 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c18 720 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c18]; decide)
      (fun j hj => ⟨ip93 (720 + j) (by rw [m2v2Fn_93__sz_c18] at hj; omega), fn93_op_c18 j (by rw [m2v2Fn_93__sz_c18] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h19 : t0SkipCtrlRun m2v2FnOps_93 760 40 [] = some [.cond false, .loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c19 760 0 40 [] (by rw [m2v2Fn_93__sz_c19]; decide)
      (fun j hj => ⟨ip93 (760 + j) (by rw [m2v2Fn_93__sz_c19] at hj; omega), fn93_op_c19 j (by rw [m2v2Fn_93__sz_c19] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h20 : t0SkipCtrlRun m2v2FnOps_93 800 40 [.cond false, .loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c20 800 0 40 [.cond false, .loop 0 true] (by rw [m2v2Fn_93__sz_c20]; decide)
      (fun j hj => ⟨ip93 (800 + j) (by rw [m2v2Fn_93__sz_c20] at hj; omega), fn93_op_c20 j (by rw [m2v2Fn_93__sz_c20] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h21 : t0SkipCtrlRun m2v2FnOps_93 840 11 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c21 840 0 11 [] (by rw [m2v2Fn_93__sz_c21]; decide)
      (fun j hj => ⟨ip93 (840 + j) (by rw [m2v2Fn_93__sz_c21] at hj; omega), fn93_op_c21 j (by rw [m2v2Fn_93__sz_c21] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 660 20 171 _ _ _ h16
    (t0SkipCtrlRun_add _ 680 40 131 _ _ _ h17
    (t0SkipCtrlRun_add _ 720 40 91 _ _ _ h18
    (t0SkipCtrlRun_add _ 760 40 51 _ _ _ h19
    (t0SkipCtrlRun_add _ 800 40 11 _ _ _ h20 h21))))

private theorem fn93_skip_4_413 : t0SkipCtrlRun m2v2FnOps_93 4 410 [] = some [] := by
  have h0 : t0SkipCtrlRun m2v2FnOps_93 4 36 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c0 0 4 36 [] (by rw [m2v2Fn_93__sz_c0]; decide)
      (fun j hj => ⟨ip93 (0 + j) (by rw [m2v2Fn_93__sz_c0] at hj; omega), by simpa only [Nat.zero_add] using fn93_op_c0 j (by rw [m2v2Fn_93__sz_c0] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h1 : t0SkipCtrlRun m2v2FnOps_93 40 40 [] = some [.cond false] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c1 40 0 40 [] (by rw [m2v2Fn_93__sz_c1]; decide)
      (fun j hj => ⟨ip93 (40 + j) (by rw [m2v2Fn_93__sz_c1] at hj; omega), fn93_op_c1 j (by rw [m2v2Fn_93__sz_c1] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h2 : t0SkipCtrlRun m2v2FnOps_93 80 40 [.cond false] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c2 80 0 40 [.cond false] (by rw [m2v2Fn_93__sz_c2]; decide)
      (fun j hj => ⟨ip93 (80 + j) (by rw [m2v2Fn_93__sz_c2] at hj; omega), fn93_op_c2 j (by rw [m2v2Fn_93__sz_c2] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h3 : t0SkipCtrlRun m2v2FnOps_93 120 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c3 120 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c3]; decide)
      (fun j hj => ⟨ip93 (120 + j) (by rw [m2v2Fn_93__sz_c3] at hj; omega), fn93_op_c3 j (by rw [m2v2Fn_93__sz_c3] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h4 : t0SkipCtrlRun m2v2FnOps_93 160 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c4 160 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c4]; decide)
      (fun j hj => ⟨ip93 (160 + j) (by rw [m2v2Fn_93__sz_c4] at hj; omega), fn93_op_c4 j (by rw [m2v2Fn_93__sz_c4] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h5 : t0SkipCtrlRun m2v2FnOps_93 200 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c5 200 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c5]; decide)
      (fun j hj => ⟨ip93 (200 + j) (by rw [m2v2Fn_93__sz_c5] at hj; omega), fn93_op_c5 j (by rw [m2v2Fn_93__sz_c5] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h6 : t0SkipCtrlRun m2v2FnOps_93 240 40 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c6 240 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c6]; decide)
      (fun j hj => ⟨ip93 (240 + j) (by rw [m2v2Fn_93__sz_c6] at hj; omega), fn93_op_c6 j (by rw [m2v2Fn_93__sz_c6] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h7 : t0SkipCtrlRun m2v2FnOps_93 280 40 [] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c7 280 0 40 [] (by rw [m2v2Fn_93__sz_c7]; decide)
      (fun j hj => ⟨ip93 (280 + j) (by rw [m2v2Fn_93__sz_c7] at hj; omega), fn93_op_c7 j (by rw [m2v2Fn_93__sz_c7] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h8 : t0SkipCtrlRun m2v2FnOps_93 320 40 [.loop 0 true] = some [.loop 0 true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c8 320 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c8]; decide)
      (fun j hj => ⟨ip93 (320 + j) (by rw [m2v2Fn_93__sz_c8] at hj; omega), fn93_op_c8 j (by rw [m2v2Fn_93__sz_c8] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h9 : t0SkipCtrlRun m2v2FnOps_93 360 40 [.loop 0 true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c9 360 0 40 [.loop 0 true] (by rw [m2v2Fn_93__sz_c9]; decide)
      (fun j hj => ⟨ip93 (360 + j) (by rw [m2v2Fn_93__sz_c9] at hj; omega), fn93_op_c9 j (by rw [m2v2Fn_93__sz_c9] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h10 : t0SkipCtrlRun m2v2FnOps_93 400 14 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c10 400 0 14 [] (by rw [m2v2Fn_93__sz_c10]; decide)
      (fun j hj => ⟨ip93 (400 + j) (by rw [m2v2Fn_93__sz_c10] at hj; omega), fn93_op_c10 j (by rw [m2v2Fn_93__sz_c10] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 4 36 374 _ _ _ h0
    (t0SkipCtrlRun_add _ 40 40 334 _ _ _ h1
    (t0SkipCtrlRun_add _ 80 40 294 _ _ _ h2
    (t0SkipCtrlRun_add _ 120 40 254 _ _ _ h3
    (t0SkipCtrlRun_add _ 160 40 214 _ _ _ h4
    (t0SkipCtrlRun_add _ 200 40 174 _ _ _ h5
    (t0SkipCtrlRun_add _ 240 40 134 _ _ _ h6
    (t0SkipCtrlRun_add _ 280 40 94 _ _ _ h7
    (t0SkipCtrlRun_add _ 320 40 54 _ _ _ h8
    (t0SkipCtrlRun_add _ 360 40 14 _ _ _ h9 h10)))))))))

private theorem fn93_skip_415_851 : t0SkipCtrlRun m2v2FnOps_93 415 437 [] = some [] := by
  have h10 : t0SkipCtrlRun m2v2FnOps_93 415 25 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c10 400 15 25 [] (by rw [m2v2Fn_93__sz_c10]; decide)
      (fun j hj => ⟨ip93 (400 + j) (by rw [m2v2Fn_93__sz_c10] at hj; omega), fn93_op_c10 j (by rw [m2v2Fn_93__sz_c10] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h11 : t0SkipCtrlRun m2v2FnOps_93 440 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c11 440 0 40 [] (by rw [m2v2Fn_93__sz_c11]; decide)
      (fun j hj => ⟨ip93 (440 + j) (by rw [m2v2Fn_93__sz_c11] at hj; omega), fn93_op_c11 j (by rw [m2v2Fn_93__sz_c11] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h12 : t0SkipCtrlRun m2v2FnOps_93 480 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c12 480 0 40 [] (by rw [m2v2Fn_93__sz_c12]; decide)
      (fun j hj => ⟨ip93 (480 + j) (by rw [m2v2Fn_93__sz_c12] at hj; omega), fn93_op_c12 j (by rw [m2v2Fn_93__sz_c12] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h13 : t0SkipCtrlRun m2v2FnOps_93 520 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c13 520 0 40 [] (by rw [m2v2Fn_93__sz_c13]; decide)
      (fun j hj => ⟨ip93 (520 + j) (by rw [m2v2Fn_93__sz_c13] at hj; omega), fn93_op_c13 j (by rw [m2v2Fn_93__sz_c13] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h14 : t0SkipCtrlRun m2v2FnOps_93 560 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c14 560 0 40 [] (by rw [m2v2Fn_93__sz_c14]; decide)
      (fun j hj => ⟨ip93 (560 + j) (by rw [m2v2Fn_93__sz_c14] at hj; omega), fn93_op_c14 j (by rw [m2v2Fn_93__sz_c14] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h15 : t0SkipCtrlRun m2v2FnOps_93 600 40 [] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c15 600 0 40 [] (by rw [m2v2Fn_93__sz_c15]; decide)
      (fun j hj => ⟨ip93 (600 + j) (by rw [m2v2Fn_93__sz_c15] at hj; omega), fn93_op_c15 j (by rw [m2v2Fn_93__sz_c15] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h16 : t0SkipCtrlRun m2v2FnOps_93 640 40 [] = some [.loop 0 true, .cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c16 640 0 40 [] (by rw [m2v2Fn_93__sz_c16]; decide)
      (fun j hj => ⟨ip93 (640 + j) (by rw [m2v2Fn_93__sz_c16] at hj; omega), fn93_op_c16 j (by rw [m2v2Fn_93__sz_c16] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h17 : t0SkipCtrlRun m2v2FnOps_93 680 40 [.loop 0 true, .cond true] = some [.loop 0 true, .cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c17 680 0 40 [.loop 0 true, .cond true] (by rw [m2v2Fn_93__sz_c17]; decide)
      (fun j hj => ⟨ip93 (680 + j) (by rw [m2v2Fn_93__sz_c17] at hj; omega), fn93_op_c17 j (by rw [m2v2Fn_93__sz_c17] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h18 : t0SkipCtrlRun m2v2FnOps_93 720 40 [.loop 0 true, .cond true] = some [.cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c18 720 0 40 [.loop 0 true, .cond true] (by rw [m2v2Fn_93__sz_c18]; decide)
      (fun j hj => ⟨ip93 (720 + j) (by rw [m2v2Fn_93__sz_c18] at hj; omega), fn93_op_c18 j (by rw [m2v2Fn_93__sz_c18] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h19 : t0SkipCtrlRun m2v2FnOps_93 760 40 [.cond true] = some [.cond false, .loop 0 true, .cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c19 760 0 40 [.cond true] (by rw [m2v2Fn_93__sz_c19]; decide)
      (fun j hj => ⟨ip93 (760 + j) (by rw [m2v2Fn_93__sz_c19] at hj; omega), fn93_op_c19 j (by rw [m2v2Fn_93__sz_c19] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h20 : t0SkipCtrlRun m2v2FnOps_93 800 40 [.cond false, .loop 0 true, .cond true] = some [.cond true] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c20 800 0 40 [.cond false, .loop 0 true, .cond true] (by rw [m2v2Fn_93__sz_c20]; decide)
      (fun j hj => ⟨ip93 (800 + j) (by rw [m2v2Fn_93__sz_c20] at hj; omega), fn93_op_c20 j (by rw [m2v2Fn_93__sz_c20] at hj; exact hj)⟩)
    rw [hc]; rfl
  have h21 : t0SkipCtrlRun m2v2FnOps_93 840 12 [.cond true] = some [] := by
    have hc := t0SkipCtrlRun_chunk m2v2FnOps_93 m2v2Fn_93__c21 840 0 12 [.cond true] (by rw [m2v2Fn_93__sz_c21]; decide)
      (fun j hj => ⟨ip93 (840 + j) (by rw [m2v2Fn_93__sz_c21] at hj; omega), fn93_op_c21 j (by rw [m2v2Fn_93__sz_c21] at hj; exact hj)⟩)
    rw [hc]; rfl
  exact t0SkipCtrlRun_add _ 415 25 412 _ _ _ h10
    (t0SkipCtrlRun_add _ 440 40 372 _ _ _ h11
    (t0SkipCtrlRun_add _ 480 40 332 _ _ _ h12
    (t0SkipCtrlRun_add _ 520 40 292 _ _ _ h13
    (t0SkipCtrlRun_add _ 560 40 252 _ _ _ h14
    (t0SkipCtrlRun_add _ 600 40 212 _ _ _ h15
    (t0SkipCtrlRun_add _ 640 40 172 _ _ _ h16
    (t0SkipCtrlRun_add _ 680 40 132 _ _ _ h17
    (t0SkipCtrlRun_add _ 720 40 92 _ _ _ h18
    (t0SkipCtrlRun_add _ 760 40 52 _ _ _ h19
    (t0SkipCtrlRun_add _ 800 40 12 _ _ _ h20 h21))))))))))

set_option maxRecDepth 4000 in
/-- **Complete IN 5 (`T0-B+MK0`, `ip = 415..852`) Certification:**
    composes Phases 1A, 1B, and either the `nB = 0` zero-sum check or Phases 2 & 3 (`1 ≤ nB ≤ 8`). -/
theorem fn93_branch_T0B (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (mk0Shard0 sCount2 leavesB sumSBB : ByteArray) (alt : List ByteArray)
    (hValid : WhirM2V2RoleT0BValid tx mk0Shard0 sCount2 leavesB sumSBB) :
    ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 415, codeSep := cs,
        stack := [mk0Shard0, sCount2, leavesB, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 852, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rcases hValid with ⟨hSh0Sz, hScSz, hLvSz, hSumSz, inp0, inp1, inp2, inp4, inp6, m0,
    hIn0, hIn0Lo, hIn0Hi, hIn0Pref, hIn4, hIn4Lo, hIn4Hi, hIn4Pref0, hIn4Pref,
    hIn1, hIn1Lo, hIn1Hi, hIn1Pref, hIn6, hIn6Lo, hIn6Hi, hIn6Pref, hIn2, hIn2Lo, hIn2Hi, hIn2Pref,
    hTotLe, hRem5Zero, hPad0, hPad1, hPad2, hPad3, hPad4,
    hm0Lo, hm0Hi, hm0Dec, hm0Pad, hLvPad, hQLt, hMerkle, hNB0, hNBPos⟩
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let q0Blob := shared.extract 985 (985 + 4 * m0)
  let mults := shared.extract 1061 1080
  let nA := min m0 11
  let nB := m0 - nA
  let leavesAct := leavesB.extract 0 (528 * nB)
  let qB := q0Blob.extract (4 * nA) (4 * m0)
  let tot := decodeNatLE sCount2.data.toList * 32
  let t0 := min tot 4640
  let rem1 := tot - t0
  let t1 := min rem1 3712
  let rem2 := rem1 - t1
  let t2 := min rem2 736
  let rem3 := rem2 - t2
  let t3 := min rem3 2016
  let rem4 := rem3 - t3
  let t4 := min rem4 256
  have hSharedSz : shared.size = 1151 := by rw [ba_size_extract _ 8122 9273 (by omega)]; omega
  have hMultsSz : mults.size = 19 := by rw [ba_size_extract _ 1061 1080 (by omega), hSharedSz]; omega
  have hQ0Sz : q0Blob.size = 4 * m0 := by rw [ba_size_extract _ 985 (985 + 4 * m0) (by omega), hSharedSz]; omega
  have hQBSz : qB.size = 4 * nB := by rw [ba_size_extract _ (4 * nA) (4 * m0) (by omega), hQ0Sz]; omega
  have hLvActSz : leavesAct.size = 528 * nB := by rw [ba_size_extract _ 0 (528 * nB) (Nat.zero_le _), hLvSz]; omega
  have hShSz : ∀ b ∈ [(inp2.unlockingBytecode.extract 8607 8863).extract 0 t4,
                      (inp6.unlockingBytecode.extract 7878 9894).extract 0 t3,
                      (inp1.unlockingBytecode.extract 8935 9671).extract 0 t2,
                      (inp4.unlockingBytecode.extract 6217 9929).extract 0 t1,
                      mk0Shard0.extract 0 t0], b.size ≤ 10000 ∧ b.size % 32 = 0 := by
    have hMod : ∀ a c : Nat, a % 32 = 0 → c % 32 = 0 → (min a c) % 32 = 0 ∧ (a - min a c) % 32 = 0 := fun a c ha hc => by
      by_cases h : a ≤ c
      · rw [Nat.min_eq_left h]; exact ⟨ha, by simp⟩
      · rw [Nat.min_eq_right (by omega)]; exact ⟨hc, by omega⟩
    have ht0 := hMod tot 4640 (by dsimp [tot]; omega) (by decide)
    have ht1 := hMod rem1 3712 ht0.2 (by decide)
    have ht2 := hMod rem2 736 ht1.2 (by decide)
    have ht3 := hMod rem3 2016 ht2.2 (by decide)
    have ht4 := hMod rem4 256 ht3.2 (by decide)
    have hSzClip : ∀ (u : ByteArray) (lo hi t cap : Nat), lo ≤ hi → hi ≤ u.size → hi - lo = cap → t ≤ cap →
        ((u.extract lo hi).extract 0 t).size = t := fun u lo hi t cap hlo hle hdiff ht => by
      rw [ba_size_extract _ 0 t (Nat.zero_le _), ba_size_extract _ lo hi hlo]; omega
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [hSzClip inp2.unlockingBytecode 8607 8863 t4 256 (by decide) hIn2Lo (by omega) (Nat.min_le_right _ _)]
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by decide), ht4.1⟩
    · rw [hSzClip inp6.unlockingBytecode 7878 9894 t3 2016 (by decide) hIn6Lo (by omega) (Nat.min_le_right _ _)]
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by decide), ht3.1⟩
    · rw [hSzClip inp1.unlockingBytecode 8935 9671 t2 736 (by decide) hIn1Lo (by omega) (Nat.min_le_right _ _)]
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by decide), ht2.1⟩
    · rw [hSzClip inp4.unlockingBytecode 6217 9929 t1 3712 (by decide) hIn4Lo (by omega) (Nat.min_le_right _ _)]
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by decide), ht1.1⟩
    · have hs0 : (mk0Shard0.extract 0 t0).size = t0 := by
        rw [ba_size_extract _ 0 t0 (Nat.zero_le _), hSh0Sz]; exact Nat.min_eq_left (Nat.min_le_right _ _)
      rw [hs0]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by decide), ht0.1⟩
  obtain ⟨c1a, h1a⟩ := fn93_t0b_phase1a tx idx cfg fn hcfg htbl cs ctrl hact inp0 inp1 inp2 inp4 inp6
    mk0Shard0 sCount2 leavesB sumSBB alt hSh0Sz hScSz hLvSz hSumSz
    hIn0 ⟨hIn0Lo, hIn0Hi⟩ hIn0Pref hIn4 ⟨hIn4Lo, hIn4Hi⟩ hIn4Pref hIn1 ⟨hIn1Lo, hIn1Hi⟩ hIn1Pref
    hIn6 ⟨hIn6Lo, hIn6Hi⟩ hIn6Pref hIn2 ⟨hIn2Lo, hIn2Hi⟩ hIn2Pref
    hTotLe hRem5Zero hPad0 hPad1 hPad2 hPad3 hPad4
  obtain ⟨c1b, h1b⟩ := fn93_t0b_phase1b tx idx cfg fn hcfg htbl cs ctrl hact inp4 m0 shared leavesB sumSBB
    (mk0Shard0.extract 0 t0) ((inp4.unlockingBytecode.extract 6217 9929).extract 0 t1)
    ((inp1.unlockingBytecode.extract 8935 9671).extract 0 t2) ((inp6.unlockingBytecode.extract 7878 9894).extract 0 t3)
    ((inp2.unlockingBytecode.extract 8607 8863).extract 0 t4) alt
    hSharedSz hLvSz hIn4 ⟨by omega, hIn4Hi⟩ hIn4Pref0 hm0Lo hm0Hi hm0Dec hm0Pad hLvPad hShSz hQLt hMerkle
  have hTail : ∃ c, RunsTo c
      { ops := m2v2FnOps_93, ip := 647, codeSep := cs,
        stack := [leavesAct, qB, encodeScriptNum (Int.ofNat nB), mults, shared, sumSBB],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := 852, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    by_cases hnb : nB = 0
    · have hSumEq := hNB0 hnb
      apply Exists.intro
      apply rt_smallInt 2 hact (ip93 647 (by decide)) (by rw [fn93_op_c16 7 (by decide)]; rfl)
      apply rt_pick hcfg hact (ip93 648 (by decide)) (by rw [fn93_op_c16 8 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      rw [hnb]
      apply rt_not hcfg hact (ip93 649 (by decide)) (by rw [fn93_op_c16 9 (by decide)]; rfl) (fitsNum_small 0 (by decide))
      apply t0_rt_if hact (ip93 650 (by decide)) (by rw [fn93_op_c16 10 (by decide)]; rfl)
      rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide, toBool_one_true]
      have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      apply rt_2drop hactT (ip93 651 (by decide)) (by rw [fn93_op_c16 11 (by decide)]; rfl)
      apply rt_2drop hactT (ip93 652 (by decide)) (by rw [fn93_op_c16 12 (by decide)]; rfl)
      apply rt_drop hactT (ip93 653 (by decide)) (by rw [fn93_op_c16 13 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hactT (ip93 654 (by decide)) (by rw [fn93_op_c16 14 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_0]
      apply rt_push (.direct 1) _ hcfg hactT (ip93 655 (by decide)) (by rw [fn93_op_c16 15 (by decide)]; rfl) (by decide) (by decide)
      rw [t0_enc_24]
      apply rt_num2bin hcfg hactT (ip93 656 (by decide)) (by rw [fn93_op_c16 16 (by decide)]; rfl)
        (fitsNum_small 24 (by decide)) (by decide) (fitsNum_small 0 (by decide)) (t0_num2bin_zero 24 (by decide))
      apply rt_eqVerify hactT (ip93 657 (by decide)) (by rw [fn93_op_c16 17 (by decide)]; rfl) hSumEq
      apply rt_smallInt 1 hactT (ip93 658 (by decide)) (by rw [fn93_op_c16 18 (by decide)]; rfl)
      apply t0_rt_else (ip93 659 (by decide)) (by rw [fn93_op_c16 19 (by decide)]; rfl)
      apply t0_rt_skip_inactive rfl fn93_skip_660_850
      apply t0_rt_endif (ip93 851 (by decide)) (by rw [fn93_op_c21 11 (by decide)]; rfl)
      exact runsTo_refl _
    · have hnbPos : 0 < nB := by omega
      rcases hNBPos hnbPos with ⟨hAlpCan, hGam1Can, hLeafCan, hSumSEq⟩
      have hQLtB : ∀ i < nB, readU32LE qB (4 * i) < 8388608 := by
        intro i hi
        have hEq : qB.extract (4 * i) (4 * i + 4) = q0Blob.extract (4 * (nA + i)) (4 * (nA + i) + 4) := by
          have h := ba_extract_extract q0Blob (4 * nA) (4 * m0) (4 * i) 4 (by omega) (by omega)
          rw [show 4 * nA + 4 * i = 4 * (nA + i) by omega] at h; exact h
        change decodeNatLE (qB.extract (4 * i) (4 * i + 4)).data.toList < 8388608
        rw [hEq]; exact hQLt (nA + i) (by omega)
      have hLeafEq : ∀ i < nB, leavesAct.extract (528 * i) (528 * i + 512) = leavesB.extract (528 * i) (528 * i + 512) := by
        intro i hi
        have h := ba_extract_extract leavesB 0 (528 * nB) (528 * i) 512 (Nat.zero_le _) (by omega)
        rw [Nat.zero_add] at h; exact h
      have hLeafCan' : ∀ i < nB, ∀ j < 64, FpCanon (readU64LE (leavesAct.extract (528 * i) (528 * i + 512)) (8 * j)) := by
        intro i hi; rw [hLeafEq i hi]; exact hLeafCan i hi
      let a0 := decodeEF3_24 (shared.extract 144 168)
      let a1 := decodeEF3_24 (shared.extract 168 192)
      let a2 := decodeEF3_24 (shared.extract 192 216)
      let a3 := decodeEF3_24 (shared.extract 216 240)
      let a4 := decodeEF3_24 (shared.extract 240 264)
      let a5 := decodeEF3_24 (shared.extract 264 288)
      let fsE := (List.range nB).map (fun i =>
        foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 (leavesB.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qB (4 * i))))
      have hFsCan : ∀ e ∈ fsE, e.canonical := by
        intro e he; simp only [fsE, List.mem_map] at he; rcases he with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
        rw [← unpack17_foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 (leavesB.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qB (4 * i)))
          (hAlpCan 2 (by decide)) (hAlpCan 3 (by decide)) (hAlpCan 4 (by decide)) (hAlpCan 5 (by decide))
          (by rw [ba_size_extract _ (528 * i) (528 * i + 512) (by omega), hLvSz]; omega) (hLeafCan i hi)]
        unfold unpack17; exact ⟨t0_fpCanon_mod _, t0_fpCanon_mod _, t0_fpCanon_mod _⟩
      have hactE : executionIsActive (.cond (!false) :: ctrl) = true := by simp [executionIsActive, hact]
      obtain ⟨c2, h2⟩ := fn93_t0b_phase2 tx idx cfg fn hcfg htbl cs (.cond (!false) :: ctrl) hactE
        nB leavesAct qB mults shared sumSBB alt hnbPos (by omega) hLvActSz hQBSz hSharedSz hQLtB hAlpCan hLeafCan'
      have hFsMap : (List.range nB).map (fun i => encodeScriptNum (pack17 (foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5
          (leavesAct.extract (528 * i) (528 * i + 512)) (m2v2T0Ybi (readU32LE qB (4 * i)))))) =
          fsE.map (fun e => encodeScriptNum (pack17 e)) := by
        simp only [fsE, List.map_map]; apply List.map_congr_left
        intro i hi; rw [List.mem_range] at hi; simp only [Function.comp, hLeafEq i hi]
      rw [hFsMap] at h2
      obtain ⟨c3, h3⟩ := fn93_t0b_phase3 tx idx cfg fn hcfg htbl cs (.cond (!false) :: ctrl) hactE
        nB mults shared sumSBB fsE alt hnbPos (by omega) (by simp [fsE]) hFsCan hMultsSz hSharedSz hGam1Can hSumSEq
      apply Exists.intro
      apply rt_smallInt 2 hact (ip93 647 (by decide)) (by rw [fn93_op_c16 7 (by decide)]; rfl)
      apply rt_pick hcfg hact (ip93 648 (by decide)) (by rw [fn93_op_c16 8 (by decide)]; rfl) (fitsNum_small 2 (by decide)) rfl
      apply rt_not hcfg hact (ip93 649 (by decide)) (by rw [fn93_op_c16 9 (by decide)]; rfl) (fitsNum_small nB (by omega))
      have hne0 : (Int.ofNat nB == 0) = false := beq_false_of_ne (by simp; omega)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply t0_rt_if hact (ip93 650 (by decide)) (by rw [fn93_op_c16 10 (by decide)]; rfl)
      rw [show toBool (encodeScriptNum 0) = false by decide]
      apply t0_rt_skip_inactive rfl fn93_skip_651_658
      apply t0_rt_else (ip93 659 (by decide)) (by rw [fn93_op_c16 19 (by decide)]; rfl)
      apply runsTo_trans h2
      apply runsTo_trans h3
      apply t0_rt_endif (ip93 851 (by decide)) (by rw [fn93_op_c21 11 (by decide)]; rfl)
      exact runsTo_refl _
  obtain ⟨ct, ht⟩ := hTail
  exact ⟨c1a + c1b + ct, runsTo_trans (runsTo_trans h1a h1b) ht⟩

/-- **Unified Separate-Specification Certification of `m2v2FnOps_93` (`id=0xdf`, `ROLE_T0`, 853 ops):**
    - On IN 4 (`idx = 4`, `T0-A`), verifies `WhirM2V2RoleT0AValid tx mk0Shard1 leavesA out4`
      and returns `[1]`.
    - On IN 5 (`idx = 5`, `T0-B+MK0`), verifies `WhirM2V2RoleT0BValid tx mk0Shard0 sCount2 leavesB sumSBB`
      and returns `[1]`. -/
theorem cert_m2v2_fn93_ROLE_T0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (sin alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Table fn) (hact : executionIsActive ctrl = true)
    (hCase :
      (idx = 4 ∧ ∃ mk0Shard1 leavesA out4,
          sin = [mk0Shard1, leavesA, out4] ∧ WhirM2V2RoleT0AValid tx mk0Shard1 leavesA out4) ∨
      (idx = 5 ∧ ∃ mk0Shard0 sCount2 leavesB sumSBB,
          sin = [mk0Shard0, sCount2, leavesB, sumSBB] ∧ WhirM2V2RoleT0BValid tx mk0Shard0 sCount2 leavesB sumSBB)) :
    ∃ cost, RunsTo cost
      { ops := m2v2FnOps_93, ip := 0, codeSep := cs, stack := sin, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_93, ip := m2v2FnOps_93.size, codeSep := cs,
        stack := [encodeScriptNum (Int.ofNat 1)], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  rw [m2v2FnOps_93_size]
  rcases hCase with ⟨rfl, mk0Shard1, leavesA, out4, rfl, hVal⟩ | ⟨rfl, mk0Shard0, sCount2, leavesB, sumSBB, rfl, hVal⟩
  · have hactT : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    obtain ⟨cA, hA⟩ := fn93_branch_T0A tx 4 cfg fn hcfg htbl cs (.cond true :: ctrl) hactT mk0Shard1 leavesA out4 alt hVal
    apply Exists.intro
    apply rt_inputIndex hact (ip93 0 (by decide)) (by rw [fn93_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (ip93 1 (by decide)) (by rw [fn93_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip93 2 (by decide)) (by rw [fn93_op_c0 2 (by decide)]; rfl)
      (fitsNum_small 4 (by decide)) (fitsNum_small 4 (by decide))
    apply t0_rt_if hact (ip93 3 (by decide)) (by rw [fn93_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide ((Int.ofNat 4) = Int.ofNat 4))) = true by decide]
    apply runsTo_trans hA
    apply t0_rt_else (ip93 414 (by decide)) (by rw [fn93_op_c10 14 (by decide)]; rfl)
    apply t0_rt_skip_inactive rfl fn93_skip_415_851
    apply t0_rt_endif (ip93 852 (by decide)) (by rw [fn93_op_c21 12 (by decide)]; rfl)
    exact runsTo_refl _
  · have hactE : executionIsActive (.cond (!false) :: ctrl) = true := by simp [executionIsActive, hact]
    obtain ⟨cB, hB⟩ := fn93_branch_T0B tx 5 cfg fn hcfg htbl cs (.cond (!false) :: ctrl) hactE mk0Shard0 sCount2 leavesB sumSBB alt hVal
    apply Exists.intro
    apply rt_inputIndex hact (ip93 0 (by decide)) (by rw [fn93_op_c0 0 (by decide)]; rfl)
    apply rt_smallInt 4 hact (ip93 1 (by decide)) (by rw [fn93_op_c0 1 (by decide)]; rfl)
    apply rt_numEq hcfg hact (ip93 2 (by decide)) (by rw [fn93_op_c0 2 (by decide)]; rfl)
      (fitsNum_small 5 (by decide)) (fitsNum_small 4 (by decide))
    apply t0_rt_if hact (ip93 3 (by decide)) (by rw [fn93_op_c0 3 (by decide)]; rfl)
    rw [show toBool (encodeBool (decide ((Int.ofNat 5) = Int.ofNat 4))) = false by decide]
    apply t0_rt_skip_inactive rfl fn93_skip_4_413
    apply t0_rt_else (ip93 414 (by decide)) (by rw [fn93_op_c10 14 (by decide)]; rfl)
    apply runsTo_trans hB
    apply t0_rt_endif (ip93 852 (by decide)) (by rw [fn93_op_c21 12 (by decide)]; rfl)
    exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
