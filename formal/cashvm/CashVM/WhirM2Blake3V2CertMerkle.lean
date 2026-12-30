import CashVM.HoareSound
import CashVM.WhirM2Blake3V2Spec
import CashVM.WhirM2Blake3V2CertBase
import CashVM.WhirD13V2CertWhirCore

/-!
# CashVM.WhirM2Blake3V2CertMerkle

Direct zero-`sorry` pure-kernel Lean 4 CashVM bytecode certification AND reverse-implication
soundness of shipped `m2v2FnBody_84` (`MERKLE_PRUNED_N`, `325 B`, `318 ops`, 6 loops, 16 ifs)
from `whir-m2-blake3-v2/code/blob1.hex`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.HoareSound
open CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec
open CashVM.WhirD13Cert hiding merkleHeapClimb
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Fast O(1) Opcode Chunk Accessors & Inactive-Skip Engine -/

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

private theorem runsTo_skip_inactive (st : VmState) (len : Nat)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hrun : skipCtrlRun st.ops st.ip len [] = some []) :
    RunsTo len st { st with ip := st.ip + len } :=
  runsTo_skip_inactive_ctrl st len [] [] st.controlStack he hinact rfl hrun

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


private theorem ops84_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c0[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_0 m2v2Fn_84__t0_0
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c0, m2v2Fn_84__sz_c1, m2v2Fn_84__sz_t0_1]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c0, m2v2Fn_84__sz_c1]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2Fn_84__sz_c0]; omega)]; rfl

private theorem ops84_c1 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[40 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c1[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_0 m2v2Fn_84__t0_0
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c0, m2v2Fn_84__sz_c1, m2v2Fn_84__sz_t0_1]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c0, m2v2Fn_84__sz_c1]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_c0]; omega)]
  simp only [m2v2Fn_84__sz_c0, Nat.add_sub_cancel_left]; rfl

private theorem ops84_c2 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[80 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c2[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_0 m2v2Fn_84__t0_1
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_t0_0, m2v2Fn_84__sz_c2, m2v2Fn_84__sz_c3]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t0_0]; omega)]
  simp only [m2v2Fn_84__sz_t0_0, Nat.add_sub_cancel_left]
  rw [Array.getElem_append_left (by rw [m2v2Fn_84__sz_c2]; omega)]; rfl

private theorem ops84_c3 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[120 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c3[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_0 m2v2Fn_84__t0_1
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_t0_0, m2v2Fn_84__sz_c2, m2v2Fn_84__sz_c3]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t0_0]; omega)]
  simp only [m2v2Fn_84__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_c2]; omega)]
  simp only [m2v2Fn_84__sz_c2, Nat.add_sub_cancel_left]; rfl

private theorem ops84_c4 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[160 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c4[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_1 m2v2Fn_84__t0_2
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t1_0]; omega)]
  simp only [m2v2Fn_84__sz_t1_0, Nat.add_sub_cancel_left]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c4, m2v2Fn_84__sz_c5]; omega)]
  rw [Array.getElem_append_left (by rw [m2v2Fn_84__sz_c4]; omega)]; rfl

private theorem ops84_c5 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[200 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c5[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_1 m2v2Fn_84__t0_2
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t1_0]; omega)]
  simp only [m2v2Fn_84__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  rw [Array.getElem_append_left (by simp only [Array.size_append, m2v2Fn_84__sz_c4, m2v2Fn_84__sz_c5]; omega)]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_c4]; omega)]
  simp only [m2v2Fn_84__sz_c4, Nat.add_sub_cancel_left]; rfl

private theorem ops84_c6 (i : Nat) (hi : i < 40) :
    m2v2FnOps_84[240 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c6[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_1 m2v2Fn_84__t0_3
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t1_0]; omega)]
  simp only [m2v2Fn_84__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t0_2]; omega)]
  simp only [m2v2Fn_84__sz_t0_2, Nat.add_sub_cancel_left]
  rw [Array.getElem_append_left (by rw [m2v2Fn_84__sz_c6]; omega)]; rfl

private theorem ops84_c7 (i : Nat) (hi : i < 38) :
    m2v2FnOps_84[280 + i]'(by rw [m2v2FnOps_84_size]; omega) = m2v2Fn_84__c7[i]'hi := by
  unfold m2v2FnOps_84 m2v2Fn_84__t1_1 m2v2Fn_84__t0_3
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t1_0]; omega)]
  simp only [m2v2Fn_84__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_t0_2]; omega)]
  simp only [m2v2Fn_84__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  rw [Array.getElem_append_right (by rw [m2v2Fn_84__sz_c6]; omega)]
  simp only [m2v2Fn_84__sz_c6, Nat.add_sub_cancel_left]; rfl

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
              change (match merkleClimbTo target height f cur1 s1 (idx0 / 2 ^ d) stop pend0 with | none => none | some (curF, sibsF, pendF, cRest) => some (curF, sibsF, pendF, (if d = 0 then 96 else 74 + 22 * d) + cRest)) = some (curR, sR, pendR, cR) at hr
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
            have hstep1 : (if d = 0 then (a ++ b, cur) else merkleHeapClimb d (a ++ b) (2 ^ d + idx % 2 ^ d) cur).1 = a1 ++ b := by
              have h := congrArg Prod.fst hstep; exact h
            have hstep2 : (if d = 0 then (a ++ b, cur) else merkleHeapClimb d (a ++ b) (2 ^ d + idx % 2 ^ d) cur).2 = cur1 := by
              have h := congrArg Prod.snd hstep; exact h
            change (if stop = topPendLvl then _ else _) = some _ at hres
            change ∃ aF, (if stop = topPendLvl then _ else _) = some _ ∧ _
            by_cases hm : stop = topPendLvl
            · simp only [hm, ↓reduceIte] at hres ⊢
              cases pend with
              | nil => cases hres
              | cons pe pend' =>
                rcases pe with ⟨pLvl, pHash⟩
                dsimp only [d, stop, topPendLvl] at hstep1 hstep2 hres ⊢
                rw [hstep1, hstep2] at hres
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
                  exact ⟨aF, by dsimp only [d, stop, topPendLvl] at haF ⊢; rw [haF],
                    hcatF, hcSzF, by rw [show a1.size = a.size - 32 * d from ha1Sz] at haFLe; omega, hpF⟩
            · simp only [hm, ↓reduceIte] at hres ⊢
              have hres' : (match merkleClimbTo target height f cur1 (a1 ++ b) (idx / 2 ^ d) stop pend with
                | none => none
                | some (curF, sibsF, pendF, cRest) => some (curF, sibsF, pendF, (if d = 0 then 96 else 74 + 22 * d) + cRest)) = some (curF, sibsF, pendF, c) := by
                cases pend with
                | nil =>
                  dsimp only [d, stop, topPendLvl] at hstep1 hstep2 hres ⊢
                  rw [hstep1, hstep2] at hres; exact hres
                | cons pe pend' =>
                  rcases pe with ⟨pLvl, pHash⟩
                  dsimp only [d, stop, topPendLvl] at hstep1 hstep2 hres ⊢
                  rw [hstep1, hstep2] at hres; exact hres
              cases hrec : merkleClimbTo target height f cur1 (a1 ++ b) (idx / 2 ^ d) stop pend with
              | none => rw [hrec] at hres'; cases hres'
              | some res =>
                rw [hrec] at hres'
                rcases res with ⟨curR, sibsR, pendR, cR⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hres'
                rcases hres' with ⟨rfl, rfl, rfl, rfl⟩
                have hih := ih cur1 a1 (idx / 2 ^ d) stop pend curR sibsR pendR cR hcur1Sz hpend
                  hrec (by change a1.size ≥ _; rw [show a1.size = a.size - 32 * d from ha1Sz]; dsimp [d, stop] at haGe ⊢; omega)
                rcases hih with ⟨aF, haF, hcatF, hcSzF, haFLe, hpF⟩
                exact ⟨aF, by cases pend with | nil => dsimp only [d, stop, topPendLvl] at haF ⊢; rw [haF] | cons _ _ => dsimp only [d, stop, topPendLvl] at haF ⊢; rw [haF],
                  hcatF, hcSzF, by rw [show a1.size = a.size - 32 * d from ha1Sz] at haFLe; omega, hpF⟩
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

private theorem fn84_prechunk_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c : ByteArray) (stk rest altBase : List ByteArray)
    (hcMod : c.size % 32 = 0) (hcMax : c.size ≤ 10000)
    (hnextPos : ∀ next ∈ stk, 0 < next.size ∧ next.size ≤ 10000) :
    let st0 : VmState := {
      ops := m2v2FnOps_84, ip := 11, codeSep := cs,
      stack := c :: (stk ++ ByteArray.empty :: rest),
      altStack := altBase, controlStack := .loop 10 false :: ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    if 384 < c.size then
      let mid := (c.size / 64) * 32
      RunsTo 21 st0 { st0 with
        ip := 11,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest) }
    else if 0 < c.size then
      match stk with
      | [] =>
        RunsTo 21 st0
          { st0 with ip := 32, stack := ByteArray.empty :: rest, altStack := c :: altBase, controlStack := ctrl }
      | n :: stk' =>
        RunsTo 21 st0
          { st0 with ip := 11, stack := n :: (stk' ++ ByteArray.empty :: rest), altStack := c :: altBase }
    else
      match stk with
      | [] =>
        RunsTo 21 st0 { st0 with ip := 32, stack := ByteArray.empty :: rest, controlStack := ctrl }
      | n :: stk' =>
        RunsTo 21 st0 { st0 with ip := 11, stack := n :: (stk' ++ ByteArray.empty :: rest) } := by
  intro st0
  have hactL : executionIsActive (.loop 10 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hfC := fitsNum_small c.size (by omega)
  have hf384 := fitsNum_small 384 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  have hf5 := fitsNum_small 5 (by decide)
  have h384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) := encodeScriptNum_384.symm
  -- Ops 5..7: SIZE, PUSH 384, GREATERTHAN (3 steps)
  have h5_7 : RunsTo 3 st0
      { st0 with
        ip := 14,
        stack := encodeBool (decide (Int.ofNat c.size > Int.ofNat 384)) :: c :: (stk ++ ByteArray.empty :: rest) } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_size hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 11 (by decide)]; rfl)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 12 (by decide)]; rfl) (by decide) (by decide)
    rw [h384]
    apply rt_gt hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 13 (by decide)]; rfl) hfC hf384
    exact runsTo_refl _
  -- Helper for tail ops 23..25 (SIZE, NOT, UNTIL) given top chunk `top` and `htop`
  have hTail : ∀ (top : ByteArray) (r' alt' : List ByteArray) (htop : top.size ≤ 10000),
      RunsTo 3
        { st0 with ip := 29, stack := top :: r', altStack := alt' }
        (if top.size = 0 then
          { st0 with ip := 32, stack := top :: r', altStack := alt', controlStack := ctrl }
         else
          { st0 with ip := 11, stack := top :: r', altStack := alt' }) := by
    intro top r' alt' htop
    have hfT := fitsNum_small top.size (by omega)
    have h23_24 : RunsTo 2
        { st0 with ip := 29, stack := top :: r', altStack := alt' }
        { st0 with ip := 31, stack := encodeBool (top.size == 0) :: top :: r', altStack := alt' } := by
      apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
      apply rt_size hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 29 (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 30 (by decide)]; rfl) hfT
      rw [encodeNotInt_nat']
      exact runsTo_refl _
    by_cases ht0 : top.size = 0
    · simp only [ht0, ↓reduceIte]
      have hbeq : (top.size == 0) = true := by rw [ht0]; rfl
      rw [hbeq] at h23_24
      have h25 := runsTo_until_exit
        { st0 with ip := 31, stack := encodeBool true :: top :: r', altStack := alt' }
        10 ctrl (encodeBool true) _ rfl hact
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 31 (by decide)]; rfl) rfl rfl (by decide)
      exact runsTo_trans h23_24 h25
    · simp only [ht0, ↓reduceIte]
      have hbeq : (top.size == 0) = false := by simp [BEq.beq, ht0]
      rw [hbeq] at h23_24
      have h25 := runsTo_until_continue
        { st0 with ip := 31, stack := encodeBool false :: top :: r', altStack := alt' }
        10 ctrl (encodeBool false) _ rfl hact
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 31 (by decide)]; rfl) rfl rfl (by decide)
      exact runsTo_trans h23_24 h25
  by_cases hgt : 384 < c.size
  · simp only [hgt, ↓reduceIte]
    have hd : decide (Int.ofNat c.size > Int.ofNat 384) = true := by
      simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    rw [hd] at h5_7
    have h8 := runsTo_if_enter
      { st0 with ip := 14, stack := encodeBool true :: c :: (stk ++ ByteArray.empty :: rest) }
      (encodeBool true) _ rfl hactL
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 14 (by decide)]; rfl) rfl
    have hactIf : executionIsActive (.cond true :: .loop 10 false :: ctrl) = true := by simp [executionIsActive, hact]
    let mid := (c.size / 64) * 32
    have hmidLe : mid ≤ c.size := by dsimp [mid]; omega
    have h9_14 : RunsTo 6
        { st0 with ip := 15, controlStack := .cond true :: .loop 10 false :: ctrl }
        { st0 with
          ip := 21,
          stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
          controlStack := .cond true :: .loop 10 false :: ctrl } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
      apply rt_size hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 15 (by decide)]; rfl)
      apply rt_smallInt 6 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 16 (by decide)]; rfl)
      apply rt_rshift hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 17 (by decide)]; rfl) hfC hf6 (Int.natCast_nonneg _)
        (by rw [fdiv_nat_eq]; exact fitsNum_small _ (by omega))
      rw [fdiv_nat_eq]
      apply rt_smallInt 5 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 18 (by decide)]; rfl)
      apply rt_lshift hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 19 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) hf5 (by decide)
        (by change FitsNum (Int.ofNat (c.size / 64 * 32)); exact fitsNum_small _ (by omega))
      change RunsTo _ { ops := _, ip := _, codeSep := _, stack := encodeScriptNum (Int.ofNat mid) :: _, altStack := _, controlStack := _, fnTable := _, tx := _, inputIndex := _, cfg := _, error := _ } _
      apply rt_split hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 20 (by decide)]; rfl)
        (fitsNum_small _ (by omega)) hmidLe
      exact runsTo_refl _
    have h15 := runsTo_else
      { st0 with
        ip := 21,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond true :: .loop 10 false :: ctrl }
      true (.loop 10 false :: ctrl) rfl
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 21 (by decide)]; rfl) rfl
    have hskip16_21 : skipCtrlRun m2v2FnOps_84 22 6 [] = some [] := by
      have h16 := skipCtrlRun_one m2v2FnOps_84 22 .opSize [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 22 (by decide)]; rfl) rfl
      have h17 := skipCtrlRun_one m2v2FnOps_84 23 .opIf [] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 23 (by decide)]; rfl) rfl
      have h18 := skipCtrlRun_one m2v2FnOps_84 24 .opToAltStack [.cond false] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 24 (by decide)]; rfl) rfl
      have h19 := skipCtrlRun_one m2v2FnOps_84 25 .opElse [.cond false] [.cond true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 25 (by decide)]; rfl) rfl
      have h20 := skipCtrlRun_one m2v2FnOps_84 26 .opDrop [.cond true] [.cond true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 26 (by decide)]; rfl) rfl
      have h21 := skipCtrlRun_one m2v2FnOps_84 27 .opEndIf [.cond true] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 27 (by decide)]; rfl) rfl
      exact skipCtrlRun_add _ 22 1 5 _ _ _ h16 (skipCtrlRun_add _ 23 1 4 _ _ _ h17
        (skipCtrlRun_add _ 24 1 3 _ _ _ h18 (skipCtrlRun_add _ 25 1 2 _ _ _ h19
          (skipCtrlRun_add _ 26 1 1 _ _ _ h20 h21))))
    have h16_21 := runsTo_skip_inactive_ctrl
      { st0 with
        ip := 22,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond false :: .loop 10 false :: ctrl }
      6 [] [] (.cond false :: .loop 10 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip16_21
    have h22 := runsTo_endif
      { st0 with
        ip := 28,
        stack := c.extract mid c.size :: c.extract 0 mid :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond false :: .loop 10 false :: ctrl }
      false (.loop 10 false :: ctrl) rfl
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 28 (by decide)]; rfl) rfl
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
      { st0 with ip := 14, stack := encodeBool false :: c :: (stk ++ ByteArray.empty :: rest) }
      (encodeBool false) _ rfl hactL
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 14 (by decide)]; rfl) rfl
    have hskip9_14 : skipCtrlRun m2v2FnOps_84 15 6 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 15 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 16 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 17 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 18 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 19 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 20 (by decide)]; rfl⟩
    have h9_14 := runsTo_skip_inactive_ctrl
      { st0 with ip := 15, controlStack := .cond false :: .loop 10 false :: ctrl }
      6 [] [] (.cond false :: .loop 10 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip9_14
    have h15 := runsTo_else
      { st0 with ip := 21, controlStack := .cond false :: .loop 10 false :: ctrl }
      false (.loop 10 false :: ctrl) rfl
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 21 (by decide)]; rfl) rfl
    have hactElse : executionIsActive (.cond true :: .loop 10 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h16 : RunsTo 1
        { st0 with ip := 22, controlStack := .cond true :: .loop 10 false :: ctrl }
        { st0 with
          ip := 23,
          stack := encodeScriptNum (Int.ofNat c.size) :: c :: (stk ++ ByteArray.empty :: rest),
          controlStack := .cond true :: .loop 10 false :: ctrl } :=
      step1_size _ c _ rfl hactElse (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 22 (by decide)]; rfl) rfl
    have h17 := runsTo_if_enter
      { st0 with
        ip := 23,
        stack := encodeScriptNum (Int.ofNat c.size) :: c :: (stk ++ ByteArray.empty :: rest),
        controlStack := .cond true :: .loop 10 false :: ctrl }
      (encodeScriptNum (Int.ofNat c.size)) _ rfl hactElse
      (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only [st0]; rw [ops84_c0 23 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at h17
    have hPre17 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h5_7 h8) h9_14) h15) h16) h17
    by_cases hpos : 0 < c.size
    · simp only [hpos, ↓reduceIte]
      have hd2 : decide (c.size ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd2] at hPre17
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 10 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h18 : RunsTo 1
          { st0 with ip := 24, controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl }
          { st0 with
            ip := 25,
            stack := stk ++ ByteArray.empty :: rest,
            altStack := c :: altBase,
            controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl } :=
        step1_toAltStack _ c _ rfl hactIn (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
          (by dsimp only [st0]; rw [ops84_c0 24 (by decide)]; rfl) rfl
      have h19 := runsTo_else
        { st0 with
          ip := 25,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl }
        true (.cond true :: .loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 25 (by decide)]; rfl) rfl
      have h20 := runsTo_skip_inactive_ctrl
        { st0 with
          ip := 26,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond false :: .cond true :: .loop 10 false :: ctrl }
        1 [] [] (.cond false :: .cond true :: .loop 10 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one m2v2FnOps_84 26 .opDrop [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 26 (by decide)]; rfl) rfl)
      have h21 := runsTo_endif
        { st0 with
          ip := 27,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond false :: .cond true :: .loop 10 false :: ctrl }
        false (.cond true :: .loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 27 (by decide)]; rfl) rfl
      have h22 := runsTo_endif
        { st0 with
          ip := 28,
          stack := stk ++ ByteArray.empty :: rest,
          altStack := c :: altBase,
          controlStack := .cond true :: .loop 10 false :: ctrl }
        true (.loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 28 (by decide)]; rfl) rfl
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
        { st0 with ip := 24, controlStack := .cond false :: .cond true :: .loop 10 false :: ctrl }
        1 [] [] (.cond false :: .cond true :: .loop 10 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one m2v2FnOps_84 24 .opToAltStack [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 24 (by decide)]; rfl) rfl)
      have h19 := runsTo_else
        { st0 with ip := 25, controlStack := .cond false :: .cond true :: .loop 10 false :: ctrl }
        false (.cond true :: .loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 25 (by decide)]; rfl) rfl
      have hactIn2 : executionIsActive (.cond true :: .cond true :: .loop 10 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h20 : RunsTo 1
          { st0 with ip := 26, controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl }
          { st0 with
            ip := 27,
            stack := stk ++ ByteArray.empty :: rest,
            controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl } :=
        step1_drop _ c _ rfl hactIn2 (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
          (by dsimp only [st0]; rw [ops84_c0 26 (by decide)]; rfl) rfl
      have h21 := runsTo_endif
        { st0 with
          ip := 27,
          stack := stk ++ ByteArray.empty :: rest,
          controlStack := .cond true :: .cond true :: .loop 10 false :: ctrl }
        true (.cond true :: .loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 27 (by decide)]; rfl) rfl
      have h22 := runsTo_endif
        { st0 with
          ip := 28,
          stack := stk ++ ByteArray.empty :: rest,
          controlStack := .cond true :: .loop 10 false :: ctrl }
        true (.loop 10 false :: ctrl) rfl
        (by dsimp only [st0]; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only [st0]; rw [ops84_c0 28 (by decide)]; rfl) rfl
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

private theorem fn84_prechunk_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest altTail : List ByteArray)
    (fuel : Nat) (c : ByteArray) (stk altAcc : List ByteArray)
    (hfuel : prechunkMeasure (c :: stk) ≤ fuel)
    (hcMod : c.size % 32 = 0) (hcMax : c.size ≤ 10000)
    (hstk : ∀ x ∈ stk, x.size % 32 = 0 ∧ 0 < x.size ∧ x.size ≤ 10000) :
    let (chunks, steps) := merklePrechunkAux fuel (c :: stk) altAcc
    RunsTo steps
      { ops := m2v2FnOps_84, ip := 11, codeSep := cs,
        stack := c :: (stk ++ ByteArray.empty :: rest),
        altStack := altAcc ++ altTail, controlStack := .loop 10 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 32, codeSep := cs,
        stack := ByteArray.empty :: rest,
        altStack := chunks ++ altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  induction fuel generalizing c stk altAcc with
  | zero =>
    simp [prechunkMeasure] at hfuel
  | succ f ih =>
    have hstep := fn84_prechunk_step tx idx cfg hcfg fn cs ctrl hact c stk rest (altAcc ++ altTail)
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


private theorem fn84_msb32_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (ip0 shift : Nat) (n acc : Nat) (rest alt : List ByteArray)
    (hn : n < 2 ^ 32) (hacc : acc < 32) (hsh : shift ≤ 16)
    (h0 : ip0 + 10 < m2v2FnOps_84.size)
    (hop0 : m2v2FnOps_84[ip0]'(by omega) = .opDup)
    (hop1 : m2v2FnOps_84[ip0 + 1]'(by omega) = .opSmallInt shift)
    (hop2 : m2v2FnOps_84[ip0 + 2]'(by omega) = .opRShiftNum)
    (hop3 : m2v2FnOps_84[ip0 + 3]'(by omega) = .opIf)
    (hop4 : m2v2FnOps_84[ip0 + 4]'(by omega) = .opSmallInt shift)
    (hop5 : m2v2FnOps_84[ip0 + 5]'(by omega) = .opRShiftNum)
    (hop6 : m2v2FnOps_84[ip0 + 6]'(by omega) = .opSwap)
    (hop7 : m2v2FnOps_84[ip0 + 7]'(by omega) = .opSmallInt shift)
    (hop8 : m2v2FnOps_84[ip0 + 8]'(by omega) = .opAdd)
    (hop9 : m2v2FnOps_84[ip0 + 9]'(by omega) = .opSwap)
    (hop10 : m2v2FnOps_84[ip0 + 10]'(by omega) = .opEndIf) :
    let (acc', n') := if 0 < n / 2 ^ shift then (acc + shift, n / 2 ^ shift) else (acc, n)
    RunsTo 11
      { ops := m2v2FnOps_84, ip := ip0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := ip0 + 11, codeSep := cs,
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
      { ops := m2v2FnOps_84, ip := ip0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := ip0 + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_dup hact (by omega) hop0
    apply rt_smallInt shift hact (by omega) hop1
    apply rt_rshift hcfg hact (by omega) hop2 hfN hfS (Int.natCast_nonneg _) (by rw [fdiv_nat_eq]; exact hfD)
    rw [fdiv_nat_eq]; exact runsTo_refl _
  have hIf := runsTo_if_enter
    { ops := m2v2FnOps_84, ip := ip0 + 3, codeSep := cs,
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
        { ops := m2v2FnOps_84, ip := ip0 + 4, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := ip0 + 10, codeSep := cs,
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
      { ops := m2v2FnOps_84, ip := ip0 + 10, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (n / 2 ^ shift)) :: encodeScriptNum (Int.ofNat (acc + shift)) :: rest,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; omega) hop10 rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPre hIf) hBody) hEnd)
  · simp only [hpos, ↓reduceIte]
    have hd : decide (n / 2 ^ shift ≠ 0) = false := by
      have h0 : n / 2 ^ shift = 0 := Nat.eq_zero_of_not_pos hpos
      rw [h0]; decide
    rw [hd] at hIf
    have hskip : skipCtrlRun m2v2FnOps_84 (ip0 + 4) 6 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 0]'(by omega) = m2v2FnOps_84[ip0 + 4]'(by omega) := by congr 1
                            rw [heq, hop4]; rfl⟩
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 1]'(by omega) = m2v2FnOps_84[ip0 + 5]'(by omega) := by congr 1
                            rw [heq, hop5]; rfl⟩
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 2]'(by omega) = m2v2FnOps_84[ip0 + 6]'(by omega) := by congr 1
                            rw [heq, hop6]; rfl⟩
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 3]'(by omega) = m2v2FnOps_84[ip0 + 7]'(by omega) := by congr 1
                            rw [heq, hop7]; rfl⟩
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 4]'(by omega) = m2v2FnOps_84[ip0 + 8]'(by omega) := by congr 1
                            rw [heq, hop8]; rfl⟩
      · exact ⟨by omega, by have heq : m2v2FnOps_84[ip0 + 4 + 5]'(by omega) = m2v2FnOps_84[ip0 + 9]'(by omega) := by congr 1
                            rw [heq, hop9]; rfl⟩
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := ip0 + 4, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      6 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip
    have hEnd := runsTo_endif
      { ops := m2v2FnOps_84, ip := ip0 + 10, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat acc) :: rest,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; omega) hop10 rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hPre hIf) hSkip) hEnd)

private theorem fn84_msb32 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (rest alt : List ByteArray) (hn : n < 2 ^ 32) :
    RunsTo 53
      { ops := m2v2FnOps_84, ip := 77, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum 0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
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
  have hS1 := fn84_msb32_step tx idx cfg hcfg fn cs ctrl hact 77 16 n 0 rest alt hn (by decide) (by decide)
    (by rw [m2v2FnOps_84_size]; omega)
    (by rw [ops84_c1 37 (by decide)]; rfl) (by rw [ops84_c1 38 (by decide)]; rfl)
    (by rw [ops84_c1 39 (by decide)]; rfl) (by rw [ops84_c2 0 (by decide)]; rfl)
    (by rw [ops84_c2 1 (by decide)]; rfl) (by rw [ops84_c2 2 (by decide)]; rfl)
    (by rw [ops84_c2 3 (by decide)]; rfl) (by rw [ops84_c2 4 (by decide)]; rfl)
    (by rw [ops84_c2 5 (by decide)]; rfl) (by rw [ops84_c2 6 (by decide)]; rfl)
    (by rw [ops84_c2 7 (by decide)]; rfl)
  have hS2 := fn84_msb32_step tx idx cfg hcfg fn cs ctrl hact 88 8 p1.2 p1.1 rest alt h1.1 h1.2 (by decide)
    (by rw [m2v2FnOps_84_size]; omega)
    (by rw [ops84_c2 8 (by decide)]; rfl) (by rw [ops84_c2 9 (by decide)]; rfl)
    (by rw [ops84_c2 10 (by decide)]; rfl) (by rw [ops84_c2 11 (by decide)]; rfl)
    (by rw [ops84_c2 12 (by decide)]; rfl) (by rw [ops84_c2 13 (by decide)]; rfl)
    (by rw [ops84_c2 14 (by decide)]; rfl) (by rw [ops84_c2 15 (by decide)]; rfl)
    (by rw [ops84_c2 16 (by decide)]; rfl) (by rw [ops84_c2 17 (by decide)]; rfl)
    (by rw [ops84_c2 18 (by decide)]; rfl)
  have hS3 := fn84_msb32_step tx idx cfg hcfg fn cs ctrl hact 99 4 p2.2 p2.1 rest alt h2.1 h2.2 (by decide)
    (by rw [m2v2FnOps_84_size]; omega)
    (by rw [ops84_c2 19 (by decide)]; rfl) (by rw [ops84_c2 20 (by decide)]; rfl)
    (by rw [ops84_c2 21 (by decide)]; rfl) (by rw [ops84_c2 22 (by decide)]; rfl)
    (by rw [ops84_c2 23 (by decide)]; rfl) (by rw [ops84_c2 24 (by decide)]; rfl)
    (by rw [ops84_c2 25 (by decide)]; rfl) (by rw [ops84_c2 26 (by decide)]; rfl)
    (by rw [ops84_c2 27 (by decide)]; rfl) (by rw [ops84_c2 28 (by decide)]; rfl)
    (by rw [ops84_c2 29 (by decide)]; rfl)
  have hS4 := fn84_msb32_step tx idx cfg hcfg fn cs ctrl hact 110 2 p3.2 p3.1 rest alt h3.1 h3.2 (by decide)
    (by rw [m2v2FnOps_84_size]; omega)
    (by rw [ops84_c2 30 (by decide)]; rfl) (by rw [ops84_c2 31 (by decide)]; rfl)
    (by rw [ops84_c2 32 (by decide)]; rfl) (by rw [ops84_c2 33 (by decide)]; rfl)
    (by rw [ops84_c2 34 (by decide)]; rfl) (by rw [ops84_c2 35 (by decide)]; rfl)
    (by rw [ops84_c2 36 (by decide)]; rfl) (by rw [ops84_c2 37 (by decide)]; rfl)
    (by rw [ops84_c2 38 (by decide)]; rfl) (by rw [ops84_c2 39 (by decide)]; rfl)
    (by rw [ops84_c3 0 (by decide)]; rfl)
  -- Step 5 (ops 107..115, 9 ops): DUP, 1, RSHIFTNUM, IF, SWAP, 1ADD, SWAP, ENDIF, DROP
  have hfP4 := fitsNum_small p4.2 (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfP4D := fitsNum_small (p4.2 / 2) (by have : 2 ^ 32 = 4294967296 := rfl; omega)
  have hfA4 := fitsNum_small p4.1 (by omega)
  have hfA41 := fitsNum_small (p4.1 + 1) (by omega)
  have hS5 : RunsTo 9
      { ops := m2v2FnOps_84, ip := 121, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (if 0 < p4.2 / 2 then p4.1 + 1 else p4.1)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hPre5 : RunsTo 3
        { ops := m2v2FnOps_84, ip := 121, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 124, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (p4.2 / 2)) :: encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_dup hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 1 (by decide)]; rfl)
      apply rt_smallInt 1 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 2 (by decide)]; rfl)
      apply rt_rshift hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 3 (by decide)]; rfl)
        hfP4 (fitsNum_small 1 (by decide)) (Int.natCast_nonneg _) (by rw [fdiv_nat_eq]; exact hfP4D)
      rw [fdiv_nat_eq]; exact runsTo_refl _
    have hIf5 := runsTo_if_enter
      { ops := m2v2FnOps_84, ip := 124, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (p4.2 / 2)) :: encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (p4.2 / 2))) _ rfl hact
      (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 4 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at hIf5
    by_cases hpos : 0 < p4.2 / 2
    · simp only [hpos, ↓reduceIte]
      have hd : decide (p4.2 / 2 ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd] at hIf5
      have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hB5 : RunsTo 3
          { ops := m2v2FnOps_84, ip := 125, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 128, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 5 (by decide)]; rfl)
        apply rt_1add hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 6 (by decide)]; rfl) hfA4 hfA41
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 7 (by decide)]; rfl)
        exact runsTo_refl _
      have hE5 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 128, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 8 (by decide)]; rfl) rfl
      have hD5 : RunsTo 1
          { ops := m2v2FnOps_84, ip := 129, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (p4.1 + 1)) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        step1_drop _ _ _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 9 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre5 hIf5) hB5) hE5) hD5)
    · simp only [hpos, ↓reduceIte]
      have hd : decide (p4.2 / 2 ≠ 0) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [hd] at hIf5
      have hskip5 : skipCtrlRun m2v2FnOps_84 125 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 5 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 6 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 7 (by decide)]; rfl⟩
      have hB5 := runsTo_skip_inactive_ctrl
        { ops := m2v2FnOps_84, ip := 125, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip5
      have hE5 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 128, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
          altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 8 (by decide)]; rfl) rfl
      have hD5 : RunsTo 1
          { ops := m2v2FnOps_84, ip := 129, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.2) :: encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat p4.1) :: rest,
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
        step1_drop _ _ _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 9 (by decide)]; rfl) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre5 hIf5) hB5) hE5) hD5)
  have hMsbEq : (if 0 < p4.2 / 2 then p4.1 + 1 else p4.1) = msb32 n := rfl
  rw [hMsbEq] at hS5
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hS1 hS2) hS3) hS4) hS5)

private theorem fn84_leaf_dispatch (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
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
      { ops := m2v2FnOps_84, ip := 47, codeSep := cs,
        stack := sibsBuf :: encodeMerkleLeaves ((leafIdx, leafHash) :: rem) :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 141, codeSep := cs,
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
      { ops := m2v2FnOps_84, ip := 47, codeSep := cs,
        stack := sibsBuf :: encodeMerkleLeaves ((leafIdx, leafHash) :: rem) :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 51, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tailBlob.size) :: tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hlayerEq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_swap hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 7 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 8 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_36]
    apply rt_split hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 9 (by decide)]; rfl) hf36 hlayerGe36
    rw [hexL, hexR]
    apply rt_size hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 10 (by decide)]; rfl)
    exact runsTo_refl _
  have h37 := runsTo_if_enter
    { ops := m2v2FnOps_84, ip := 51, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat tailBlob.size) :: tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (encodeScriptNum (Int.ofNat tailBlob.size)) _ rfl hact
    (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c1 11 (by decide)]; rfl) rfl
  rw [toBool_encodeScriptNum_nat] at h37
  cases rem with
  | nil =>
    have htb0 : tailBlob.size = 0 := rfl
    have hd : decide (tailBlob.size ≠ 0) = false := by rw [htb0]; decide
    rw [hd] at h37
    -- Skip ops 38..115 (78 ops, balanced 5 IF..ENDIF inside)
    have hskip38_115 : skipCtrlRun m2v2FnOps_84 52 78 [] = some [] := by
      have h38_65 : skipCtrlRun m2v2FnOps_84 52 28 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        match j with
        | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 12 (by decide)]; rfl⟩
        | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 13 (by decide)]; rfl⟩
        | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 14 (by decide)]; rfl⟩
        | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 15 (by decide)]; rfl⟩
        | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 16 (by decide)]; rfl⟩
        | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 17 (by decide)]; rfl⟩
        | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 18 (by decide)]; rfl⟩
        | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 19 (by decide)]; rfl⟩
        | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 20 (by decide)]; rfl⟩
        | 9 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 21 (by decide)]; rfl⟩
        | 10 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 22 (by decide)]; rfl⟩
        | 11 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 23 (by decide)]; rfl⟩
        | 12 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 24 (by decide)]; rfl⟩
        | 13 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 25 (by decide)]; rfl⟩
        | 14 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 26 (by decide)]; rfl⟩
        | 15 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 27 (by decide)]; rfl⟩
        | 16 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 28 (by decide)]; rfl⟩
        | 17 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 29 (by decide)]; rfl⟩
        | 18 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 30 (by decide)]; rfl⟩
        | 19 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 31 (by decide)]; rfl⟩
        | 20 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 32 (by decide)]; rfl⟩
        | 21 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 33 (by decide)]; rfl⟩
        | 22 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 34 (by decide)]; rfl⟩
        | 23 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 35 (by decide)]; rfl⟩
        | 24 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 36 (by decide)]; rfl⟩
        | 25 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 37 (by decide)]; rfl⟩
        | 26 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 38 (by decide)]; rfl⟩
        | 27 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c1 39 (by decide)]; rfl⟩
        | _ + 28 => omega
      have hIfBlk : ∀ (ipA : Nat) (hsz : ipA + 7 < m2v2FnOps_84.size),
          m2v2FnOps_84[ipA]'(by omega) = .opIf →
          (∀ j (hj : j < 6), skipCtrlStep (m2v2FnOps_84[ipA + 1 + j]'(by omega)) [.cond false] = some [.cond false]) →
          m2v2FnOps_84[ipA + 7]'(by omega) = .opEndIf →
          skipCtrlRun m2v2FnOps_84 ipA 8 [] = some [] := by
        intro ipA hsz hI hM hE
        have s1 := skipCtrlRun_one m2v2FnOps_84 ipA .opIf [] [.cond false] (by omega) hI rfl
        have s2 := skipCtrlRun_nonctrl m2v2FnOps_84 (ipA + 1) 6 [.cond false] (fun j hj => ⟨by omega, hM j hj⟩)
        have s3 := skipCtrlRun_one m2v2FnOps_84 (ipA + 7) .opEndIf [.cond false] [] (by omega) hE rfl
        exact skipCtrlRun_add _ ipA 1 7 _ _ _ s1 (skipCtrlRun_add _ (ipA + 1) 6 1 _ _ _ s2 s3)
      have h66_73 : skipCtrlRun m2v2FnOps_84 80 8 [] = some [] := hIfBlk 80 (by rw [m2v2FnOps_84_size]; omega)
        (by rw [ops84_c2 0 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops84_c2 1 (by decide)]; rfl
          · rw [ops84_c2 2 (by decide)]; rfl
          · rw [ops84_c2 3 (by decide)]; rfl
          · rw [ops84_c2 4 (by decide)]; rfl
          · rw [ops84_c2 5 (by decide)]; rfl
          · rw [ops84_c2 6 (by decide)]; rfl)
        (by rw [ops84_c2 7 (by decide)]; rfl)
      have h74_76 : skipCtrlRun m2v2FnOps_84 88 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 8 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 9 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 10 (by decide)]; rfl⟩
      have h77_84 : skipCtrlRun m2v2FnOps_84 91 8 [] = some [] := hIfBlk 91 (by rw [m2v2FnOps_84_size]; omega)
        (by rw [ops84_c2 11 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops84_c2 12 (by decide)]; rfl
          · rw [ops84_c2 13 (by decide)]; rfl
          · rw [ops84_c2 14 (by decide)]; rfl
          · rw [ops84_c2 15 (by decide)]; rfl
          · rw [ops84_c2 16 (by decide)]; rfl
          · rw [ops84_c2 17 (by decide)]; rfl)
        (by rw [ops84_c2 18 (by decide)]; rfl)
      have h85_87 : skipCtrlRun m2v2FnOps_84 99 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 19 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 20 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 21 (by decide)]; rfl⟩
      have h88_95 : skipCtrlRun m2v2FnOps_84 102 8 [] = some [] := hIfBlk 102 (by rw [m2v2FnOps_84_size]; omega)
        (by rw [ops84_c2 22 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops84_c2 23 (by decide)]; rfl
          · rw [ops84_c2 24 (by decide)]; rfl
          · rw [ops84_c2 25 (by decide)]; rfl
          · rw [ops84_c2 26 (by decide)]; rfl
          · rw [ops84_c2 27 (by decide)]; rfl
          · rw [ops84_c2 28 (by decide)]; rfl)
        (by rw [ops84_c2 29 (by decide)]; rfl)
      have h96_98 : skipCtrlRun m2v2FnOps_84 110 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 30 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 31 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c2 32 (by decide)]; rfl⟩
      have h99_106 : skipCtrlRun m2v2FnOps_84 113 8 [] = some [] := hIfBlk 113 (by rw [m2v2FnOps_84_size]; omega)
        (by rw [ops84_c2 33 (by decide)]; rfl)
        (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ops84_c2 34 (by decide)]; rfl
          · rw [ops84_c2 35 (by decide)]; rfl
          · rw [ops84_c2 36 (by decide)]; rfl
          · rw [ops84_c2 37 (by decide)]; rfl
          · rw [ops84_c2 38 (by decide)]; rfl
          · rw [ops84_c2 39 (by decide)]; rfl)
        (by rw [ops84_c3 0 (by decide)]; rfl)
      have h107_109 : skipCtrlRun m2v2FnOps_84 121 3 [] = some [] := by
        apply skipCtrlRun_nonctrl; intro j hj
        have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hjv with rfl | rfl | rfl
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 1 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 2 (by decide)]; rfl⟩
        · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 3 (by decide)]; rfl⟩
      have h110_114 : skipCtrlRun m2v2FnOps_84 124 5 [] = some [] := by
        have s1 := skipCtrlRun_one m2v2FnOps_84 124 .opIf [] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 4 (by decide)]; rfl) rfl
        have s2 := skipCtrlRun_nonctrl m2v2FnOps_84 125 3 [.cond false] (fun j hj => by
          have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hjv with rfl | rfl | rfl
          · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 5 (by decide)]; rfl⟩
          · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 6 (by decide)]; rfl⟩
          · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 7 (by decide)]; rfl⟩)
        have s3 := skipCtrlRun_one m2v2FnOps_84 128 .opEndIf [.cond false] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 8 (by decide)]; rfl) rfl
        exact skipCtrlRun_add _ 124 1 4 _ _ _ s1 (skipCtrlRun_add _ 125 3 1 _ _ _ s2 s3)
      have h115 := skipCtrlRun_one m2v2FnOps_84 129 .opDrop [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 9 (by decide)]; rfl) rfl
      exact skipCtrlRun_add _ 52 28 50 _ _ _ h38_65 (skipCtrlRun_add _ 80 8 42 _ _ _ h66_73
        (skipCtrlRun_add _ 88 3 39 _ _ _ h74_76 (skipCtrlRun_add _ 91 8 31 _ _ _ h77_84
          (skipCtrlRun_add _ 99 3 28 _ _ _ h85_87 (skipCtrlRun_add _ 102 8 20 _ _ _ h88_95
            (skipCtrlRun_add _ 110 3 17 _ _ _ h96_98 (skipCtrlRun_add _ 113 8 9 _ _ _ h99_106
              (skipCtrlRun_add _ 121 3 6 _ _ _ h107_109 (skipCtrlRun_add _ 124 5 1 _ _ _ h110_114 h115)))))))))
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 52, codeSep := cs,
        stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      78 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip38_115
    have h116 := runsTo_else
      { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
        stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 10 (by decide)]; rfl) rfl
    have hactElse : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have h117_125 : RunsTo 9
        { ops := m2v2FnOps_84, ip := 131, codeSep := cs,
          stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 140, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                   tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
      apply rt_swap hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 11 (by decide)]; rfl)
      apply rt_smallInt 4 hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 12 (by decide)]; rfl)
      apply rt_split hcfg hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 13 (by decide)]; rfl) hf4 (by omega)
      rw [hidxExL, hidxExR]
      apply rt_swap hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 14 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 15 (by decide)]; rfl) (by decide) (by decide)
      apply rt_cat hcfg hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 16 (by decide)]; rfl) hidxCatSz
      apply rt_bin2num hcfg hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 17 (by decide)]; rfl) hidxCatSz (by rw [hdecIdx]; exact hfIdx)
      rw [hdecIdx]
      apply rt_smallInt 4 hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 18 (by decide)]; rfl)
      apply rt_pick hcfg hactElse (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 19 (by decide)]; rfl) hf4 rfl
      exact runsTo_refl _
    have h126 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 140, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 20 (by decide)]; rfl) rfl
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
        { ops := m2v2FnOps_84, ip := 52, codeSep := cs,
          stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 77, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat diff) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat leafIdx) ::
                   leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hA : RunsTo 13
          { ops := m2v2FnOps_84, ip := 52, codeSep := cs,
            stack := tailBlob :: leaf36 :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 65, codeSep := cs,
            stack := idx4 :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: nextIdx4 ::
                     tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 12 (by decide)]; rfl)
        apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 13 (by decide)]; rfl)
        apply rt_split hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 14 (by decide)]; rfl) hf4 htbGe4
        rw [htbExL]
        apply rt_drop hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 15 (by decide)]; rfl)
        apply rt_rot hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 16 (by decide)]; rfl)
        apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 17 (by decide)]; rfl)
        apply rt_split hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 18 (by decide)]; rfl) hf4 (by omega)
        rw [hidxExL, hidxExR]
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 19 (by decide)]; rfl)
        apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 20 (by decide)]; rfl)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 21 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 22 (by decide)]; rfl) hidxCatSz
        apply rt_bin2num hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 23 (by decide)]; rfl) hidxCatSz (by rw [hdecIdx]; exact hfIdx)
        rw [hdecIdx]
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 24 (by decide)]; rfl)
        exact runsTo_refl _
      have hB : RunsTo 12
          { ops := m2v2FnOps_84, ip := 65, codeSep := cs,
            stack := idx4 :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: nextIdx4 ::
                     tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 77, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat diff) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat leafIdx) ::
                     leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
        apply rt_smallInt 3 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 25 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 26 (by decide)]; rfl) hf3 rfl
        apply rt_xor hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 27 (by decide)]; rfl) (zipBytes_xor_u32 leafIdx nextIdx)
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 28 (by decide)]; rfl) (by decide) (by decide)
        apply rt_cat hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 29 (by decide)]; rfl) hdiffCatSz
        apply rt_bin2num hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 30 (by decide)]; rfl) hdiffCatSz (by rw [hdecDiff]; exact hfDiff)
        rw [hdecDiff]
        apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 31 (by decide)]; rfl)
        apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 32 (by decide)]; rfl) (by decide) (by decide)
        change RunsTo _ { ops := _, ip := _, codeSep := _, stack := encodeScriptNum 0 :: _, altStack := _, controlStack := _, fnTable := _, tx := _, inputIndex := _, cfg := _, error := _ } _
        apply rt_gt hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 33 (by decide)]; rfl) hfDiff (fitsNum_small 0 (by decide))
        have hgtT : decide (Int.ofNat diff > Int.ofNat 0) = true := by
          simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
        rw [hgtT]
        apply rt_verify hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 34 (by decide)]; rfl) (by decide)
        apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 35 (by decide)]; rfl) (by decide) (by decide)
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 36 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans hA hB)
    have hMsb := fn84_msb32 tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf diff
      (encodeScriptNum (Int.ofNat leafIdx) :: leafHash :: tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk)
      alt hdiff32
    have h116 := runsTo_else
      { ops := m2v2FnOps_84, ip := 130, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 10 (by decide)]; rfl) rfl
    have hskip117_125 : skipCtrlRun m2v2FnOps_84 131 9 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 11 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 12 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 13 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 14 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 15 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 16 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 17 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 18 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 19 (by decide)]; rfl⟩
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 131, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      9 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip117_125
    have h126 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 140, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (msb32 diff)) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                 tailBlob :: sibsBuf :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 20 (by decide)]; rfl) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h33_36 h37) h38_62) hMsb) h116) hSkip) h126)

/-! ### `fn 99` Loop 3: Per-Leaf Sibling Buffer Refill (`ip = 132..153`) -/

private theorem fn84_refill_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (leafIdx target : Nat) (tailStk altOut : List ByteArray)
    (ht : target ≤ 28)
    (chunks : List ByteArray) (buf : ByteArray)
    (hbufSz : buf.size ≤ 10000)
    (hch : ∀ c ∈ chunks, 32 ≤ c.size ∧ c.size ≤ 384) :
    let (buf', chunks', steps) := merkleRefillAux target buf chunks
    RunsTo steps
      { ops := m2v2FnOps_84, ip := 146, codeSep := cs,
        stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut),
        controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 168, codeSep := cs,
        stack := buf' :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := chunks' ++ (ByteArray.mk #[0x81] :: altOut),
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hfT := fitsNum_small target (by omega)
  have hf32T := fitsNum_small (target * 32) (by omega)
  have hf1 := fitsNum_small 1 (by decide)
  have hskip139_149 : skipCtrlRun m2v2FnOps_84 153 11 [] = some [] := by
    have s1 := skipCtrlRun_nonctrl m2v2FnOps_84 153 4 [] (fun j hj => by
      have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjv with rfl | rfl | rfl | rfl
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 33 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 34 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 35 (by decide)]; rfl⟩
      · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c3 36 (by decide)]; rfl⟩)
    have s2 := skipCtrlRun_one m2v2FnOps_84 157 .opIf [] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 37 (by decide)]; rfl) rfl
    have s3 := skipCtrlRun_one m2v2FnOps_84 158 .opCat [.cond false] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 38 (by decide)]; rfl) rfl
    have s4 := skipCtrlRun_one m2v2FnOps_84 159 (.push .op0 ByteArray.empty) [.cond false] [.cond false] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 39 (by decide)]; rfl) rfl
    have s5 := skipCtrlRun_one m2v2FnOps_84 160 .opElse [.cond false] [.cond true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 0 (by decide)]; rfl) rfl
    have s6 := skipCtrlRun_one m2v2FnOps_84 161 .opToAltStack [.cond true] [.cond true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 1 (by decide)]; rfl) rfl
    have s7 := skipCtrlRun_one m2v2FnOps_84 162 (.opSmallInt 1) [.cond true] [.cond true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 2 (by decide)]; rfl) rfl
    have s8 := skipCtrlRun_one m2v2FnOps_84 163 .opEndIf [.cond true] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 3 (by decide)]; rfl) rfl
    exact skipCtrlRun_add _ 153 4 7 _ _ _ s1 (skipCtrlRun_add _ 157 1 6 _ _ _ s2
      (skipCtrlRun_add _ 158 1 5 _ _ _ s3 (skipCtrlRun_add _ 159 1 4 _ _ _ s4
        (skipCtrlRun_add _ 160 1 3 _ _ _ s5 (skipCtrlRun_add _ 161 1 2 _ _ _ s6
          (skipCtrlRun_add _ 162 1 1 _ _ _ s7 s8))))))
  have h1_enc : encodeScriptNum 1 = ByteArray.mk #[0x01] :=
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Helper: ops 132..137 (SIZE, 4, PICK, 5, LSHIFTNUM, LESSTHAN)
  have hCmp : ∀ (b : ByteArray) (altS : List ByteArray) (hb : b.size ≤ 10000),
      RunsTo 6
        { ops := m2v2FnOps_84, ip := 146, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 152, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat b.size < Int.ofNat (target * 32))) ::
                   b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro b altS hb
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_size hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 26 (by decide)]; rfl)
    apply rt_smallInt 4 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 27 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 28 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 5 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 29 (by decide)]; rfl)
    apply rt_lshift hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 30 (by decide)]; rfl) hfT hf5 (by decide) hf32T
    apply rt_lt hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 31 (by decide)]; rfl) (fitsNum_small b.size (by omega)) hf32T
    exact runsTo_refl _
  -- Helper: false branch of outer IF (ops 138..153, 16 steps) -> exits loop
  have hExitGe : ∀ (b : ByteArray) (altS : List ByteArray),
      RunsTo 16
        { ops := m2v2FnOps_84, ip := 152, codeSep := cs,
          stack := encodeBool false :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 168, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro b altS
    have h138 := runsTo_if_enter
      { ops := m2v2FnOps_84, ip := 152, codeSep := cs,
        stack := encodeBool false :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 32 (by decide)]; rfl) rfl
    have hSk := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 153, codeSep := cs,
        stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      11 [] [] (.cond false :: .loop 145 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip139_149
    have h150 := runsTo_else
      { ops := m2v2FnOps_84, ip := 164, codeSep := cs,
        stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 4 (by decide)]; rfl) rfl
    have hactE : executionIsActive (.cond true :: .loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h151 : RunsTo 1
        { ops := m2v2FnOps_84, ip := 165, codeSep := cs,
          stack := b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 166, codeSep := cs,
          stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altS, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      step1_smallInt _ 1 rfl hactE (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 5 (by decide)]; rfl)
    have h152 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 166, codeSep := cs,
        stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 6 (by decide)]; rfl) rfl
    have h153 := runsTo_until_exit
      { ops := m2v2FnOps_84, ip := 167, codeSep := cs,
        stack := encodeScriptNum 1 :: b :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
        altStack := altS, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      145 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only; rw [ops84_c4 7 (by decide)]; rfl) rfl rfl (by rw [h1_enc]; decide)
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
        { ops := m2v2FnOps_84, ip := 152, codeSep := cs,
          stack := encodeBool true :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 32 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: .loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h139_142 : RunsTo 4
          { ops := m2v2FnOps_84, ip := 153, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 157, codeSep := cs,
            stack := encodeBool false :: ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 33 (by decide)]; rfl)
        apply rt_size hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 34 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 35 (by decide)]; rfl)
        apply rt_gt hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 36 (by decide)]; rfl) hf1 hf1
        exact runsTo_refl _
      have h143 := runsTo_if_enter
        { ops := m2v2FnOps_84, ip := 157, codeSep := cs,
          stack := encodeBool false :: ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool false) _ rfl hactIf (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 37 (by decide)]; rfl) rfl
      have h144_145 := runsTo_skip_inactive_ctrl
        { ops := m2v2FnOps_84, ip := 158, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond false :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 [] [] (.cond false :: .cond true :: .loop 145 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_add _ 158 1 1 _ _ _
          (skipCtrlRun_one m2v2FnOps_84 158 .opCat [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 38 (by decide)]; rfl) rfl)
          (skipCtrlRun_one m2v2FnOps_84 159 (.push .op0 ByteArray.empty) [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 39 (by decide)]; rfl) rfl))
      have h146 := runsTo_else
        { ops := m2v2FnOps_84, ip := 160, codeSep := cs,
          stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := altOut, controlStack := .cond false :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.cond true :: .loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 0 (by decide)]; rfl) rfl
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h147_148 : RunsTo 2
          { ops := m2v2FnOps_84, ip := 161, codeSep := cs,
            stack := ByteArray.mk #[0x81] :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 163, codeSep := cs,
            stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_toAlt hactIn (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 1 (by decide)]; rfl)
        apply rt_smallInt 1 hactIn (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 2 (by decide)]; rfl)
        exact runsTo_refl _
      have h149 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 163, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.cond true :: .loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 3 (by decide)]; rfl) rfl
      have h150 := runsTo_else
        { ops := m2v2FnOps_84, ip := 164, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 4 (by decide)]; rfl) rfl
      have h151 := runsTo_skip_inactive_ctrl
        { ops := m2v2FnOps_84, ip := 165, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 [] [] (.cond false :: .loop 145 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one m2v2FnOps_84 165 (.opSmallInt 1) [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 5 (by decide)]; rfl) rfl)
      have h152 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 166, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 6 (by decide)]; rfl) rfl
      have h153 := runsTo_until_exit
        { ops := m2v2FnOps_84, ip := 167, codeSep := cs,
          stack := encodeScriptNum 1 :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := ByteArray.mk #[0x81] :: altOut, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        145 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only; rw [ops84_c4 7 (by decide)]; rfl) rfl rfl (by rw [h1_enc]; decide)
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
        { ops := m2v2FnOps_84, ip := 152, codeSep := cs,
          stack := encodeBool true :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 32 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: .loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h139_142 : RunsTo 4
          { ops := m2v2FnOps_84, ip := 153, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 157, codeSep := cs,
            stack := encodeBool true :: c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
        apply rt_fromAlt hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 33 (by decide)]; rfl)
        apply rt_size hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 34 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 35 (by decide)]; rfl)
        apply rt_gt hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 36 (by decide)]; rfl) (fitsNum_small c.size (by omega)) hf1
        have hgt1 : decide (Int.ofNat c.size > Int.ofNat 1) = true := by
          simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
        rw [hgt1]; exact runsTo_refl _
      have h143 := runsTo_if_enter
        { ops := m2v2FnOps_84, ip := 157, codeSep := cs,
          stack := encodeBool true :: c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hactIf (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 37 (by decide)]; rfl) rfl
      have hactIn : executionIsActive (.cond true :: .cond true :: .loop 145 false :: ctrl) = true := by simp [executionIsActive, hact]
      have hcatSz : (buf ++ c).data.size ≤ 10000 := by
        change (buf ++ c).size ≤ 10000; rw [ba_size_append'']; omega
      have h144_145 : RunsTo 2
          { ops := m2v2FnOps_84, ip := 158, codeSep := cs,
            stack := c :: buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 160, codeSep := cs,
            stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactIn (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 38 (by decide)]; rfl) hcatSz
        apply rt_push .op0 ByteArray.empty hcfg hactIn (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 39 (by decide)]; rfl) (by decide) (by decide)
        exact runsTo_refl _
      have h146 := runsTo_else
        { ops := m2v2FnOps_84, ip := 160, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.cond true :: .loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 0 (by decide)]; rfl) rfl
      have h147_148 := runsTo_skip_inactive_ctrl
        { ops := m2v2FnOps_84, ip := 161, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 [] [] (.cond false :: .cond true :: .loop 145 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_add _ 161 1 1 _ _ _
          (skipCtrlRun_one m2v2FnOps_84 161 .opToAltStack [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 1 (by decide)]; rfl) rfl)
          (skipCtrlRun_one m2v2FnOps_84 162 (.opSmallInt 1) [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 2 (by decide)]; rfl) rfl))
      have h149 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 163, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.cond true :: .loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 3 (by decide)]; rfl) rfl
      have h150 := runsTo_else
        { ops := m2v2FnOps_84, ip := 164, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond true :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 4 (by decide)]; rfl) rfl
      have h151 := runsTo_skip_inactive_ctrl
        { ops := m2v2FnOps_84, ip := 165, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        1 [] [] (.cond false :: .loop 145 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one m2v2FnOps_84 165 (.opSmallInt 1) [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 5 (by decide)]; rfl) rfl)
      have h152 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 166, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .cond false :: .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        false (.loop 145 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 6 (by decide)]; rfl) rfl
      have h153 := runsTo_until_continue
        { ops := m2v2FnOps_84, ip := 167, codeSep := cs,
          stack := ByteArray.empty :: (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
          altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        145 ctrl ByteArray.empty _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
        (by dsimp only; rw [ops84_c4 7 (by decide)]; rfl) rfl rfl rfl
      have hIter : RunsTo 22
          { ops := m2v2FnOps_84, ip := 146, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := c :: (cs' ++ ByteArray.mk #[0x81] :: altOut), controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 146, codeSep := cs,
            stack := (buf ++ c) :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 :: encodeScriptNum (Int.ofNat target) :: tailStk,
            altStack := cs' ++ ByteArray.mk #[0x81] :: altOut, controlStack := .loop 145 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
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

private theorem fn84_climb_inner_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sibs cur : ByteArray) (nodeIdx : Nat) (tailStk alt : List ByteArray)
    (hnodeGe2 : 2 ≤ nodeIdx) (hnodeLt : nodeIdx < 2 ^ 30)
    (hsibsGe32 : 32 ≤ sibs.size) (hcurSz : cur.size = 32) :
    let sib := sibs.extract 0 32
    let sibRem := sibs.extract 32 sibs.size
    let cur' := WhirD13Spec.merkleParent nodeIdx cur sib
    let s1 : VmState := {
      ops := m2v2FnOps_84, ip := 213, codeSep := cs,
      stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: tailStk,
      altStack := alt, controlStack := .loop 212 false :: ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    RunsTo 22 s1
      (if nodeIdx / 2 = 1 then
        { s1 with ip := 235, controlStack := ctrl, stack := sibRem :: encodeScriptNum 1 :: cur' :: tailStk }
      else
        { s1 with ip := 213, stack := sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk }) := by
  intro sib sibRem cur' s1
  have hactL : executionIsActive (.loop 212 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hsibSz : sib.size = 32 := by dsimp [sib]; rw [ba_size_extract sibs 0 32 (by decide)]; omega
  have hfn := fitsNum_small nodeIdx (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfn2 := fitsNum_small (nodeIdx / 2) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfsub := fitsNum_small (nodeIdx / 2 - 1) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hf32 := fitsNum_small 32 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf1 := fitsNum_small 1 (by decide)
  -- 199..207 (9 ops): 32, SPLIT, 3, ROLL, ROT, 3, PICK, 2, MOD
  have hPre : RunsTo 9 s1
      { s1 with
        ip := 222,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 13 (by decide)]; rfl) (by decide) (by decide)
    rw [← encodeScriptNum_32]
    apply rt_split hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 14 (by decide)]; rfl) hf32 hsibsGe32
    apply rt_smallInt 3 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 15 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 16 (by decide)]; rfl) hf3 rfl
    apply rt_rot hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 17 (by decide)]; rfl)
    apply rt_smallInt 3 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 18 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 19 (by decide)]; rfl) hf3 rfl
    apply rt_smallInt 2 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 20 (by decide)]; rfl)
    apply rt_mod hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 21 (by decide)]; rfl) hfn hf2 (by decide)
      (by rw [tmod_nat_eq]; exact fitsNum_small (nodeIdx % 2) (by omega))
    rw [tmod_nat_eq]; exact runsTo_refl _
  -- 208..212 (5 ops): IF, SWAP, ENDIF, CAT, SHA256
  have hHash : RunsTo 5
      { s1 with
        ip := 222,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      { s1 with ip := 227, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
    have h208 := runsTo_if_enter
      { s1 with
        ip := 222,
        stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      (encodeScriptNum (Int.ofNat (nodeIdx % 2))) _ rfl hactL
      (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 22 (by decide)]; rfl) rfl
    rw [toBool_encodeScriptNum_nat] at h208
    by_cases hodd : nodeIdx % 2 = 1
    · have hd : decide (nodeIdx % 2 ≠ 0) = true := by simp only [decide_eq_true_eq]; omega
      rw [hd] at h208
      have hactIf : executionIsActive (.cond true :: .loop 212 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h209 : RunsTo 1
          { s1 with
            ip := 223,
            stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
            controlStack := .cond true :: .loop 212 false :: ctrl }
          { s1 with
            ip := 224,
            stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
            controlStack := .cond true :: .loop 212 false :: ctrl } :=
        step1_swap _ _ _ _ rfl hactIf (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 23 (by decide)]; rfl) rfl
      have h210 := runsTo_endif
        { s1 with
          ip := 224,
          stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond true :: .loop 212 false :: ctrl }
        true (.loop 212 false :: ctrl) rfl (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 24 (by decide)]; rfl) rfl
      have hcur' : cur' = Sha256.sha256 (sib ++ cur) := by
        dsimp only [cur', WhirD13Spec.merkleParent]
        rw [show (nodeIdx % 2 == 0) = false from by rw [hodd]; rfl]; rfl
      have hcatSz : (sib ++ cur).data.size ≤ 10000 := by change (sib ++ cur).size ≤ 10000; rw [ba_size_append'', hsibSz, hcurSz]; decide
      have h211_212 : RunsTo 2
          { s1 with ip := 225, stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
          { s1 with ip := 227, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
        rw [hcur']
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 25 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 26 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h208 h209) h210) h211_212)
    · have heven : nodeIdx % 2 = 0 := by omega
      have hd : decide (nodeIdx % 2 ≠ 0) = false := by rw [heven]; decide
      rw [hd] at h208
      have h209 := runsTo_skip_inactive_ctrl
        { s1 with
          ip := 223,
          stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond false :: .loop 212 false :: ctrl }
        1 [] [] (.cond false :: .loop 212 false :: ctrl) rfl (by simp [executionIsActive]) rfl
        (skipCtrlRun_one m2v2FnOps_84 223 .opSwap [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 23 (by decide)]; rfl) rfl)
      have h210 := runsTo_endif
        { s1 with
          ip := 224,
          stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk,
          controlStack := .cond false :: .loop 212 false :: ctrl }
        false (.loop 212 false :: ctrl) rfl (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 24 (by decide)]; rfl) rfl
      have hcur' : cur' = Sha256.sha256 (cur ++ sib) := by
        dsimp only [cur', WhirD13Spec.merkleParent]
        rw [show (nodeIdx % 2 == 0) = true from by rw [heven]; rfl]; rfl
      have hcatSz : (cur ++ sib).data.size ≤ 10000 := by change (cur ++ sib).size ≤ 10000; rw [ba_size_append'', hsibSz, hcurSz]; decide
      have h211_212 : RunsTo 2
          { s1 with ip := 225, stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
          { s1 with ip := 227, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk } := by
        rw [hcur']
        apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
        apply rt_cat hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 25 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 26 (by decide)]; rfl)
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h208 h209) h210) h211_212)
  -- 213..219 (7 ops): ROT, 1, RSHIFTNUM, ROT, OVER, 1SUB, NOT
  have hPost : RunsTo 7
      { s1 with ip := 227, stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: tailStk }
      { s1 with
        ip := 234,
        stack := encodeBool ((nodeIdx / 2 - 1) == 0) :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_rot hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 27 (by decide)]; rfl)
    apply rt_smallInt 1 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 28 (by decide)]; rfl)
    apply rt_rshift hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 29 (by decide)]; rfl) hfn hf1 (Int.natCast_nonneg _)
      (by rw [fdiv_nat_eq]; exact hfn2)
    rw [fdiv_nat_eq]
    apply rt_rot hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 30 (by decide)]; rfl)
    apply rt_over hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 31 (by decide)]; rfl)
    have hsubEq : Int.ofNat (nodeIdx / 2) - 1 = Int.ofNat (nodeIdx / 2 - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    apply rt_1sub hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 32 (by decide)]; rfl) hfn2 (by rw [hsubEq]; exact hfsub)
    rw [hsubEq]
    apply rt_not hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 33 (by decide)]; rfl) hfsub
    rw [encodeNotInt_nat']; exact runsTo_refl _
  have hBody := runsTo_trans (runsTo_trans hPre hHash) hPost
  by_cases hdone : nodeIdx / 2 = 1
  · simp only [hdone, ↓reduceIte]
    have hbeq : ((nodeIdx / 2 - 1) == 0) = true := by rw [hdone]; rfl
    rw [hbeq, hdone] at hBody
    have h220 := runsTo_until_exit
      { s1 with ip := 234, stack := encodeBool true :: sibRem :: encodeScriptNum 1 :: cur' :: tailStk }
      212 ctrl (encodeBool true) _ rfl hact
      (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 34 (by decide)]; rfl) rfl rfl (by decide)
    exact rt_cast_cost (by decide) (runsTo_trans hBody h220)
  · simp only [hdone, ↓reduceIte]
    have hbeq : ((nodeIdx / 2 - 1) == 0) = false := by simp [BEq.beq]; omega
    rw [hbeq] at hBody
    have h220 := runsTo_until_continue
      { s1 with ip := 234, stack := encodeBool false :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: tailStk }
      212 ctrl (encodeBool false) _ rfl hact
      (by dsimp only [s1]; rw [m2v2FnOps_84_size]; omega) (by dsimp only [s1]; rw [ops84_c5 34 (by decide)]; rfl) rfl rfl (by decide)
    exact rt_cast_cost (by decide) (runsTo_trans hBody h220)

private theorem fn84_climb_inner_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tailStk alt : List ByteArray) :
    ∀ (d : Nat) (sibs cur : ByteArray) (nodeIdx : Nat),
      1 ≤ d → d ≤ 28 → 2 ^ d ≤ nodeIdx → nodeIdx < 2 ^ (d + 1) →
      32 * d ≤ sibs.size → cur.size = 32 →
      let (sibs', cur') := merkleHeapClimb d sibs nodeIdx cur
      RunsTo (22 * d)
        { ops := m2v2FnOps_84, ip := 213, codeSep := cs,
          stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: tailStk,
          altStack := alt, controlStack := .loop 212 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 235, codeSep := cs,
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
    have hstep := fn84_climb_inner_step tx idx cfg hcfg fn cs ctrl hact sibs cur nodeIdx tailStk alt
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

private theorem fn84_climb_d_pos (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (d curIdx lvl target height : Nat) (cur sibs tailBlob : ByteArray)
    (pendStk alt : List ByteArray)
    (hd1 : 1 ≤ d) (hd28 : d ≤ 28) (hlvl : lvl + d ≤ 28) (hidx : curIdx < 2 ^ 28)
    (hsibs : 32 * d ≤ sibs.size) (hcur : cur.size = 32) :
    let (sibs1, cur1) := merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur
    RunsTo (32 + 22 * d)
      { ops := m2v2FnOps_84, ip := 187, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat lvl) :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 241, codeSep := cs,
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
      { ops := m2v2FnOps_84, ip := 187, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat lvl) :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 199, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) ::
                 encodeScriptNum (Int.ofNat (lvl + d)) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 27 (by decide)]; rfl)
    apply rt_smallInt 5 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 28 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 29 (by decide)]; rfl) hf5 rfl
    apply rt_add hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 30 (by decide)]; rfl) hfD hfL (by rw [ofNat_add_eq]; exact hfLD)
    rw [ofNat_add_eq, Nat.add_comm d lvl]
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 31 (by decide)]; rfl)
    apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 32 (by decide)]; rfl)
    apply rt_smallInt 5 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 33 (by decide)]; rfl)
    apply rt_pick hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 34 (by decide)]; rfl) hf5 rfl
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 35 (by decide)]; rfl)
    apply rt_rshift hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 36 (by decide)]; rfl) hfIdx hfD (Int.natCast_nonneg _)
      (by rw [fdiv_nat_eq]; exact hfIdxD)
    rw [fdiv_nat_eq]
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 37 (by decide)]; rfl)
    apply rt_smallInt 1 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 38 (by decide)]; rfl)
    exact runsTo_refl _
  -- 185..198 (14 ops): SWAP, LSHIFTNUM, DUP, 6, ROLL, SWAP, MOD, ADD, 3, ROLL, SWAP, 4, ROLL, BEGIN
  have h185_198 : RunsTo 14
      { ops := m2v2FnOps_84, ip := 199, codeSep := cs,
        stack := encodeScriptNum 1 :: encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) ::
                 encodeScriptNum (Int.ofNat (lvl + d)) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 213, codeSep := cs,
        stack := sibs :: encodeScriptNum (Int.ofNat (2 ^ d + curIdx % 2 ^ d)) :: cur ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .loop 212 false :: .cond true :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) (by decide)
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 39 (by decide)]; rfl)
    have h1mul : Int.ofNat 1 * Int.ofNat (2 ^ d) = Int.ofNat (2 ^ d) := by
      simp only [Int.ofNat_eq_natCast]; omega
    apply rt_lshift hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 0 (by decide)]; rfl) hf1 hfD (by omega)
      (by rw [h1mul]; exact hf2d)
    rw [h1mul]
    apply rt_dup hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 1 (by decide)]; rfl)
    apply rt_smallInt 6 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 2 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 3 (by decide)]; rfl) hf6 rfl
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 4 (by decide)]; rfl)
    apply rt_mod hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 5 (by decide)]; rfl) hfIdx hf2d
      (by simp only [Int.ofNat_eq_natCast]; omega) (by rw [tmod_nat_eq]; exact hfMod)
    rw [tmod_nat_eq]
    apply rt_add hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 6 (by decide)]; rfl) hf2d hfMod
      (by rw [ofNat_add_eq]; exact hfNode)
    rw [ofNat_add_eq]
    apply rt_smallInt 3 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 7 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 8 (by decide)]; rfl) hf3 rfl
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 9 (by decide)]; rfl)
    apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 10 (by decide)]; rfl)
    apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 11 (by decide)]; rfl) hf4 rfl
    exact runsTo_begin _ rfl hactIf (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c5 12 (by decide)]; rfl)
  -- 199..220: inner climb loop (22 * d steps)
  have hInner := fn84_climb_inner_loop tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf
    (encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk)
    alt d sibs cur (2 ^ d + curIdx % 2 ^ d) hd1 hd28 (by omega)
    (by have := Nat.mod_lt curIdx h2dPos; rw [Nat.pow_succ]; omega) hsibs hcur
  -- 221..226 (6 ops): SWAP, DROP, SWAP, ELSE, skip(DROP), ENDIF
  let res := merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur
  have h221_223 : RunsTo 3
      { ops := m2v2FnOps_84, ip := 235, codeSep := cs,
        stack := res.1 :: encodeScriptNum 1 :: res.2 ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 238, codeSep := cs,
        stack := res.2 :: res.1 ::
                 encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 35 (by decide)]; rfl)
    apply rt_drop hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 36 (by decide)]; rfl)
    apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 37 (by decide)]; rfl)
    exact runsTo_refl _
  have h224 := runsTo_else
    { ops := m2v2FnOps_84, ip := 238, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c5 38 (by decide)]; rfl) rfl
  have h225 := runsTo_skip_inactive_ctrl
    { ops := m2v2FnOps_84, ip := 239, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    1 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl
    (skipCtrlRun_one m2v2FnOps_84 239 .opDrop [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 39 (by decide)]; rfl) rfl)
  have h226 := runsTo_endif
    { ops := m2v2FnOps_84, ip := 240, codeSep := cs,
      stack := res.2 :: res.1 ::
               encodeScriptNum (Int.ofNat (curIdx / 2 ^ d)) :: encodeScriptNum (Int.ofNat (lvl + d)) ::
               encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStk,
      altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 0 (by decide)]; rfl) rfl
  exact rt_cast_cost (by omega)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h173_184 h185_198) hInner) h221_223) h224) h225) h226)

private def topPendLvlOf (height : Nat) : List (Nat × ByteArray) → Nat
  | [] => height + 1
  | (l, _) :: _ => l

private theorem fn84_merge_check (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (cur1 sibs1 tailBlob root32 : ByteArray) (idx1 lvl1 target height : Nat)
    (pend : List (Nat × ByteArray)) (rest alt : List ByteArray)
    (hcur1 : cur1.size = 32) (hidx1 : idx1 < 2 ^ 28) (hlvlH : lvl1 ≤ height) (hH : height ≤ 28)
    (hpend : ∀ p ∈ pend, p.1 ≤ 28 ∧ p.2.size = 32) :
    RunsTo 26
      { ops := m2v2FnOps_84, ip := 241, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if lvl1 = topPendLvlOf height pend then
        match (generalizing := false) pend with
        | [] => { ops := m2v2FnOps_84, ip := 267, codeSep := cs,
                  stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pend,
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        | (_, pHash) :: pend' =>
          { ops := m2v2FnOps_84, ip := 267, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                     encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                     tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      else
        { ops := m2v2FnOps_84, ip := 267, codeSep := cs,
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
      { ops := m2v2FnOps_84, ip := 241, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 246, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat lvl1 = Int.ofNat topPendLvl)) ::
                 cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hpendHead with ⟨tailP, hpeq⟩
    rw [hpeq]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 1 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 2 (by decide)]; rfl) hf3 rfl
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 3 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 4 (by decide)]; rfl) hf8 rfl
    apply rt_numEq hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 5 (by decide)]; rfl) hfL htopFit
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
        { ops := m2v2FnOps_84, ip := 246, codeSep := cs,
          stack := encodeBool true :: cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                   encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest ((pLvl, pHash) :: pend'),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 6 (by decide)]; rfl) rfl
      have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
      have hcatSz : (pHash ++ cur1).data.size ≤ 10000 := by change (pHash ++ cur1).size ≤ 10000; rw [ba_size_append'', hpSz, hcur1]; decide
      have h233_240 : RunsTo 8
          { ops := m2v2FnOps_84, ip := 247, codeSep := cs,
            stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     encodeScriptNum (Int.ofNat pLvl) :: pHash :: pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 255, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
        apply rt_smallInt 7 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 7 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 8 (by decide)]; rfl) hf7 rfl
        apply rt_drop hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 9 (by decide)]; rfl)
        apply rt_smallInt 7 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 10 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 11 (by decide)]; rfl) hf7 rfl
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 12 (by decide)]; rfl)
        apply rt_cat hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 13 (by decide)]; rfl) hcatSz
        apply rt_sha256 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 14 (by decide)]; rfl)
        exact runsTo_refl _
      have h241_251 : RunsTo 11
          { ops := m2v2FnOps_84, ip := 255, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 266, codeSep := cs,
            stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                     encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                     tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
            altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
        apply rt_rot hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 15 (by decide)]; rfl)
        apply rt_smallInt 1 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 16 (by decide)]; rfl)
        apply rt_rshift hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 17 (by decide)]; rfl) hfIdx hf1 (Int.natCast_nonneg _)
          (by rw [fdiv_nat_eq]; exact hfIdx2)
        rw [fdiv_nat_eq]
        apply rt_smallInt 3 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 18 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 19 (by decide)]; rfl) hf3 rfl
        apply rt_1add hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 20 (by decide)]; rfl) hfL
          (by rw [ofNat_add1_eq]; exact hfL1)
        rw [ofNat_add1_eq]
        apply rt_swap hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 21 (by decide)]; rfl)
        apply rt_smallInt 3 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 22 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 23 (by decide)]; rfl) hf3 rfl
        apply rt_smallInt 3 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 24 (by decide)]; rfl)
        apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 25 (by decide)]; rfl) hf3 rfl
        exact runsTo_refl _
      have h252 := runsTo_endif
        { ops := m2v2FnOps_84, ip := 266, codeSep := cs,
          stack := Sha256.sha256 (pHash ++ cur1) :: sibs1 :: encodeScriptNum (Int.ofNat (idx1 / 2)) ::
                   encodeScriptNum (Int.ofNat (lvl1 + 1)) :: encodeScriptNum (Int.ofNat target) ::
                   tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend',
          altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 26 (by decide)]; rfl) rfl
      dsimp only; rw [← hm]
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h227_231 h232) h233_240) h241_251) h252)
  · simp only [hm, ↓reduceIte]
    have hd : decide (Int.ofNat lvl1 = Int.ofNat topPendLvl) = false := by
      simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
    rw [hd] at h227_231
    have h232 := runsTo_if_enter
      { ops := m2v2FnOps_84, ip := 246, codeSep := cs,
        stack := encodeBool false :: cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 6 (by decide)]; rfl) rfl
    have hskip233_251 : skipCtrlRun m2v2FnOps_84 247 19 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 7 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 8 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 9 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 10 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 11 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 12 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 13 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 14 (by decide)]; rfl⟩
      | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 15 (by decide)]; rfl⟩
      | 9 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 16 (by decide)]; rfl⟩
      | 10 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 17 (by decide)]; rfl⟩
      | 11 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 18 (by decide)]; rfl⟩
      | 12 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 19 (by decide)]; rfl⟩
      | 13 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 20 (by decide)]; rfl⟩
      | 14 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 21 (by decide)]; rfl⟩
      | 15 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 22 (by decide)]; rfl⟩
      | 16 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 23 (by decide)]; rfl⟩
      | 17 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 24 (by decide)]; rfl⟩
      | 18 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 25 (by decide)]; rfl⟩
      | _ + 19 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 247, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      19 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip233_251
    have h252 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 266, codeSep := cs,
        stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat lvl1) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 26 (by decide)]; rfl) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h227_231 h232) hSkip) h252)

private theorem skip84_173_223 : skipCtrlRun m2v2FnOps_84 187 51 [] = some [] := by
  have h173_197 : skipCtrlRun m2v2FnOps_84 187 25 [] = some [] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 27 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 28 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 29 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 30 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 31 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 32 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 33 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 34 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 35 (by decide)]; rfl⟩
    | 9 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 36 (by decide)]; rfl⟩
    | 10 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 37 (by decide)]; rfl⟩
    | 11 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 38 (by decide)]; rfl⟩
    | 12 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 39 (by decide)]; rfl⟩
    | 13 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 0 (by decide)]; rfl⟩
    | 14 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 1 (by decide)]; rfl⟩
    | 15 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 2 (by decide)]; rfl⟩
    | 16 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 3 (by decide)]; rfl⟩
    | 17 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 4 (by decide)]; rfl⟩
    | 18 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 5 (by decide)]; rfl⟩
    | 19 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 6 (by decide)]; rfl⟩
    | 20 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 7 (by decide)]; rfl⟩
    | 21 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 8 (by decide)]; rfl⟩
    | 22 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 9 (by decide)]; rfl⟩
    | 23 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 10 (by decide)]; rfl⟩
    | 24 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 11 (by decide)]; rfl⟩
    | _ + 25 => omega
  have h198 := skipCtrlRun_one m2v2FnOps_84 212 .opBegin [] [.loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 12 (by decide)]; rfl) rfl
  have h199_207 : skipCtrlRun m2v2FnOps_84 213 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 13 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 14 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 15 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 16 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 17 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 18 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 19 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 20 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 21 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h208 := skipCtrlRun_one m2v2FnOps_84 222 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 22 (by decide)]; rfl) rfl
  have h209 := skipCtrlRun_one m2v2FnOps_84 223 .opSwap [.cond false, .loop 0 true] [.cond false, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 23 (by decide)]; rfl) rfl
  have h210 := skipCtrlRun_one m2v2FnOps_84 224 .opEndIf [.cond false, .loop 0 true] [.loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 24 (by decide)]; rfl) rfl
  have h211_219 : skipCtrlRun m2v2FnOps_84 225 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 25 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 26 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 27 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 28 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 29 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 30 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 31 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 32 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 33 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h220 := skipCtrlRun_one m2v2FnOps_84 234 .opUntil [.loop 0 true] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 34 (by decide)]; rfl) rfl
  have h221_223 : skipCtrlRun m2v2FnOps_84 235 3 [] = some [] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 35 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 36 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c5 37 (by decide)]; rfl⟩
    | _ + 3 => omega
  exact skipCtrlRun_add _ 187 25 26 _ _ _ h173_197 (skipCtrlRun_add _ 212 1 25 _ _ _ h198
    (skipCtrlRun_add _ 213 9 16 _ _ _ h199_207 (skipCtrlRun_add _ 222 1 15 _ _ _ h208
      (skipCtrlRun_add _ 223 1 14 _ _ _ h209 (skipCtrlRun_add _ 224 1 13 _ _ _ h210
        (skipCtrlRun_add _ 225 9 4 _ _ _ h211_219 (skipCtrlRun_add _ 234 1 3 _ _ _ h220 h221_223)))))))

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

private theorem skip84_162_258 : skipCtrlRun m2v2FnOps_84 176 97 [] = some [] := by
  have h162 := skipCtrlRun_one m2v2FnOps_84 176 .opBegin [] [.loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 16 (by decide)]; rfl) rfl
  have h163_171 : skipCtrlRun m2v2FnOps_84 177 9 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 17 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 18 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 19 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 20 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 21 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 22 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 23 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 24 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c4 25 (by decide)]; rfl⟩
    | _ + 9 => omega
  have h172 := skipCtrlRun_one m2v2FnOps_84 186 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 26 (by decide)]; rfl) rfl
  have h173_223 := skipCtrlRun_lift m2v2FnOps_84 187 51 [] [] [.cond false, .loop 0 true] skip84_173_223
  have h224 := skipCtrlRun_one m2v2FnOps_84 238 .opElse [.cond false, .loop 0 true] [.cond true, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 38 (by decide)]; rfl) rfl
  have h225 := skipCtrlRun_one m2v2FnOps_84 239 .opDrop [.cond true, .loop 0 true] [.cond true, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c5 39 (by decide)]; rfl) rfl
  have h226 := skipCtrlRun_one m2v2FnOps_84 240 .opEndIf [.cond true, .loop 0 true] [.loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 0 (by decide)]; rfl) rfl
  have h227_231 : skipCtrlRun m2v2FnOps_84 241 5 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 1 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 2 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 3 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 4 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 5 (by decide)]; rfl⟩
    | _ + 5 => omega
  have h232 := skipCtrlRun_one m2v2FnOps_84 246 .opIf [.loop 0 true] [.cond false, .loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 6 (by decide)]; rfl) rfl
  have h233_251 : skipCtrlRun m2v2FnOps_84 247 19 [.cond false, .loop 0 true] = some [.cond false, .loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 7 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 8 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 9 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 10 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 11 (by decide)]; rfl⟩
    | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 12 (by decide)]; rfl⟩
    | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 13 (by decide)]; rfl⟩
    | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 14 (by decide)]; rfl⟩
    | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 15 (by decide)]; rfl⟩
    | 9 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 16 (by decide)]; rfl⟩
    | 10 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 17 (by decide)]; rfl⟩
    | 11 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 18 (by decide)]; rfl⟩
    | 12 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 19 (by decide)]; rfl⟩
    | 13 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 20 (by decide)]; rfl⟩
    | 14 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 21 (by decide)]; rfl⟩
    | 15 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 22 (by decide)]; rfl⟩
    | 16 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 23 (by decide)]; rfl⟩
    | 17 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 24 (by decide)]; rfl⟩
    | 18 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 25 (by decide)]; rfl⟩
    | _ + 19 => omega
  have h252 := skipCtrlRun_one m2v2FnOps_84 266 .opEndIf [.cond false, .loop 0 true] [.loop 0 true] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 26 (by decide)]; rfl) rfl
  have h253_257 : skipCtrlRun m2v2FnOps_84 267 5 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl; intro j hj
    match j with
    | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 27 (by decide)]; rfl⟩
    | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 28 (by decide)]; rfl⟩
    | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 29 (by decide)]; rfl⟩
    | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 30 (by decide)]; rfl⟩
    | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c6 31 (by decide)]; rfl⟩
    | _ + 5 => omega
  have h258 := skipCtrlRun_one m2v2FnOps_84 272 .opUntil [.loop 0 true] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 32 (by decide)]; rfl) rfl
  exact skipCtrlRun_add _ 176 1 96 _ _ _ h162 (skipCtrlRun_add _ 177 9 87 _ _ _ h163_171
    (skipCtrlRun_add _ 186 1 86 _ _ _ h172 (skipCtrlRun_add _ 187 51 35 _ _ _ h173_223
      (skipCtrlRun_add _ 238 1 34 _ _ _ h224 (skipCtrlRun_add _ 239 1 33 _ _ _ h225
        (skipCtrlRun_add _ 240 1 32 _ _ _ h226 (skipCtrlRun_add _ 241 5 27 _ _ _ h227_231
          (skipCtrlRun_add _ 246 1 26 _ _ _ h232 (skipCtrlRun_add _ 247 19 7 _ _ _ h233_251
            (skipCtrlRun_add _ 266 1 6 _ _ _ h252 (skipCtrlRun_add _ 267 5 1 _ _ _ h253_257 h258)))))))))))

private theorem fn84_climb_outer_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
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
          { ops := m2v2FnOps_84, ip := 177, codeSep := cs,
            stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend,
            altStack := alt, controlStack := .loop 176 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 273, codeSep := cs,
            stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pendF,
            altStack := alt, controlStack := ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 176 false :: ctrl) = true := by simp [executionIsActive, hact]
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
            { ops := m2v2FnOps_84, ip := 177, codeSep := cs,
              stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_84, ip := 186, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat d) ::
                       cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          rcases hpendHead with ⟨tailP, hpeq⟩
          rw [hpeq]
          apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
          apply rt_smallInt 4 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 17 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 18 (by decide)]; rfl) hf4 rfl
          apply rt_smallInt 8 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 19 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 20 (by decide)]; rfl) hf8 rfl
          apply rt_min hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 21 (by decide)]; rfl) hfT htopFit
          rw [hminEq]
          apply rt_smallInt 4 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 22 (by decide)]; rfl)
          apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 23 (by decide)]; rfl) hf4 rfl
          apply rt_sub hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 24 (by decide)]; rfl) hfStop hfL (by rw [hsubEq]; exact hfD)
          rw [hsubEq]
          apply rt_dup hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 25 (by decide)]; rfl)
          exact runsTo_refl _
        have h172 := runsTo_if_enter
          { ops := m2v2FnOps_84, ip := 186, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat d) :: encodeScriptNum (Int.ofNat d) ::
                     cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                     encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height root32 rest pend,
            altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          (encodeScriptNum (Int.ofNat d)) _ rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 26 (by decide)]; rfl) rfl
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
            { ops := m2v2FnOps_84, ip := 177, codeSep := cs,
              stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_84, ip := 241, codeSep := cs,
              stack := cur1 :: sibs1 :: encodeScriptNum (Int.ofNat idx1) :: encodeScriptNum (Int.ofNat stop) ::
                       encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                       pendStack height root32 rest pend,
              altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          by_cases hd0 : d = 0
          · simp only [hd0, ↓reduceIte]
            have hstopEq : stop = lvl := by dsimp [d] at hd0; omega
            have hidx1Eq : idx1 = curIdx := by dsimp [idx1]; rw [hd0]; simp
            have hpairEq : pair1 = (sibs, cur) := by dsimp [pair1]; simp [hd0]
            have hdF : decide (d ≠ 0) = false := by rw [hd0]; decide
            rw [hdF] at h172
            have hSkip := runsTo_skip_inactive_ctrl
              { ops := m2v2FnOps_84, ip := 187, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond false :: .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              51 [] [] (.cond false :: .loop 176 false :: ctrl) rfl (by simp [executionIsActive]) rfl skip84_173_223
            have h224 := runsTo_else
              { ops := m2v2FnOps_84, ip := 238, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond false :: .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              false (.loop 176 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c5 38 (by decide)]; rfl) rfl
            have hactE : executionIsActive (.cond true :: .loop 176 false :: ctrl) = true := by simp [executionIsActive, hact]
            have h225 : RunsTo 1
                { ops := m2v2FnOps_84, ip := 239, codeSep := cs,
                  stack := encodeScriptNum (Int.ofNat d) :: cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                  altStack := alt, controlStack := .cond true :: .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := m2v2FnOps_84, ip := 240, codeSep := cs,
                  stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                  altStack := alt, controlStack := .cond true :: .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
              step1_drop _ _ _ rfl hactE (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c5 39 (by decide)]; rfl) rfl
            have h226 := runsTo_endif
              { ops := m2v2FnOps_84, ip := 240, codeSep := cs,
                stack := cur :: sibs :: encodeScriptNum (Int.ofNat curIdx) :: encodeScriptNum (Int.ofNat lvl) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
                altStack := alt, controlStack := .cond true :: .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              true (.loop 176 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 0 (by decide)]; rfl) rfl
            rw [show cur1 = cur from congrArg Prod.snd hpairEq, show sibs1 = sibs from congrArg Prod.fst hpairEq, hidx1Eq, hstopEq]
            exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h163_171 h172) hSkip) h224) h225) h226)
          · simp only [hd0, ↓reduceIte]
            have hdT : decide (d ≠ 0) = true := by simp only [decide_eq_true_eq]; exact hd0
            rw [hdT] at h172
            have hld : lvl + d = stop := by dsimp [d]; omega
            have hPos := fn84_climb_d_pos tx idx cfg hcfg fn cs (.loop 176 false :: ctrl) hactL
              d curIdx lvl target height cur sibs tailBlob (pendStack height root32 rest pend) alt
              (by omega) (by dsimp [d, stop]; omega) (by rw [hld]; dsimp [stop]; omega) hidx28 (by omega) hcurSz
            have hpairEq : pair1 = merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur := by dsimp [pair1]; simp [hd0]
            rw [hld] at hPos
            rw [show cur1 = (merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur).2 from congrArg Prod.snd hpairEq,
                show sibs1 = (merkleHeapClimb d sibs (2 ^ d + curIdx % 2 ^ d) cur).1 from congrArg Prod.fst hpairEq]
            exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans h163_171 h172) hPos)
        -- Merge check (ops 227..252, 26 steps)
        have hMerge := fn84_merge_check tx idx cfg hcfg fn cs (.loop 176 false :: ctrl) hactL
          cur1 sibs1 tailBlob root32 idx1 stop target height pend rest alt
          hcur1Sz hidx1_28 (by dsimp [stop]; omega) hH hpend
        -- Helper for ops 253..258 (4, PICK, 4, PICK, NUMEQUAL, UNTIL)
        have hTailLoop : ∀ (curN sibsN : ByteArray) (idxN lvlN : Nat) (pendN : List (Nat × ByteArray)) (hlvlN : lvlN ≤ 29),
            RunsTo 6
              { ops := m2v2FnOps_84, ip := 267, codeSep := cs,
                stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              (if lvlN = target then
                { ops := m2v2FnOps_84, ip := 273, codeSep := cs,
                  stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pendN,
                  altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               else
                { ops := m2v2FnOps_84, ip := 177, codeSep := cs,
                  stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                           encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                           pendStack height root32 rest pendN,
                  altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
          intro curN sibsN idxN lvlN pendN hlvlN
          have hfLN := fitsNum_small lvlN (by omega)
          have h253_257 : RunsTo 5
              { ops := m2v2FnOps_84, ip := 267, codeSep := cs,
                stack := curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := m2v2FnOps_84, ip := 272, codeSep := cs,
                stack := encodeBool (decide (Int.ofNat target = Int.ofNat lvlN)) ::
                         curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
            apply rt_smallInt 4 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 27 (by decide)]; rfl)
            apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 28 (by decide)]; rfl) hf4 rfl
            apply rt_smallInt 4 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 29 (by decide)]; rfl)
            apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 30 (by decide)]; rfl) hf4 rfl
            apply rt_numEq hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 31 (by decide)]; rfl) hfT hfLN
            exact runsTo_refl _
          by_cases hdone : lvlN = target
          · subst hdone
            simp only [↓reduceIte]
            have hd : decide (Int.ofNat lvlN = Int.ofNat lvlN) = true := by simp
            rw [hd] at h253_257
            have h258 := runsTo_until_exit
              { ops := m2v2FnOps_84, ip := 272, codeSep := cs,
                stack := encodeBool true :: curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat lvlN) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              176 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
              (by dsimp only; rw [ops84_c6 32 (by decide)]; rfl) rfl rfl (by decide)
            exact rt_cast_cost (by decide) (runsTo_trans h253_257 h258)
          · simp only [hdone, ↓reduceIte]
            have hd : decide (Int.ofNat target = Int.ofNat lvlN) = false := by
              simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
            rw [hd] at h253_257
            have h258 := runsTo_until_continue
              { ops := m2v2FnOps_84, ip := 272, codeSep := cs,
                stack := encodeBool false :: curN :: sibsN :: encodeScriptNum (Int.ofNat idxN) :: encodeScriptNum (Int.ofNat lvlN) ::
                         encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                         pendStack height root32 rest pendN,
                altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              176 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
              (by dsimp only; rw [ops84_c6 32 (by decide)]; rfl) rfl rfl (by decide)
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
          change (match merkleClimbTo target height f cur1 sibs1 idx1 stop pend with | none => none | some (curF, sibsF, pendF, cRest) => some (curF, sibsF, pendF, (if d = 0 then 96 else 74 + 22 * d) + cRest)) = some (curF, sibsF, pendF, cClimb) at hres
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

private theorem fn84_climb_guard (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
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
        { ops := m2v2FnOps_84, ip := 168, codeSep := cs,
          stack := sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                   encodeScriptNum (Int.ofNat target) :: leafHash :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 274, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                   encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest pendF,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf4 := fitsNum_small 4 (by decide)
  have hfT := fitsNum_small target (by omega)
  have hf0 := fitsNum_small 0 (by decide)
  -- 154..160 (7 ops): 4, ROLL, 4, PICK, 4, PICK, GREATERTHAN
  have h154_160 : RunsTo 7
      { ops := m2v2FnOps_84, ip := 168, codeSep := cs,
        stack := sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: leafHash :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 175, codeSep := cs,
        stack := encodeBool (decide (Int.ofNat target > Int.ofNat 0)) ::
                 leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 8 (by decide)]; rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 9 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 10 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 11 (by decide)]; rfl) hf4 rfl
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 12 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 13 (by decide)]; rfl) hf4 rfl
    apply rt_gt hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c4 14 (by decide)]; rfl) hfT hf0
    exact runsTo_refl _
  by_cases ht0 : target = 0
  · simp only [ht0, ↓reduceIte]
    subst ht0
    simp only [merkleClimbTo, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    have hd : decide (Int.ofNat 0 > Int.ofNat 0) = false := by decide
    rw [hd] at h154_160
    have h161 := runsTo_if_enter
      { ops := m2v2FnOps_84, ip := 175, codeSep := cs,
        stack := encodeBool false :: leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 15 (by decide)]; rfl) rfl
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 176, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      97 [] [] (.cond false :: ctrl) rfl (by simp [executionIsActive]) rfl skip84_162_258
    have h259 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 273, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum 0 :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 33 (by decide)]; rfl) rfl
    exact ⟨leafIdx, rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans h154_160 h161) hSkip) h259)⟩
  · simp only [ht0, ↓reduceIte]
    have hd : decide (Int.ofNat target > Int.ofNat 0) = true := by
      simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]; omega
    rw [hd] at h154_160
    have h161 := runsTo_if_enter
      { ops := m2v2FnOps_84, ip := 175, codeSep := cs,
        stack := encodeBool true :: leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 15 (by decide)]; rfl) rfl
    have hactIf : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have h162 := runsTo_begin
      { ops := m2v2FnOps_84, ip := 176, codeSep := cs,
        stack := leafHash :: sibsBuf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pend,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rfl hactIf (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c4 16 (by decide)]; rfl)
    obtain ⟨idxF, hLoop⟩ := fn84_climb_outer_loop tx idx cfg hcfg fn cs (.cond true :: ctrl) hactIf
      target height tailBlob root32 rest alt hH htH target leafHash sibsBuf leafIdx 0 pend curF sibsF pendF cClimb
      (by omega) hleafSz hidx hpend hres
    have h259 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 273, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond true :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true ctrl rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c6 33 (by decide)]; rfl) rfl
    exact ⟨idxF, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h154_160 h161) h162) hLoop) h259)⟩

private theorem fn84_leaf_end (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (curF sibsF tailBlob root32 : ByteArray) (idxF target height : Nat)
    (pendF : List (Nat × ByteArray)) (rest alt : List ByteArray)
    (hH : height ≤ 28) (hLastPend : tailBlob.size = 0 → pendF = []) :
    RunsTo 35
      { ops := m2v2FnOps_84, ip := 274, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      (if tailBlob.size = 0 then
        { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
          stack := curF :: sibsF :: root32 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       else
        { ops := m2v2FnOps_84, ip := 47, codeSep := cs,
          stack := sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height root32 rest ((target, curF) :: pendF),
          altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) := by
  have hactL : executionIsActive (.loop 46 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  have hfH := fitsNum_small height (by omega); have hfH1 := fitsNum_small (height + 1) (by omega)
  -- 260..269 (10 ops): 3, ROLL, DROP, 2, ROLL, DROP, 3, PICK, SIZE, NIP
  have h260_269 : RunsTo 10
      { ops := m2v2FnOps_84, ip := 274, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat idxF) :: encodeScriptNum (Int.ofNat target) ::
                 encodeScriptNum (Int.ofNat target) :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 284, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat tailBlob.size) :: curF :: sibsF :: encodeScriptNum (Int.ofNat target) ::
                 tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
    apply rt_smallInt 3 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 34 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 35 (by decide)]; rfl) hf3 rfl
    apply rt_drop hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 36 (by decide)]; rfl)
    apply rt_smallInt 2 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 37 (by decide)]; rfl)
    apply rt_roll hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 38 (by decide)]; rfl) hf2 rfl
    apply rt_drop hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c6 39 (by decide)]; rfl)
    apply rt_smallInt 3 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 0 (by decide)]; rfl)
    apply rt_pick hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 1 (by decide)]; rfl) hf3 rfl
    apply rt_size hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 2 (by decide)]; rfl)
    apply rt_nip hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 3 (by decide)]; rfl)
    exact runsTo_refl _
  have h270 := runsTo_if_enter
    { ops := m2v2FnOps_84, ip := 284, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat tailBlob.size) :: curF :: sibsF :: encodeScriptNum (Int.ofNat target) ::
               tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
      altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (encodeScriptNum (Int.ofNat tailBlob.size)) _ rfl hactL
    (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c7 4 (by decide)]; rfl) rfl
  rw [toBool_encodeScriptNum_nat] at h270
  by_cases htb0 : tailBlob.size = 0
  · simp only [htb0, ↓reduceIte]
    have hpendNil : pendF = [] := hLastPend htb0
    subst hpendNil
    have hd : decide (tailBlob.size ≠ 0) = false := by rw [htb0]; decide
    rw [hd] at h270
    have hskip271_278 : skipCtrlRun m2v2FnOps_84 285 8 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 5 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 6 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 7 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 8 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 9 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 10 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 11 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 12 (by decide)]; rfl⟩
      | _ + 8 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 285, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
        altStack := alt, controlStack := .cond false :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      8 [] [] (.cond false :: .loop 46 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip271_278
    have h279 := runsTo_else
      { ops := m2v2FnOps_84, ip := 293, codeSep := cs,
        stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                 encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
        altStack := alt, controlStack := .cond false :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 46 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c7 13 (by decide)]; rfl) rfl
    have hactE : executionIsActive (.cond true :: .loop 46 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h280_292 : RunsTo 13
        { ops := m2v2FnOps_84, ip := 294, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: encodeScriptNum (Int.ofNat (height + 1)) :: root32 :: rest,
          altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 307, codeSep := cs,
          stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
          altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
      apply rt_smallInt 3 hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 14 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 15 (by decide)]; rfl) hf3 rfl
      apply rt_drop hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 16 (by decide)]; rfl)
      apply rt_smallInt 2 hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 17 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 18 (by decide)]; rfl) hf2 rfl
      apply rt_drop hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 19 (by decide)]; rfl)
      apply rt_smallInt 2 hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 20 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 21 (by decide)]; rfl) hf2 rfl
      apply rt_1add hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 22 (by decide)]; rfl) hfH (by rw [ofNat_add1_eq]; exact hfH1)
      rw [ofNat_add1_eq]
      apply rt_smallInt 3 hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 23 (by decide)]; rfl)
      apply rt_roll hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 24 (by decide)]; rfl) hf3 rfl
      apply rt_numEqVerify hcfg hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 25 (by decide)]; rfl) hfH1 hfH1 rfl
      apply rt_smallInt 1 hactE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 26 (by decide)]; rfl)
      exact runsTo_refl _
    have h293 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 307, codeSep := cs,
        stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
        altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 46 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c7 27 (by decide)]; rfl) rfl
    have h294 := runsTo_until_exit
      { ops := m2v2FnOps_84, ip := 308, codeSep := cs,
        stack := encodeScriptNum 1 :: curF :: sibsF :: root32 :: rest,
        altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      46 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only; rw [ops84_c7 28 (by decide)]; rfl) rfl rfl toBool_one_true
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h260_269 h270) hSkip) h279) h280_292) h293) h294)
  · simp only [htb0, ↓reduceIte]
    have hd : decide (tailBlob.size ≠ 0) = true := by simp only [decide_eq_true_eq]; exact htb0
    rw [hd] at h270
    have hactIf : executionIsActive (.cond true :: .loop 46 false :: ctrl) = true := by simp [executionIsActive, hact]
    have h271_278 : RunsTo 8
        { ops := m2v2FnOps_84, ip := 285, codeSep := cs,
          stack := curF :: sibsF :: encodeScriptNum (Int.ofNat target) :: tailBlob ::
                   encodeScriptNum (Int.ofNat height) :: pendStack height root32 rest pendF,
          altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 293, codeSep := cs,
          stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                   encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
          altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_rot hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 5 (by decide)]; rfl)
      apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 6 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 7 (by decide)]; rfl) hf4 rfl
      apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 8 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 9 (by decide)]; rfl) hf4 rfl
      apply rt_smallInt 4 hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 10 (by decide)]; rfl)
      apply rt_roll hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 11 (by decide)]; rfl) hf4 rfl
      apply rt_push .op0 ByteArray.empty hcfg hactIf (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 12 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_refl _
    have h279 := runsTo_else
      { ops := m2v2FnOps_84, ip := 293, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond true :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      true (.loop 46 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c7 13 (by decide)]; rfl) rfl
    have hskip280_292 : skipCtrlRun m2v2FnOps_84 294 13 [] = some [] := by
      apply skipCtrlRun_nonctrl; intro j hj
      match j with
      | 0 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 14 (by decide)]; rfl⟩
      | 1 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 15 (by decide)]; rfl⟩
      | 2 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 16 (by decide)]; rfl⟩
      | 3 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 17 (by decide)]; rfl⟩
      | 4 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 18 (by decide)]; rfl⟩
      | 5 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 19 (by decide)]; rfl⟩
      | 6 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 20 (by decide)]; rfl⟩
      | 7 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 21 (by decide)]; rfl⟩
      | 8 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 22 (by decide)]; rfl⟩
      | 9 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 23 (by decide)]; rfl⟩
      | 10 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 24 (by decide)]; rfl⟩
      | 11 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 25 (by decide)]; rfl⟩
      | 12 => exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c7 26 (by decide)]; rfl⟩
      | _ + 13 => omega
    have hSkip := runsTo_skip_inactive_ctrl
      { ops := m2v2FnOps_84, ip := 294, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond false :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      13 [] [] (.cond false :: .loop 46 false :: ctrl) rfl (by simp [executionIsActive]) rfl hskip280_292
    have h293 := runsTo_endif
      { ops := m2v2FnOps_84, ip := 307, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .cond false :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      false (.loop 46 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c7 27 (by decide)]; rfl) rfl
    have h294 := runsTo_until_continue
      { ops := m2v2FnOps_84, ip := 308, codeSep := cs,
        stack := ByteArray.empty :: sibsF :: tailBlob :: encodeScriptNum (Int.ofNat height) ::
                 encodeScriptNum (Int.ofNat target) :: curF :: pendStack height root32 rest pendF,
        altStack := alt, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      46 ctrl ByteArray.empty _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
      (by dsimp only; rw [ops84_c7 28 (by decide)]; rfl) rfl rfl rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h260_269 h270) h271_278) h279) hSkip) h293) h294)


private theorem fn84_main_loop_eval (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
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
          { ops := m2v2FnOps_84, ip := 47, codeSep := cs,
            stack := buf :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height expectedRoot rest pend,
            altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut),
            controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
            stack := computedRoot :: bufF :: expectedRoot :: rest,
            altStack := chunksF ++ (ByteArray.mk #[0x81] :: altOut),
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 46 false :: ctrl) = true := by simp [executionIsActive, hact]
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
          { ops := m2v2FnOps_84, ip := 141, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat tgt) :: encodeScriptNum (Int.ofNat leafIdx) :: leafHash ::
                     tb :: buf :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend,
            altStack := altS, controlStack := .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 146, codeSep := cs,
            stack := buf :: encodeScriptNum (Int.ofNat leafIdx) :: encodeScriptNum 0 ::
                     encodeScriptNum (Int.ofNat tgt) :: leafHash :: tb :: encodeScriptNum (Int.ofNat height) ::
                     pendStack height expectedRoot rest pend,
            altStack := altS, controlStack := .loop 145 false :: .loop 46 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      intro tgt tb altS
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 21 (by decide)]; rfl) (by decide) (by decide)
      apply rt_rot hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 22 (by decide)]; rfl)
      apply rt_smallInt 5 hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 23 (by decide)]; rfl)
      apply rt_roll hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c3 24 (by decide)]; rfl) hf5 rfl
      exact runsTo_begin _ rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c3 25 (by decide)]; rfl)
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
            have hDisp := fn84_leaf_dispatch tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
              buf leafIdx leafHash [] height (pendStack height expectedRoot rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
              hH28 hhd.1 hhd.2 trivial
            have hRS := hRefSetup height ByteArray.empty (chunks ++ ByteArray.mk #[0x81] :: altOut)
            have hRefLoop := fn84_refill_loop tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
              leafIdx height (leafHash :: ByteArray.empty :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend)
              altOut hH28 chunks buf hbufSz hch
            rw [hRef] at hRefLoop; dsimp only at hRefLoop
            obtain ⟨idxF, hGuard⟩ := fn84_climb_guard tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
              leafHash buf1 ByteArray.empty expectedRoot leafIdx height height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
              rootOut bufF [] cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
            have hEnd := fn84_leaf_end tx idx cfg hcfg fn cs ctrl hact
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
              have hDisp := fn84_leaf_dispatch tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
                buf leafIdx leafHash ((nextIdx, nextHash) :: tl2) height
                (pendStack height expectedRoot rest pend) (chunks ++ ByteArray.mk #[0x81] :: altOut)
                hH28 hhd.1 hhd.2 ⟨hnxt.1, hnxt.2, hd0⟩
              have hRS := hRefSetup target tailBlob (chunks ++ ByteArray.mk #[0x81] :: altOut)
              have hRefLoop := fn84_refill_loop tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
                leafIdx target (leafHash :: tailBlob :: encodeScriptNum (Int.ofNat height) :: pendStack height expectedRoot rest pend)
                altOut (by omega) chunks buf hbufSz hch
              rw [hRef] at hRefLoop; dsimp only at hRefLoop
              obtain ⟨idxF, hGuard⟩ := fn84_climb_guard tx idx cfg hcfg fn cs (.loop 46 false :: ctrl) hactL
                leafHash buf1 tailBlob expectedRoot leafIdx target height pend rest (chunks1 ++ ByteArray.mk #[0x81] :: altOut)
                cur' buf2 pend' cClimb hhd.2 hidx28 hH28 (by omega) hpend hclBuf
              have hEnd := fn84_leaf_end tx idx cfg hcfg fn cs ctrl hact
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

/-! ## Section 5: Multi-Buffer Outer Pre-Chunking Loop (`ip = 3..40`, `nBufs ≥ 1`) -/

/-- Exact prechunked alt-stack chunk list and VM step cost for a list of sibling buffers `bufs`. -/
def m2v2PrechunkList : List ByteArray → List ByteArray → List ByteArray × Nat
  | [], chunksAcc => (chunksAcc, 0)
  | b :: tl, chunksAcc =>
    let (chunks1, cBody) :=
      if b.size = 0 then (chunksAcc, 29)
      else
        let (chB, cPre) := merklePrechunkAux (prechunkMeasure [b]) [b] []
        (chB ++ chunksAcc, 4 + cPre + 4)
    let (chunksOut, cRest) := m2v2PrechunkList tl chunks1
    (chunksOut, 4 + cBody + 3 + 1 + cRest)

/-- Exact VM step cost of `m2v2FnOps_84` (`MERKLE_PRUNED_N`, 318 ops) on arbitrary `bufs`. -/
def m2v2MerklePrunedNCost (height : Nat) (leaves : List (Nat × ByteArray)) (bufs : List ByteArray) : Nat :=
  let (chunks, cOut) := m2v2PrechunkList bufs []
  3 + cOut + 7 + merkleDfsCost height leaves ByteArray.empty chunks [] + 9

private theorem skip84_8_32 :
    skipCtrlRun m2v2FnOps_84 8 25 [] = some [] := by
  have h8_9 : skipCtrlRun m2v2FnOps_84 8 2 [] = some [] := by
    apply skipCtrlRun_nonctrl m2v2FnOps_84 8 2 []
    intro j hj
    have hc : j = 0 ∨ j = 1 := by omega
    rcases hc with rfl | rfl
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 8 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 9 (by decide)]; rfl⟩
  have h10 := skipCtrlRun_one m2v2FnOps_84 10 .opBegin [] [.loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 10 (by decide)]; rfl) rfl
  have h11_13 : skipCtrlRun m2v2FnOps_84 11 3 [.loop 0 true] = some [.loop 0 true] := by
    apply skipCtrlRun_nonctrl m2v2FnOps_84 11 3 [.loop 0 true]
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 11 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 12 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 13 (by decide)]; rfl⟩
  have h14 := skipCtrlRun_one m2v2FnOps_84 14 .opIf [.loop 0 true] [.cond false, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 14 (by decide)]; rfl) rfl
  have h15_20 : skipCtrlRun m2v2FnOps_84 15 6 [.cond false, .loop 0 true] = some [.cond false, .loop 0 true] := by
    apply skipCtrlRun_nonctrl m2v2FnOps_84 15 6 [.cond false, .loop 0 true]
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 15 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 16 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 17 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 18 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 19 (by decide)]; rfl⟩
    · exact ⟨by rw [m2v2FnOps_84_size]; omega, by rw [ops84_c0 20 (by decide)]; rfl⟩
  have h21 := skipCtrlRun_one m2v2FnOps_84 21 .opElse [.cond false, .loop 0 true] [.cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 21 (by decide)]; rfl) rfl
  have h22 := skipCtrlRun_one m2v2FnOps_84 22 .opSize [.cond true, .loop 0 true] [.cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 22 (by decide)]; rfl) rfl
  have h23 := skipCtrlRun_one m2v2FnOps_84 23 .opIf [.cond true, .loop 0 true] [.cond false, .cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 23 (by decide)]; rfl) rfl
  have h24 := skipCtrlRun_one m2v2FnOps_84 24 .opToAltStack [.cond false, .cond true, .loop 0 true] [.cond false, .cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 24 (by decide)]; rfl) rfl
  have h25 := skipCtrlRun_one m2v2FnOps_84 25 .opElse [.cond false, .cond true, .loop 0 true] [.cond true, .cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 25 (by decide)]; rfl) rfl
  have h26 := skipCtrlRun_one m2v2FnOps_84 26 .opDrop [.cond true, .cond true, .loop 0 true] [.cond true, .cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 26 (by decide)]; rfl) rfl
  have h27 := skipCtrlRun_one m2v2FnOps_84 27 .opEndIf [.cond true, .cond true, .loop 0 true] [.cond true, .loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 27 (by decide)]; rfl) rfl
  have h28 := skipCtrlRun_one m2v2FnOps_84 28 .opEndIf [.cond true, .loop 0 true] [.loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 28 (by decide)]; rfl) rfl
  have h29 := skipCtrlRun_one m2v2FnOps_84 29 .opSize [.loop 0 true] [.loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 29 (by decide)]; rfl) rfl
  have h30 := skipCtrlRun_one m2v2FnOps_84 30 .opNot [.loop 0 true] [.loop 0 true]
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 30 (by decide)]; rfl) rfl
  have h31 := skipCtrlRun_one m2v2FnOps_84 31 .opUntil [.loop 0 true] []
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 31 (by decide)]; rfl) rfl
  have h32 := skipCtrlRun_one m2v2FnOps_84 32 .opDrop [] []
    (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 32 (by decide)]; rfl) rfl
  exact skipCtrlRun_add _ 8 2 23 _ _ _ h8_9
    (skipCtrlRun_add _ 10 1 22 _ _ _ h10
    (skipCtrlRun_add _ 11 3 19 _ _ _ h11_13
    (skipCtrlRun_add _ 14 1 18 _ _ _ h14
    (skipCtrlRun_add _ 15 6 12 _ _ _ h15_20
    (skipCtrlRun_add _ 21 1 11 _ _ _ h21
    (skipCtrlRun_add _ 22 1 10 _ _ _ h22
    (skipCtrlRun_add _ 23 1 9 _ _ _ h23
    (skipCtrlRun_add _ 24 1 8 _ _ _ h24
    (skipCtrlRun_add _ 25 1 7 _ _ _ h25
    (skipCtrlRun_add _ 26 1 6 _ _ _ h26
    (skipCtrlRun_add _ 27 1 5 _ _ _ h27
    (skipCtrlRun_add _ 28 1 4 _ _ _ h28
    (skipCtrlRun_add _ 29 1 3 _ _ _ h29
    (skipCtrlRun_add _ 30 1 2 _ _ _ h30
    (skipCtrlRun_add _ 31 1 1 _ _ _ h31 h32)))))))))))))))

private theorem fn84_outer_prechunk_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rest altBase : List ByteArray) :
    ∀ (bufs chunksAcc : List ByteArray),
      bufs ≠ [] → bufs.length ≤ 100 →
      (∀ b ∈ bufs, b.size ≤ 10000 ∧ b.size % 32 = 0) →
      (∀ c ∈ chunksAcc, 32 ≤ c.size ∧ c.size ≤ 384) →
      let res := m2v2PrechunkList bufs chunksAcc
      concatBytes res.1 = concatBytes bufs.reverse ++ concatBytes chunksAcc ∧
      (∀ c ∈ res.1, 32 ≤ c.size ∧ c.size ≤ 384) ∧
      RunsTo res.2
        { ops := m2v2FnOps_84, ip := 3, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ rest),
          altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 40, codeSep := cs,
          stack := encodeScriptNum 0 :: rest,
          altStack := res.1 ++ altBase, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro bufs
  induction bufs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons b tl ih =>
    intro chunksAcc _ hlen hbufs hchAcc
    have hb := hbufs b (List.Mem.head _)
    have hactL : executionIsActive (.loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
    simp only [List.length_cons] at hlen
    have hfN := fitsNum_small (tl.length + 1) (by omega)
    have hfTm := fitsNum_small tl.length (by omega)
    have hPre : RunsTo 4
        { ops := m2v2FnOps_84, ip := 3, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: b :: (tl ++ rest),
          altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 7, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat b.size) :: b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
          altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
      apply rt_swap hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 3 (by decide)]; rfl)
      apply rt_dup hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 4 (by decide)]; rfl)
      apply rt_size hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 5 (by decide)]; rfl)
      apply rt_nip hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 6 (by decide)]; rfl)
      exact runsTo_refl _
    let stepPair : List ByteArray × Nat :=
      if b.size = 0 then (chunksAcc, 29)
      else
        let (chB, cPre) := merklePrechunkAux (prechunkMeasure [b]) [b] []
        (chB ++ chunksAcc, 4 + cPre + 4)
    have hBody :
        concatBytes stepPair.1 = b ++ concatBytes chunksAcc ∧
        (∀ c ∈ stepPair.1, 32 ≤ c.size ∧ c.size ≤ 384) ∧
        RunsTo stepPair.2
          { ops := m2v2FnOps_84, ip := 7, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat b.size) :: b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_84, ip := 36, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := stepPair.1 ++ altBase, controlStack := .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      dsimp only [stepPair]
      by_cases hb0 : b.size = 0
      · simp only [hb0, ↓reduceIte]
        have hbEmpty : b = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hb0
          · intro i hi; have hsz : b.data.size = 0 := hb0; omega
        have htb : toBool (encodeScriptNum (Int.ofNat b.size)) = false := by
          rw [toBool_encodeScriptNum_nat]; simp [hb0]
        have hIf := runsTo_if_enter
          { ops := m2v2FnOps_84, ip := 7, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat b.size) :: b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          (encodeScriptNum (Int.ofNat b.size)) (b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest))
          rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 7 (by decide)]; rfl) rfl
        rw [htb] at hIf
        have hSk := runsTo_skip_inactive
          { ops := m2v2FnOps_84, ip := 8, codeSep := cs,
            stack := b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := chunksAcc ++ altBase, controlStack := .cond false :: .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          25 rfl (by dsimp only; simp [executionIsActive]) skip84_8_32
        have hElse := runsTo_else
          { ops := m2v2FnOps_84, ip := 33, codeSep := cs,
            stack := b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := chunksAcc ++ altBase, controlStack := .cond false :: .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          false (.loop 2 false :: ctrl) rfl
          (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 33 (by decide)]; rfl) rfl
        have hActE : executionIsActive (.cond true :: .loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hDrop : RunsTo 2
            { ops := m2v2FnOps_84, ip := 34, codeSep := cs,
              stack := b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_84, ip := 36, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (c1 := 1 + 1) (by decide)
          apply rt_drop hActE (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 34 (by decide)]; rfl)
          exact runsTo_endif
            { ops := m2v2FnOps_84, ip := 35, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            true (.loop 2 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 35 (by decide)]; rfl) rfl
        dsimp only at hIf hSk hElse
        rw [hb0] at hIf
        exact ⟨by rw [hbEmpty, ba_append_empty_left], hchAcc,
          rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hIf hSk) hElse) hDrop)⟩
      · simp only [hb0, ↓reduceIte]
        have htb : toBool (encodeScriptNum (Int.ofNat b.size)) = true := by
          rw [toBool_encodeScriptNum_nat]; simp [hb0]
        have hActT : executionIsActive (.cond true :: .loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
        have hIf0 := runsTo_if_enter
          { ops := m2v2FnOps_84, ip := 7, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat b.size) :: b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
            altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          (encodeScriptNum (Int.ofNat b.size)) (b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest))
          rfl hactL (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 7 (by decide)]; rfl) rfl
        rw [htb] at hIf0
        have hIf1 : RunsTo 3
            { ops := m2v2FnOps_84, ip := 8, codeSep := cs,
              stack := b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_84, ip := 11, codeSep := cs,
              stack := b :: ByteArray.empty :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .loop 10 false :: .cond true :: .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
          apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
          apply rt_push .op0 ByteArray.empty hcfg hActT (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 8 (by decide)]; rfl) (by decide) (by decide)
          apply rt_swap hActT (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 9 (by decide)]; rfl)
          exact runsTo_begin _ rfl hActT (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 10 (by decide)]; rfl)
        have hIf : RunsTo 4
            { ops := m2v2FnOps_84, ip := 7, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat b.size) :: b :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := m2v2FnOps_84, ip := 11, codeSep := cs,
              stack := b :: ByteArray.empty :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
              altStack := chunksAcc ++ altBase, controlStack := .loop 10 false :: .cond true :: .loop 2 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
          rt_cast_cost (by decide) (runsTo_trans hIf0 hIf1)
        have hPreProps := merklePrechunkAux_props (prechunkMeasure [b]) [b] [] (Nat.le_refl _)
          (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact ⟨hb.2, hb.1⟩)
          (fun _ hc => by cases hc)
        have hLoop1 := fn84_prechunk_loop tx idx cfg hcfg fn cs (.cond true :: .loop 2 false :: ctrl) hActT
          (encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest))
          (chunksAcc ++ altBase) (prechunkMeasure [b]) b [] [] (Nat.le_refl _)
          hb.2 hb.1 (fun _ hx => by cases hx)
        cases hPC : merklePrechunkAux (prechunkMeasure [b]) [b] [] with
        | mk chB cPre =>
          rw [hPC] at hPreProps hLoop1; dsimp only at hLoop1 ⊢
          rcases hPreProps with ⟨hchBCat, hchBSz⟩
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, concatBytes, ba_append_empty_right] at hchBCat
          have hAfter : RunsTo 4
              { ops := m2v2FnOps_84, ip := 32, codeSep := cs,
                stack := ByteArray.empty :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                altStack := chB ++ (chunksAcc ++ altBase), controlStack := .cond true :: .loop 2 false :: ctrl,
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := m2v2FnOps_84, ip := 36, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .loop 2 false :: ctrl,
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            rw [← List.append_assoc]
            have hDrop0 : RunsTo 1
                { ops := m2v2FnOps_84, ip := 32, codeSep := cs,
                  stack := ByteArray.empty :: encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                  altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
                  fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
                { ops := m2v2FnOps_84, ip := 33, codeSep := cs,
                  stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                  altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
                  fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
              rt_drop hActT (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 32 (by decide)]; rfl) (runsTo_refl _)
            have hElse := runsTo_else
              { ops := m2v2FnOps_84, ip := 33, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .cond true :: .loop 2 false :: ctrl,
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              true (.loop 2 false :: ctrl) rfl (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 33 (by decide)]; rfl) rfl
            have hSk := runsTo_skip_inactive
              { ops := m2v2FnOps_84, ip := 34, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .cond false :: .loop 2 false :: ctrl,
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              1 rfl (by dsimp only; simp [executionIsActive])
              (skipCtrlRun_one m2v2FnOps_84 34 .opDrop [] [] (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 34 (by decide)]; rfl) rfl)
            have hEnd := runsTo_endif
              { ops := m2v2FnOps_84, ip := 35, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
                altStack := (chB ++ chunksAcc) ++ altBase, controlStack := .cond false :: .loop 2 false :: ctrl,
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              false (.loop 2 false :: ctrl) rfl
              (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 35 (by decide)]; rfl) rfl
            exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hDrop0 hElse) hSk) hEnd)
          refine ⟨by rw [concatBytes_append', hchBCat], ?_, runsTo_trans (runsTo_trans hIf hLoop1) hAfter⟩
          intro c hc; rw [List.mem_append] at hc; rcases hc with h | h
          · exact hchBSz c h
          · exact hchAcc c h
    rcases hBody with ⟨hcat1, hch1, hBRun⟩
    have hDec : RunsTo 3
        { ops := m2v2FnOps_84, ip := 36, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (tl.length + 1)) :: (tl ++ rest),
          altStack := stepPair.1 ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 39, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat tl.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat tl.length) :: (tl ++ rest),
          altStack := stepPair.1 ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_1sub hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 36 (by decide)]; rfl) hfN
        (by rw [ofNat_succ_sub_one']; exact hfTm)
      rw [ofNat_succ_sub_one']
      apply rt_dup hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 37 (by decide)]; rfl)
      apply rt_not hcfg hactL (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 38 (by decide)]; rfl) hfTm
      exact runsTo_refl _
    cases tl with
    | nil =>
      simp only [List.length_nil, List.nil_append, beq_self_eq_true, ↓reduceIte] at hDec hPre hBRun ⊢
      have hU := runsTo_until_exit
        { ops := m2v2FnOps_84, ip := 39, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum 0 :: rest,
          altStack := stepPair.1 ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 ctrl (encodeScriptNum 1) (encodeScriptNum 0 :: rest)
        rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 39 (by decide)]; rfl) rfl rfl
        ((toBool_encode_iff 1).mpr (by decide))
      have hRes : m2v2PrechunkList [b] chunksAcc = (stepPair.1, 4 + stepPair.2 + 3 + 1 + 0) := by
        simp only [m2v2PrechunkList, stepPair]
      rw [hRes]; dsimp only
      refine ⟨?_, hch1, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans hPre hBRun) hDec) hU)⟩
      rw [hcat1]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, concatBytes, ba_append_empty_right]
    | cons b2 tl2 =>
      have hne0 : (Int.ofNat (b2 :: tl2).length == 0) = false := beq_false_of_ne (by simp; omega)
      rw [hne0] at hDec; simp only [Bool.false_eq_true, ↓reduceIte] at hDec
      have hU := runsTo_until_continue
        { ops := m2v2FnOps_84, ip := 39, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (b2 :: tl2).length) :: (b2 :: tl2 ++ rest),
          altStack := stepPair.1 ++ altBase, controlStack := .loop 2 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        2 ctrl (encodeScriptNum 0) (encodeScriptNum (Int.ofNat (b2 :: tl2).length) :: (b2 :: tl2 ++ rest))
        rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 39 (by decide)]; rfl) rfl rfl (by decide)
      have hIH := ih stepPair.1 (by simp) (by omega) (fun x hx => hbufs x (List.Mem.tail _ hx)) hch1
      rcases hIH with ⟨hcatOut, hchOut, hRec⟩
      have hRes : m2v2PrechunkList (b :: b2 :: tl2) chunksAcc =
          ((m2v2PrechunkList (b2 :: tl2) stepPair.1).1, 4 + stepPair.2 + 3 + 1 + (m2v2PrechunkList (b2 :: tl2) stepPair.1).2) := by
        simp only [m2v2PrechunkList, stepPair]
      rw [hRes]; dsimp only
      refine ⟨?_, hchOut, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hBRun) hDec) hU) hRec)⟩
      rw [hcatOut, hcat1, List.reverse_cons (a := b), concatBytes_append']
      simp only [concatBytes, ba_append_empty_right, ba_append_assoc']

/-! ## Section 6: Top-Level Forward & Reverse Soundness of `MERKLE_PRUNED_N` (`fn84`, 318 ops) -/

/-- **Deterministic Prefix of `m2v2FnOps_84` (`MERKLE_PRUNED_N`, `ip = 0 → 309`) for Arbitrary
    `nBufs ≥ 1` Sibling Buffers, Arbitrary Claimed Root `expectedRoot`, and Arbitrary `remSibs`:** -/
theorem cert_m2v2_fn84_MERKLE_PRUNED_N_to_epi
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (expectedRoot computedRoot remSibs : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (bufs : List ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) (hne : leaves ≠ [])
    (hleaves : ∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32)
    (hbufNe : bufs ≠ []) (hbufLen : bufs.length ≤ 100)
    (hbufs : ∀ b ∈ bufs, b.size ≤ 10000 ∧ b.size % 32 = 0)
    (heval : merkleDfsEval height leaves (concatBytes bufs.reverse) [] = some (computedRoot, remSibs)) :
    ∃ (bufF : ByteArray) (chunksF : List ByteArray),
      bufF ++ concatBytes chunksF = remSibs ∧
      bufF.size ≤ 10000 ∧
      (∀ c ∈ chunksF, 32 ≤ c.size ∧ c.size ≤ 384) ∧
      RunsTo (m2v2MerklePrunedNCost height leaves bufs - 9)
        { ops := m2v2FnOps_84, ip := 0, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest),
          altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
          stack := computedRoot :: bufF :: expectedRoot :: rest,
          altStack := chunksF ++ (ByteArray.mk #[0x81] :: altOut),
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 3
      { ops := m2v2FnOps_84, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest),
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest),
        altStack := [] ++ (ByteArray.mk #[0x81] :: altOut), controlStack := .loop 2 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_op1Negate hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 0 (by decide)]; rfl)
    apply rt_toAlt hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c0 1 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c0 2 (by decide)]; rfl)
  have hOuterAll := fn84_outer_prechunk_loop tx idx cfg hcfg fn cs ctrl hact
    (encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest)
    (ByteArray.mk #[0x81] :: altOut) bufs [] hbufNe hbufLen hbufs (fun _ hc => by cases hc)
  cases hPL : m2v2PrechunkList bufs [] with
  | mk chunks cOut =>
    rw [hPL] at hOuterAll; dsimp only at hOuterAll
    rcases hOuterAll with ⟨hchunksCat, hchunksSz, hOuter⟩
    simp only [concatBytes, ba_append_empty_right] at hchunksCat
    have hfH := fitsNum_small height (by omega); have hfH1 := fitsNum_small (height + 1) (by omega)
    have hSetup : RunsTo 7
        { ops := m2v2FnOps_84, ip := 40, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest,
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_84, ip := 47, codeSep := cs,
          stack := ByteArray.empty :: encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) ::
                   pendStack height expectedRoot rest [],
          altStack := chunks ++ (ByteArray.mk #[0x81] :: altOut), controlStack := .loop 46 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
      apply rt_drop hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 0 (by decide)]; rfl)
      apply rt_over hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 1 (by decide)]; rfl)
      apply rt_1add hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 2 (by decide)]; rfl) hfH (by rw [ofNat_add1_eq]; exact hfH1)
      rw [ofNat_add1_eq]
      apply rt_rot hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 3 (by decide)]; rfl)
      apply rt_rot hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 4 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c1 5 (by decide)]; rfl) (by decide) (by decide)
      exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega) (by dsimp only; rw [ops84_c1 6 (by decide)]; rfl)
    have heval' : merkleDfsEval height leaves (ByteArray.empty ++ concatBytes chunks) [] = some (computedRoot, remSibs) := by
      rw [ba_append_empty_left, hchunksCat]; exact heval
    obtain ⟨bufF, chunksF, hcatF, hbufFSz, hchF, hMain⟩ :=
      fn84_main_loop_eval tx idx cfg hcfg fn cs ctrl hact height expectedRoot computedRoot remSibs rest altOut
        hH1 hH28 leaves ByteArray.empty chunks [] hne hleaves (by decide) hchunksSz (fun _ hp => by cases hp) heval'
    have hCostEq : 3 + cOut + 7 + merkleDfsCost height leaves ByteArray.empty chunks [] =
        m2v2MerklePrunedNCost height leaves bufs - 9 := by
      unfold m2v2MerklePrunedNCost; rw [hPL]; dsimp only; omega
    exact ⟨bufF, chunksF, hcatF, hbufFSz, hchF,
      hCostEq ▸ runsTo_trans (runsTo_trans (runsTo_trans hPre hOuter) hSetup) hMain⟩

private theorem m2v2_fitsNum_neg1 : FitsNum (-1) := by
  unfold FitsNum; rw [encodeScriptNum_neg1]; decide

private theorem m2v2_isMinimalBytes_ge2_mag : ∀ (l : List UInt8),
    isMinimalBytes l = true → 2 ≤ l.length → 128 ≤ decodeNatLE (splitSign l).2
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [b2, b1], hm, _ => by
    simp only [isMinimalBytes] at hm
    simp only [splitSign, decodeNatLE]
    have hmod : (UInt8.ofNat (b1.toNat % 128)).toNat = b1.toNat % 128 := by
      change (b1.toNat % 128) % 256 = b1.toNat % 128; omega
    rw [hmod]
    by_cases h0 : b1.toNat % 128 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hm; omega
    · omega
  | b0 :: b1 :: b2 :: rest, hm, _ => by
    simp only [isMinimalBytes] at hm
    have ih := m2v2_isMinimalBytes_ge2_mag (b1 :: b2 :: rest) hm (by simp)
    simp only [splitSign, decodeNatLE] at ih ⊢
    omega

private theorem m2v2_decode_neg1_le1 {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (hd : decodeNum cfg bs = .ok (-1)) : bs.size ≤ 1 := by
  unfold decodeNum at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · rename_i hnot
      simp only [hcfg.1, Bool.true_and, Bool.not_eq_true'] at hnot
      have hm : isMinimalBytes bs.data.toList = true := by
        unfold isMinimal at hnot
        cases hm' : isMinimalBytes bs.data.toList
        · rw [hm'] at hnot; exact absurd rfl hnot
        · rfl
      have hdec : decodeScriptNumBytes bs.data.toList = -1 := Except.ok.inj hd
      by_cases hge2 : 2 ≤ bs.data.toList.length
      · have hmag := m2v2_isMinimalBytes_ge2_mag bs.data.toList hm hge2
        unfold decodeScriptNumBytes at hdec
        cases hneg : (splitSign bs.data.toList).1 <;> simp [hneg] at hdec <;> omega
      · have hsz : bs.size = bs.data.toList.length := rfl
        omega

/-- **Forward `FnSpec` Certification of `m2v2FnOps_84` (`MERKLE_PRUNED_N`, `318 ops`, `id = 0x31`):** -/
theorem cert_m2v2_fn84_MERKLE_PRUNED_N :
    FnSpec m2v2FnOps_84 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (expectedRoot : ByteArray) (height : Nat) (leaves : List (Nat × ByteArray))
        (bufs rest : List ByteArray),
        1 ≤ height ∧ height ≤ 28 ∧ leaves ≠ [] ∧
        (∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32) ∧
        bufs ≠ [] ∧ bufs.length ≤ 100 ∧
        (∀ b ∈ bufs, b.size ≤ 10000 ∧ b.size % 32 = 0) ∧
        merkleDfsAux height leaves (concatBytes bufs.reverse) [] = some expectedRoot ∧
        cost = m2v2MerklePrunedNCost height leaves bufs ∧
        sin = encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest) ∧
        sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, expectedRoot, height, leaves, bufs, rest,
    hH1, hH28, hne, hleaves, hbufNe, hbufLen, hbufs, haux, rfl, rfl, rfl⟩
  obtain ⟨remSibs, heval, hrem0⟩ := (merkleDfsAux_eq_some_iff height leaves (concatBytes bufs.reverse) [] expectedRoot).mp haux
  obtain ⟨bufF, chunksF, hcatF, hbufFSz, hchF, hPre⟩ :=
    cert_m2v2_fn84_MERKLE_PRUNED_N_to_epi tx idx cfg hcfg fnOut cs ctrl hact
      expectedRoot expectedRoot remSibs height leaves bufs sout altOut
      hH1 hH28 hne hleaves hbufNe hbufLen hbufs heval
  have hbuf0 : bufF.size = 0 := by
    have hsz : (bufF ++ concatBytes chunksF).size = remSibs.size := congrArg ByteArray.size hcatF
    rw [ba_size_append'', hrem0] at hsz; omega
  have hchNil : chunksF = [] := by
    cases chunksF with
    | nil => rfl
    | cons c cs' =>
      have hc := hchF c (List.Mem.head _)
      have hsz : (bufF ++ concatBytes (c :: cs')).size = remSibs.size := congrArg ByteArray.size hcatF
      simp only [concatBytes, ba_size_append''] at hsz; rw [hrem0] at hsz; omega
  subst hchNil
  simp only [List.nil_append] at hPre
  have hEpi : RunsTo 9
      { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
        stack := expectedRoot :: bufF :: expectedRoot :: sout,
        altStack := ByteArray.mk #[0x81] :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := m2v2FnOps_84.size, codeSep := cs,
        stack := sout, altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [m2v2FnOps_84_size]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_swap hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 29 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 30 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 31 (by decide)]; rfl)
    rw [show bufF.data.size = 0 from hbuf0]
    apply rt_not hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 32 (by decide)]; rfl) (fitsNum_small 0 (by decide))
    rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = 1 by decide]
    apply rt_verify hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 33 (by decide)]; rfl) ((toBool_encode_iff 1).mpr (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 34 (by decide)]; rfl)
    apply rt_op1Negate hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 35 (by decide)]; rfl)
    rw [← encodeScriptNum_neg1]
    apply rt_numEqVerify hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 36 (by decide)]; rfl) m2v2_fitsNum_neg1 m2v2_fitsNum_neg1 rfl
    apply rt_eqVerify hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 37 (by decide)]; rfl) rfl
    exact runsTo_refl _
  have hGe9 : 9 ≤ m2v2MerklePrunedNCost height leaves bufs := by
    unfold m2v2MerklePrunedNCost; cases m2v2PrechunkList bufs []; dsimp only; omega
  exact rt_cast_cost (c1 := (m2v2MerklePrunedNCost height leaves bufs - 9) + 9) (by omega) (runsTo_trans hPre hEpi)

/-- **Reverse Soundness of `m2v2FnOps_84` 9-op Epilogue (`ip = 309..318`):** -/
theorem cert_m2v2_fn84_epilogue_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (computedRoot remBuf expectedRoot altTop : ByteArray)
    (rest altTail : List ByteArray) (hremFit : FitsNum (Int.ofNat remBuf.size))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    remBuf.size = 0 ∧
    decodeNum cfg altTop = .ok (-1) ∧
    computedRoot = expectedRoot ∧
    (runLoop fuel
      { ops := m2v2FnOps_84, ip := m2v2FnOps_84.size, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none ∧
    runLoop fuel
      { ops := m2v2FnOps_84, ip := m2v2FnOps_84.size, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
    runLoop fuel
      { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h1 : RunsTo 4
      { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 313, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat remBuf.size == 0) = true then 1 else 0) ::
                 computedRoot :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_swap hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 29 (by decide)]; rfl)
    apply rt_size hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 30 (by decide)]; rfl)
    apply rt_nip hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 31 (by decide)]; rfl)
    apply rt_not hcfg hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 32 (by decide)]; rfl) hremFit
    exact runsTo_refl _
  obtain ⟨hok313, heq313⟩ := runsTo_sound_fwd h1 hok
  rcases check_verify_sound rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
    (by dsimp only; rw [ops84_c7 33 (by decide)]; rfl) rfl hok313 with
    ⟨hremZeroB, f314, hf314, hok314, heq314⟩
  have hremZero : remBuf.size = 0 := by
    cases hz : remBuf.size with
    | zero => rfl
    | succ k =>
      have hne : (Int.ofNat (k + 1) == 0) = false :=
        beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))
      rw [hz, hne] at hremZeroB
      simp [toBool, encodeScriptNum, encodeScriptNumBytes, toBoolBytes] at hremZeroB
  have h2 : RunsTo 2
      { ops := m2v2FnOps_84, ip := 314, codeSep := cs,
        stack := computedRoot :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_84, ip := 316, codeSep := cs,
        stack := encodeScriptNum (-1) :: altTop :: computedRoot :: expectedRoot :: rest,
        altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 34 (by decide)]; rfl)
    apply rt_op1Negate hact (by rw [m2v2FnOps_84_size]; omega) (by rw [ops84_c7 35 (by decide)]; rfl)
    rw [← encodeScriptNum_neg1]
    exact runsTo_refl _
  obtain ⟨hok316, heq316⟩ := runsTo_sound_fwd h2 hok314
  rcases check_numEqualVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
    (by dsimp only; rw [ops84_c7 36 (by decide)]; rfl) rfl hok316 with
    ⟨⟨av, bv, hav, hbv, heqv⟩, f317, hf317, hok317, heq317⟩
  rw [decodeNum_okCfg_encode hcfg m2v2_fitsNum_neg1] at hbv
  cases hbv
  rw [heqv] at hav
  rcases check_equalVerify_sound rfl hact (by dsimp only; rw [m2v2FnOps_84_size]; omega)
    (by dsimp only; rw [ops84_c7 37 (by decide)]; rfl) rfl hok317 with
    ⟨hrootEq, f318, hf318, hok318, heq318⟩
  have hstab : runLoop fuel
      { ops := m2v2FnOps_84, ip := 318, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      runLoop f318
      { ops := m2v2FnOps_84, ip := 318, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show fuel = f318 + (fuel - f318) by omega]
    exact runLoop_terminates_stable f318 _ hok318 (fuel - f318)
  have hEqFin : runLoop f318
      { ops := m2v2FnOps_84, ip := 318, codeSep := cs,
        stack := rest, altStack := altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      runLoop fuel
      { ops := m2v2FnOps_84, ip := 309, codeSep := cs,
        stack := computedRoot :: remBuf :: expectedRoot :: rest,
        altStack := altTop :: altTail, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    calc runLoop f318 _ = runLoop f317 _ := heq318.symm
      _ = runLoop f314 _ := heq317.symm.trans heq316
      _ = runLoop fuel _ := heq314.symm.trans heq313
  rw [m2v2FnOps_84_size]
  exact ⟨hremZero, hav, hrootEq.symm, hstab ▸ hok318, hstab.trans hEqFin⟩

/-- **Full-Function Reverse Soundness of `m2v2FnOps_84` (`MERKLE_PRUNED_N`, 318 ops, arbitrary `nBufs ≥ 1`):** -/
theorem cert_m2v2_fn84_MERKLE_PRUNED_N_sound
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (expectedRoot computedRoot remSibs : ByteArray) (height : Nat)
    (leaves : List (Nat × ByteArray)) (bufs : List ByteArray) (rest altOut : List ByteArray)
    (hH1 : 1 ≤ height) (hH28 : height ≤ 28) (hne : leaves ≠ [])
    (hleaves : ∀ p ∈ leaves, p.1 < 2 ^ height ∧ p.2.size = 32)
    (hbufNe : bufs ≠ []) (hbufLen : bufs.length ≤ 100)
    (hbufs : ∀ b ∈ bufs, b.size ≤ 10000 ∧ b.size % 32 = 0)
    (heval : merkleDfsEval height leaves (concatBytes bufs.reverse) [] = some (computedRoot, remSibs))
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := m2v2FnOps_84, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest),
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none) :
    computedRoot = expectedRoot ∧
    remSibs.size = 0 ∧
    merkleDfsAux height leaves (concatBytes bufs.reverse) [] = some expectedRoot ∧
    (runLoop fuel
      { ops := m2v2FnOps_84, ip := m2v2FnOps_84.size, codeSep := cs,
        stack := rest, altStack := altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error = none ∧
    runLoop fuel
      { ops := m2v2FnOps_84, ip := m2v2FnOps_84.size, codeSep := cs,
        stack := rest, altStack := altOut, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
    runLoop fuel
      { ops := m2v2FnOps_84, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat bufs.length) :: (bufs ++ encodeMerkleLeaves leaves :: encodeScriptNum (Int.ofNat height) :: expectedRoot :: rest),
        altStack := altOut, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  obtain ⟨bufF, chunksF, hcatF, hbufFSz, hchF, hPre⟩ :=
    cert_m2v2_fn84_MERKLE_PRUNED_N_to_epi tx idx cfg hcfg fn cs ctrl hact
      expectedRoot computedRoot remSibs height leaves bufs rest altOut
      hH1 hH28 hne hleaves hbufNe hbufLen hbufs heval
  obtain ⟨hok309, heq309⟩ := runsTo_sound_fwd hPre hok
  have hbufFit : FitsNum (Int.ofNat bufF.size) := fitsNum_small bufF.size (by omega)
  cases chunksF with
  | nil =>
    simp only [List.nil_append] at hok309 heq309
    obtain ⟨hbuf0, _, hrootEq, hokEnd, heqEnd⟩ :=
      cert_m2v2_fn84_epilogue_sound tx idx cfg hcfg fn cs ctrl hact
        computedRoot bufF expectedRoot (ByteArray.mk #[0x81]) rest altOut hbufFit fuel hok309
    have hrem0 : remSibs.size = 0 := by
      have hsz := congrArg ByteArray.size hcatF
      simp only [concatBytes, ba_append_empty_right] at hsz; omega
    have haux : merkleDfsAux height leaves (concatBytes bufs.reverse) [] = some expectedRoot :=
      (merkleDfsAux_eq_some_iff height leaves (concatBytes bufs.reverse) [] expectedRoot).mpr
        ⟨remSibs, hrootEq ▸ heval, hrem0⟩
    exact ⟨hrootEq, hrem0, haux, hokEnd, heqEnd.trans heq309⟩
  | cons c cs' =>
    simp only [List.cons_append] at hok309
    obtain ⟨_, hdecNeg1, _, _, _⟩ :=
      cert_m2v2_fn84_epilogue_sound tx idx cfg hcfg fn cs ctrl hact
        computedRoot bufF expectedRoot c rest (cs' ++ ByteArray.mk #[0x81] :: altOut) hbufFit fuel hok309
    have hle1 := m2v2_decode_neg1_le1 hcfg hdecNeg1
    have hge32 := (hchF c (List.Mem.head _)).1
    omega

end CashVM.WhirM2Blake3V2Cert
