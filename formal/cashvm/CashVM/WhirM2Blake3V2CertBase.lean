import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.WhirD13CertArith
import CashVM.WhirD13V2CertBase
import CashVM.WhirD13V2CertArith
import CashVM.WhirM2Blake3V2Bytes
import CashVM.WhirM2Blake3V2BytesAux
import CashVM.WhirM2Blake3V2ShaBlob1
import CashVM.WhirM2Blake3V2ShaBlob2
import CashVM.WhirM2Blake3V2ShaBlob34
import CashVM.WhirM2Blake3V2Decode
import CashVM.WhirM2Blake3V2DecodeBlob2
import CashVM.WhirM2Blake3V2DecodeBlob34

/-!
# CashVM.WhirM2Blake3V2CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes**
of `whir-m2-blake3-v2`:
- 100% of `code/R.hex` (`70 B`, 8-input covenant pinning & `SHA256(blob1)` lock)
- 100% of `code/blob1.hex` table install (`95` `OP_DEFINE`s, 285 steps) & 8-input role dispatch
  (`0 -> fn89 ROLE_HEAD`, `1 -> fn90 ROLE_CODE_W0`, `2 -> fn91 ROLE_CODE_AIR`,
   `3 -> fn92 ROLE_GKR4`, `4..5 -> fn93 ROLE_T0`, `6..7 -> fn94 ROLE_T1`)
- 100% of auxiliary blob table installs: `blob2` (`72` defs), `blob3` (`20` defs), `blob4` (`3` defs)
- Fast O(1) `fnLookup` lemmas for all **190 / 190** `OP_DEFINE` entries across all 4 blobs
- All 6 bidirectional `iff` security theorems: `UNP_F` (`fn60`), `UNP_EF` (`fn61`),
  `UNP_EF_PK17` (`fn50`), `CHK_POW` (`fn65`), `CHECK_ZEROPAD` (`fn30`), and
  `SPLIT_CHECK_ZEROPAD` (`fn85`)

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Cert
open CashVM.Plonky3D28Bytes
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode


theorem m2v2_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]

theorem m2v2_ba_extract_append_left (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_drop_take, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.take_left]

theorem m2v2_ba_extract_append_right (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_drop_take, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

theorem step1_invoke (st : VmState) (fnId bodyBytes : ByteArray) (bodyOps : Array Opcode) (srest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInvoke)
    (hs : st.stack = fnId :: srest)
    (hlook : fnLookup st.fnTable fnId = some bodyBytes)
    (hdec : decodeBytecode bodyBytes = some bodyOps) :
    RunsTo 1 st
      { st with
        ops := bodyOps, ip := 0, stack := srest,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack } := by
  apply runsTo_step_eq st _ .opInvoke he hip hop
  unfold stepOne stepActive
  simp [hact, hs, hlook, hdec]

theorem step1_skip (st : VmState) (op : Opcode)
    (he : st.error = none) (hact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = op)
    (hskip : isNonControlOp op = true) :
    RunsTo 1 st { st with ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ op he hip hop
  unfold stepOne
  cases op <;> simp_all [isNonControlOp]

theorem step1_if_inactive (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf) :
    RunsTo 1 st { st with controlStack := .cond false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact]

theorem step1_if_true (st : VmState) (cond : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: r) (hb : toBool cond = true) :
    RunsTo 1 st { st with stack := r, controlStack := .cond true :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact, hs, hb]

theorem step1_if_false (st : VmState) (cond : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: r) (hb : toBool cond = false) :
    RunsTo 1 st { st with stack := r, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact, hs, hb]

theorem step1_else_true (st : VmState) {restCtrl : List ControlEntry}
    (he : st.error = none)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opElse)
    (hctrl : st.controlStack = .cond true :: restCtrl) :
    RunsTo 1 st { st with controlStack := .cond false :: restCtrl, ip := st.ip + 1 } :=
  runsTo_else st true restCtrl he hip hop hctrl

theorem step1_else_false (st : VmState) {restCtrl : List ControlEntry}
    (he : st.error = none)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opElse)
    (hctrl : st.controlStack = .cond false :: restCtrl) :
    RunsTo 1 st { st with controlStack := .cond true :: restCtrl, ip := st.ip + 1 } :=
  runsTo_else st false restCtrl he hip hop hctrl

theorem step1_endif (st : VmState) (b : Bool) (restCtrl : List ControlEntry)
    (he : st.error = none)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEndIf)
    (hctrl : st.controlStack = .cond b :: restCtrl) :
    RunsTo 1 st { st with controlStack := restCtrl, ip := st.ip + 1 } :=
  runsTo_endif st b restCtrl he hip hop hctrl

private theorem m2v2_toBool_encode_of_ne_zero (z : Int) (hne : z ≠ 0) :
    toBool (encodeScriptNum z) = true :=
  (toBool_encode_iff z).mpr hne

/-! ## Section 0: 4-Blob Table Predicates & Fast `fnLookup` Lemmas (190 / 190) -/

def whirM2V2_defPairs : List (ByteArray × ByteArray) := whirM2V2_fnTable.reverse
def whirM2V2_blob2_defPairs : List (ByteArray × ByteArray) := whirM2V2_blob2_fnTable.reverse
def whirM2V2_blob3_defPairs : List (ByteArray × ByteArray) := whirM2V2_blob3_fnTable.reverse
def whirM2V2_blob4_defPairs : List (ByteArray × ByteArray) := whirM2V2_blob4_fnTable.reverse

/-- A function table `tbl` contains the complete 95-function `whirM2V2_blob1` dictionary. -/
def HasWhirM2V2Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirM2V2_fnTable ++ tail

/-- A function table `tbl` contains `blob2` (72 defs) layered over `blob1` (95 defs). -/
def HasWhirM2V2Blob2Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirM2V2_blob2_fnTable ++ (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail

/-- A function table `tbl` contains `blob3` (20 defs) layered over `blob1` (95 defs). -/
def HasWhirM2V2Blob3Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirM2V2_blob3_fnTable ++ (ByteArray.mk #[0x63], whirM2V2_blob3) :: whirM2V2_fnTable ++ tail

/-- A function table `tbl` contains `blob4` (3 defs) layered over `blob1` (95 defs). -/
def HasWhirM2V2Blob4Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirM2V2_blob4_fnTable ++ (ByteArray.mk #[0x82], whirM2V2_blob4) :: whirM2V2_fnTable ++ tail

theorem hasWhirM2V2Table_self : HasWhirM2V2Table whirM2V2_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasWhirM2V2Table_after_R :
    HasWhirM2V2Table (whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], whirM2V2_blob1)], rfl⟩

theorem m2v2FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table tbl)
    {k v : ByteArray} (h : fnLookup whirM2V2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

private theorem m2v2_fnLookup_cons_ne {k1 k2 v : ByteArray} {tl : List (ByteArray × ByteArray)}
    (h : (k1 == k2) = false) : fnLookup ((k1, v) :: tl) k2 = fnLookup tl k2 := by simp [fnLookup, h]

private theorem m2v2_fnLookup_nth_of_key {tbl : List (ByteArray × ByteArray)} {i : Nat} {k v : ByteArray}
    (hi : i < tbl.length)
    (hkv : tbl[i]'hi = (k, v))
    (hprev : ((tbl.map Prod.fst).take i).all (fun x => !(x == k)) = true) :
    fnLookup tbl k = some v := by
  induction tbl generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hkv; rw [hkv]; simp [fnLookup]
    | succ j =>
      simp only [List.map_cons, List.take_succ_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hprev
      rw [m2v2_fnLookup_cons_ne hprev.1]
      exact ih (by simpa using hi) (by simpa using hkv) hprev.2

private theorem m2v2_fnLookup_none_of_all {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) :
    fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [m2v2_fnLookup_cons_ne h.1]
    exact ih h.2

private def m2v2TblKeys : List ByteArray := [(ByteArray.mk #[0x3a]), (ByteArray.mk #[0x39]), (ByteArray.mk #[0x38]), (ByteArray.mk #[0x37]), (ByteArray.mk #[0x36]), (ByteArray.mk #[0x35]), (ByteArray.mk #[0x21]), (ByteArray.mk #[0x33]), (ByteArray.mk #[0x2b]), (ByteArray.mk #[0x34]), (ByteArray.mk #[0x31]), (ByteArray.mk #[0x30]), (ByteArray.mk #[0x2f]), (ByteArray.mk #[0x2e]), (ByteArray.mk #[0x2d]), (ByteArray.mk #[0x2c]), (ByteArray.mk #[0x2a]), (ByteArray.mk #[0x28]), (ByteArray.mk #[0x27]), (ByteArray.mk #[0x22]), (ByteArray.mk #[0x23]), (ByteArray.mk #[0x20]), (ByteArray.mk #[0x1f]), (ByteArray.mk #[0x1e]), (ByteArray.mk #[0x1d]), (ByteArray.mk #[0x29]), (ByteArray.mk #[0x1c]), (ByteArray.mk #[0x1b]), (ByteArray.mk #[0x1a]), (ByteArray.mk #[0x19]), (ByteArray.mk #[0x32]), (ByteArray.mk #[0x18]), (ByteArray.mk #[0x17]), (ByteArray.mk #[0x16]), (ByteArray.mk #[0x15]), (ByteArray.mk #[0x14]), (ByteArray.mk #[0x13]), (ByteArray.mk #[0x12]), (ByteArray.mk #[0x11]), (ByteArray.mk #[0x09]), (ByteArray.mk #[0x08]), (ByteArray.mk #[0x07]), (ByteArray.mk #[0x06]), (ByteArray.mk #[0x05]), (ByteArray.mk #[0x04]), (ByteArray.mk #[0x03]), (ByteArray.mk #[0x02]), (ByteArray.mk #[0x01]), ByteArray.empty, (ByteArray.mk #[0xc1]), (ByteArray.mk #[0xc0]), (ByteArray.mk #[0xbf]), (ByteArray.mk #[0xbe]), (ByteArray.mk #[0xbd]), (ByteArray.mk #[0xbc]), (ByteArray.mk #[0xbb]), (ByteArray.mk #[0xba]), (ByteArray.mk #[0xb9]), (ByteArray.mk #[0xb8]), (ByteArray.mk #[0xb7]), (ByteArray.mk #[0xb6]), (ByteArray.mk #[0xb5]), (ByteArray.mk #[0xb4]), (ByteArray.mk #[0xb3]), (ByteArray.mk #[0xb2]), (ByteArray.mk #[0xb1]), (ByteArray.mk #[0xb0]), (ByteArray.mk #[0xaf]), (ByteArray.mk #[0xae]), (ByteArray.mk #[0xad]), (ByteArray.mk #[0xac]), (ByteArray.mk #[0xab]), (ByteArray.mk #[0xaa]), (ByteArray.mk #[0xa9]), (ByteArray.mk #[0xa8]), (ByteArray.mk #[0xa7]), (ByteArray.mk #[0xa6]), (ByteArray.mk #[0xa5]), (ByteArray.mk #[0xa4]), (ByteArray.mk #[0xa3]), (ByteArray.mk #[0xa2]), (ByteArray.mk #[0xa1]), (ByteArray.mk #[0xa0]), (ByteArray.mk #[0x9f]), (ByteArray.mk #[0x9e]), (ByteArray.mk #[0x9d]), (ByteArray.mk #[0x9c]), (ByteArray.mk #[0x9b]), (ByteArray.mk #[0x9a]), (ByteArray.mk #[0x99]), (ByteArray.mk #[0x98]), (ByteArray.mk #[0x97]), (ByteArray.mk #[0x96]), (ByteArray.mk #[0x95]), (ByteArray.mk #[0x94])]
private theorem m2v2Tbl_map_fst : whirM2V2_fnTable.map Prod.fst = m2v2TblKeys := rfl
private theorem m2v2Tbl_len : whirM2V2_fnTable.length = 95 := rfl
theorem m2v2FnLookup_94 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x3a]) = some m2v2FnBody_94 :=
  m2v2_fnLookup_nth_of_key (i := 0) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_93 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x39]) = some m2v2FnBody_93 :=
  m2v2_fnLookup_nth_of_key (i := 1) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_92 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x38]) = some m2v2FnBody_92 :=
  m2v2_fnLookup_nth_of_key (i := 2) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_91 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x37]) = some m2v2FnBody_91 :=
  m2v2_fnLookup_nth_of_key (i := 3) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_90 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x36]) = some m2v2FnBody_90 :=
  m2v2_fnLookup_nth_of_key (i := 4) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_89 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x35]) = some m2v2FnBody_89 :=
  m2v2_fnLookup_nth_of_key (i := 5) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_88 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x21]) = some m2v2FnBody_88 :=
  m2v2_fnLookup_nth_of_key (i := 6) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_87 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x33]) = some m2v2FnBody_87 :=
  m2v2_fnLookup_nth_of_key (i := 7) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_86 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2b]) = some m2v2FnBody_86 :=
  m2v2_fnLookup_nth_of_key (i := 8) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_85 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x34]) = some m2v2FnBody_85 :=
  m2v2_fnLookup_nth_of_key (i := 9) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_84 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x31]) = some m2v2FnBody_84 :=
  m2v2_fnLookup_nth_of_key (i := 10) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_83 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x30]) = some m2v2FnBody_83 :=
  m2v2_fnLookup_nth_of_key (i := 11) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_82 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2f]) = some m2v2FnBody_82 :=
  m2v2_fnLookup_nth_of_key (i := 12) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_81 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2e]) = some m2v2FnBody_81 :=
  m2v2_fnLookup_nth_of_key (i := 13) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_80 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2d]) = some m2v2FnBody_80 :=
  m2v2_fnLookup_nth_of_key (i := 14) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_79 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2c]) = some m2v2FnBody_79 :=
  m2v2_fnLookup_nth_of_key (i := 15) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_78 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x2a]) = some m2v2FnBody_78 :=
  m2v2_fnLookup_nth_of_key (i := 16) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_77 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x28]) = some m2v2FnBody_77 :=
  m2v2_fnLookup_nth_of_key (i := 17) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_76 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x27]) = some m2v2FnBody_76 :=
  m2v2_fnLookup_nth_of_key (i := 18) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_75 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x22]) = some m2v2FnBody_75 :=
  m2v2_fnLookup_nth_of_key (i := 19) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_74 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x23]) = some m2v2FnBody_74 :=
  m2v2_fnLookup_nth_of_key (i := 20) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_73 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x20]) = some m2v2FnBody_73 :=
  m2v2_fnLookup_nth_of_key (i := 21) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_72 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1f]) = some m2v2FnBody_72 :=
  m2v2_fnLookup_nth_of_key (i := 22) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_71 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1e]) = some m2v2FnBody_71 :=
  m2v2_fnLookup_nth_of_key (i := 23) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_70 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1d]) = some m2v2FnBody_70 :=
  m2v2_fnLookup_nth_of_key (i := 24) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_69 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x29]) = some m2v2FnBody_69 :=
  m2v2_fnLookup_nth_of_key (i := 25) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_68 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1c]) = some m2v2FnBody_68 :=
  m2v2_fnLookup_nth_of_key (i := 26) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_67 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1b]) = some m2v2FnBody_67 :=
  m2v2_fnLookup_nth_of_key (i := 27) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_66 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x1a]) = some m2v2FnBody_66 :=
  m2v2_fnLookup_nth_of_key (i := 28) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_65 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x19]) = some m2v2FnBody_65 :=
  m2v2_fnLookup_nth_of_key (i := 29) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_64 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x32]) = some m2v2FnBody_64 :=
  m2v2_fnLookup_nth_of_key (i := 30) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_63 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x18]) = some m2v2FnBody_63 :=
  m2v2_fnLookup_nth_of_key (i := 31) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_62 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x17]) = some m2v2FnBody_62 :=
  m2v2_fnLookup_nth_of_key (i := 32) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_61 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x16]) = some m2v2FnBody_61 :=
  m2v2_fnLookup_nth_of_key (i := 33) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_60 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x15]) = some m2v2FnBody_60 :=
  m2v2_fnLookup_nth_of_key (i := 34) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_59 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x14]) = some m2v2FnBody_59 :=
  m2v2_fnLookup_nth_of_key (i := 35) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_58 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x13]) = some m2v2FnBody_58 :=
  m2v2_fnLookup_nth_of_key (i := 36) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_57 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x12]) = some m2v2FnBody_57 :=
  m2v2_fnLookup_nth_of_key (i := 37) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_56 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x11]) = some m2v2FnBody_56 :=
  m2v2_fnLookup_nth_of_key (i := 38) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_55 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x09]) = some m2v2FnBody_55 :=
  m2v2_fnLookup_nth_of_key (i := 39) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_54 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x08]) = some m2v2FnBody_54 :=
  m2v2_fnLookup_nth_of_key (i := 40) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_53 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x07]) = some m2v2FnBody_53 :=
  m2v2_fnLookup_nth_of_key (i := 41) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_52 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x06]) = some m2v2FnBody_52 :=
  m2v2_fnLookup_nth_of_key (i := 42) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_51 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x05]) = some m2v2FnBody_51 :=
  m2v2_fnLookup_nth_of_key (i := 43) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_50 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x04]) = some m2v2FnBody_50 :=
  m2v2_fnLookup_nth_of_key (i := 44) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_49 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x03]) = some m2v2FnBody_49 :=
  m2v2_fnLookup_nth_of_key (i := 45) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_48 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x02]) = some m2v2FnBody_48 :=
  m2v2_fnLookup_nth_of_key (i := 46) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_47 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x01]) = some m2v2FnBody_47 :=
  m2v2_fnLookup_nth_of_key (i := 47) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_46 : fnLookup whirM2V2_fnTable ByteArray.empty = some m2v2FnBody_46 :=
  m2v2_fnLookup_nth_of_key (i := 48) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_45 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xc1]) = some m2v2FnBody_45 :=
  m2v2_fnLookup_nth_of_key (i := 49) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_44 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xc0]) = some m2v2FnBody_44 :=
  m2v2_fnLookup_nth_of_key (i := 50) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_43 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xbf]) = some m2v2FnBody_43 :=
  m2v2_fnLookup_nth_of_key (i := 51) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_42 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xbe]) = some m2v2FnBody_42 :=
  m2v2_fnLookup_nth_of_key (i := 52) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_41 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xbd]) = some m2v2FnBody_41 :=
  m2v2_fnLookup_nth_of_key (i := 53) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_40 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xbc]) = some m2v2FnBody_40 :=
  m2v2_fnLookup_nth_of_key (i := 54) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_39 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xbb]) = some m2v2FnBody_39 :=
  m2v2_fnLookup_nth_of_key (i := 55) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_38 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xba]) = some m2v2FnBody_38 :=
  m2v2_fnLookup_nth_of_key (i := 56) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_37 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb9]) = some m2v2FnBody_37 :=
  m2v2_fnLookup_nth_of_key (i := 57) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_36 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb8]) = some m2v2FnBody_36 :=
  m2v2_fnLookup_nth_of_key (i := 58) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_35 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb7]) = some m2v2FnBody_35 :=
  m2v2_fnLookup_nth_of_key (i := 59) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_34 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb6]) = some m2v2FnBody_34 :=
  m2v2_fnLookup_nth_of_key (i := 60) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_33 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb5]) = some m2v2FnBody_33 :=
  m2v2_fnLookup_nth_of_key (i := 61) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_32 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb4]) = some m2v2FnBody_32 :=
  m2v2_fnLookup_nth_of_key (i := 62) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_31 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb3]) = some m2v2FnBody_31 :=
  m2v2_fnLookup_nth_of_key (i := 63) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_30 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb2]) = some m2v2FnBody_30 :=
  m2v2_fnLookup_nth_of_key (i := 64) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_29 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb1]) = some m2v2FnBody_29 :=
  m2v2_fnLookup_nth_of_key (i := 65) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_28 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xb0]) = some m2v2FnBody_28 :=
  m2v2_fnLookup_nth_of_key (i := 66) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_27 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xaf]) = some m2v2FnBody_27 :=
  m2v2_fnLookup_nth_of_key (i := 67) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_26 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xae]) = some m2v2FnBody_26 :=
  m2v2_fnLookup_nth_of_key (i := 68) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_25 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xad]) = some m2v2FnBody_25 :=
  m2v2_fnLookup_nth_of_key (i := 69) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_24 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xac]) = some m2v2FnBody_24 :=
  m2v2_fnLookup_nth_of_key (i := 70) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_23 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xab]) = some m2v2FnBody_23 :=
  m2v2_fnLookup_nth_of_key (i := 71) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_22 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xaa]) = some m2v2FnBody_22 :=
  m2v2_fnLookup_nth_of_key (i := 72) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_21 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa9]) = some m2v2FnBody_21 :=
  m2v2_fnLookup_nth_of_key (i := 73) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_20 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa8]) = some m2v2FnBody_20 :=
  m2v2_fnLookup_nth_of_key (i := 74) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_19 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa7]) = some m2v2FnBody_19 :=
  m2v2_fnLookup_nth_of_key (i := 75) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_18 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa6]) = some m2v2FnBody_18 :=
  m2v2_fnLookup_nth_of_key (i := 76) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_17 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa5]) = some m2v2FnBody_17 :=
  m2v2_fnLookup_nth_of_key (i := 77) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_16 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa4]) = some m2v2FnBody_16 :=
  m2v2_fnLookup_nth_of_key (i := 78) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_15 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa3]) = some m2v2FnBody_15 :=
  m2v2_fnLookup_nth_of_key (i := 79) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_14 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa2]) = some m2v2FnBody_14 :=
  m2v2_fnLookup_nth_of_key (i := 80) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_13 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa1]) = some m2v2FnBody_13 :=
  m2v2_fnLookup_nth_of_key (i := 81) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_12 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0xa0]) = some m2v2FnBody_12 :=
  m2v2_fnLookup_nth_of_key (i := 82) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_11 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9f]) = some m2v2FnBody_11 :=
  m2v2_fnLookup_nth_of_key (i := 83) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_10 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9e]) = some m2v2FnBody_10 :=
  m2v2_fnLookup_nth_of_key (i := 84) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_9 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9d]) = some m2v2FnBody_9 :=
  m2v2_fnLookup_nth_of_key (i := 85) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_8 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9c]) = some m2v2FnBody_8 :=
  m2v2_fnLookup_nth_of_key (i := 86) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_7 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9b]) = some m2v2FnBody_7 :=
  m2v2_fnLookup_nth_of_key (i := 87) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_6 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x9a]) = some m2v2FnBody_6 :=
  m2v2_fnLookup_nth_of_key (i := 88) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_5 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x99]) = some m2v2FnBody_5 :=
  m2v2_fnLookup_nth_of_key (i := 89) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_4 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x98]) = some m2v2FnBody_4 :=
  m2v2_fnLookup_nth_of_key (i := 90) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_3 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x97]) = some m2v2FnBody_3 :=
  m2v2_fnLookup_nth_of_key (i := 91) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_2 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x96]) = some m2v2FnBody_2 :=
  m2v2_fnLookup_nth_of_key (i := 92) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_1 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x95]) = some m2v2FnBody_1 :=
  m2v2_fnLookup_nth_of_key (i := 93) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)
theorem m2v2FnLookup_0 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x94]) = some m2v2FnBody_0 :=
  m2v2_fnLookup_nth_of_key (i := 94) (by rw [m2v2Tbl_len]; decide) rfl (by rw [m2v2Tbl_map_fst]; decide)

private def m2v2B2TblKeys : List ByteArray := [(ByteArray.mk #[0x63]), (ByteArray.mk #[0x53]), (ByteArray.mk #[0x41]), (ByteArray.mk #[0x7c]), (ByteArray.mk #[0x70]), (ByteArray.mk #[0x6f]), (ByteArray.mk #[0x55]), (ByteArray.mk #[0x64]), (ByteArray.mk #[0x7b]), (ByteArray.mk #[0x3c]), (ByteArray.mk #[0x52]), (ByteArray.mk #[0x46]), (ByteArray.mk #[0x51]), (ByteArray.mk #[0x10]), (ByteArray.mk #[0x49]), (ByteArray.mk #[0x54]), (ByteArray.mk #[0x47]), (ByteArray.mk #[0x67]), (ByteArray.mk #[0x65]), (ByteArray.mk #[0x78]), (ByteArray.mk #[0x4a]), (ByteArray.mk #[0x71]), (ByteArray.mk #[0x56]), (ByteArray.mk #[0x57]), (ByteArray.mk #[0x4b]), (ByteArray.mk #[0x59]), (ByteArray.mk #[0x0c]), (ByteArray.mk #[0x66]), (ByteArray.mk #[0x7a]), (ByteArray.mk #[0x4c]), (ByteArray.mk #[0x4d]), (ByteArray.mk #[0x4e]), (ByteArray.mk #[0x0a]), (ByteArray.mk #[0x68]), (ByteArray.mk #[0x0d]), (ByteArray.mk #[0x44]), (ByteArray.mk #[0x3d]), (ByteArray.mk #[0x3e]), (ByteArray.mk #[0x0b]), (ByteArray.mk #[0x4f]), (ByteArray.mk #[0x3f]), (ByteArray.mk #[0x40]), (ByteArray.mk #[0x72]), (ByteArray.mk #[0x69]), (ByteArray.mk #[0x5a]), (ByteArray.mk #[0x45]), (ByteArray.mk #[0x0e]), (ByteArray.mk #[0x43]), (ByteArray.mk #[0x73]), (ByteArray.mk #[0x5b]), (ByteArray.mk #[0x5c]), (ByteArray.mk #[0x5d]), (ByteArray.mk #[0x0f]), (ByteArray.mk #[0x3b]), (ByteArray.mk #[0x74]), (ByteArray.mk #[0x5e]), (ByteArray.mk #[0x75]), (ByteArray.mk #[0x76]), (ByteArray.mk #[0x42]), (ByteArray.mk #[0x50]), (ByteArray.mk #[0x77]), (ByteArray.mk #[0x6a]), (ByteArray.mk #[0x6b]), (ByteArray.mk #[0x6c]), (ByteArray.mk #[0x6d]), (ByteArray.mk #[0x6e]), (ByteArray.mk #[0x5f]), (ByteArray.mk #[0x60]), (ByteArray.mk #[0x61]), (ByteArray.mk #[0x79]), (ByteArray.mk #[0x58]), (ByteArray.mk #[0x48])]
private theorem m2v2B2Tbl_map_fst : whirM2V2_blob2_fnTable.map Prod.fst = m2v2B2TblKeys := rfl
private theorem m2v2B2Tbl_len : whirM2V2_blob2_fnTable.length = 72 := rfl
theorem m2v2B2FnLookup_71 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x63]) = some m2v2B2FnBody_71 :=
  m2v2_fnLookup_nth_of_key (i := 0) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_70 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x53]) = some m2v2B2FnBody_70 :=
  m2v2_fnLookup_nth_of_key (i := 1) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_69 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x41]) = some m2v2B2FnBody_69 :=
  m2v2_fnLookup_nth_of_key (i := 2) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_68 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x7c]) = some m2v2B2FnBody_68 :=
  m2v2_fnLookup_nth_of_key (i := 3) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_67 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x70]) = some m2v2B2FnBody_67 :=
  m2v2_fnLookup_nth_of_key (i := 4) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_66 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6f]) = some m2v2B2FnBody_66 :=
  m2v2_fnLookup_nth_of_key (i := 5) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_65 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x55]) = some m2v2B2FnBody_65 :=
  m2v2_fnLookup_nth_of_key (i := 6) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_64 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x64]) = some m2v2B2FnBody_64 :=
  m2v2_fnLookup_nth_of_key (i := 7) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_63 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x7b]) = some m2v2B2FnBody_63 :=
  m2v2_fnLookup_nth_of_key (i := 8) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_62 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x3c]) = some m2v2B2FnBody_62 :=
  m2v2_fnLookup_nth_of_key (i := 9) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_61 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x52]) = some m2v2B2FnBody_61 :=
  m2v2_fnLookup_nth_of_key (i := 10) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_60 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x46]) = some m2v2B2FnBody_60 :=
  m2v2_fnLookup_nth_of_key (i := 11) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_59 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x51]) = some m2v2B2FnBody_59 :=
  m2v2_fnLookup_nth_of_key (i := 12) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_58 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x10]) = some m2v2B2FnBody_58 :=
  m2v2_fnLookup_nth_of_key (i := 13) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_57 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x49]) = some m2v2B2FnBody_57 :=
  m2v2_fnLookup_nth_of_key (i := 14) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_56 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x54]) = some m2v2B2FnBody_56 :=
  m2v2_fnLookup_nth_of_key (i := 15) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_55 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x47]) = some m2v2B2FnBody_55 :=
  m2v2_fnLookup_nth_of_key (i := 16) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_54 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x67]) = some m2v2B2FnBody_54 :=
  m2v2_fnLookup_nth_of_key (i := 17) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_53 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x65]) = some m2v2B2FnBody_53 :=
  m2v2_fnLookup_nth_of_key (i := 18) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_52 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x78]) = some m2v2B2FnBody_52 :=
  m2v2_fnLookup_nth_of_key (i := 19) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_51 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4a]) = some m2v2B2FnBody_51 :=
  m2v2_fnLookup_nth_of_key (i := 20) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_50 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x71]) = some m2v2B2FnBody_50 :=
  m2v2_fnLookup_nth_of_key (i := 21) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_49 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x56]) = some m2v2B2FnBody_49 :=
  m2v2_fnLookup_nth_of_key (i := 22) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_48 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x57]) = some m2v2B2FnBody_48 :=
  m2v2_fnLookup_nth_of_key (i := 23) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_47 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4b]) = some m2v2B2FnBody_47 :=
  m2v2_fnLookup_nth_of_key (i := 24) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_46 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x59]) = some m2v2B2FnBody_46 :=
  m2v2_fnLookup_nth_of_key (i := 25) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_45 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0c]) = some m2v2B2FnBody_45 :=
  m2v2_fnLookup_nth_of_key (i := 26) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_44 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x66]) = some m2v2B2FnBody_44 :=
  m2v2_fnLookup_nth_of_key (i := 27) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_43 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x7a]) = some m2v2B2FnBody_43 :=
  m2v2_fnLookup_nth_of_key (i := 28) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_42 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4c]) = some m2v2B2FnBody_42 :=
  m2v2_fnLookup_nth_of_key (i := 29) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_41 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4d]) = some m2v2B2FnBody_41 :=
  m2v2_fnLookup_nth_of_key (i := 30) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_40 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4e]) = some m2v2B2FnBody_40 :=
  m2v2_fnLookup_nth_of_key (i := 31) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_39 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0a]) = some m2v2B2FnBody_39 :=
  m2v2_fnLookup_nth_of_key (i := 32) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_38 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x68]) = some m2v2B2FnBody_38 :=
  m2v2_fnLookup_nth_of_key (i := 33) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_37 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0d]) = some m2v2B2FnBody_37 :=
  m2v2_fnLookup_nth_of_key (i := 34) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_36 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x44]) = some m2v2B2FnBody_36 :=
  m2v2_fnLookup_nth_of_key (i := 35) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_35 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x3d]) = some m2v2B2FnBody_35 :=
  m2v2_fnLookup_nth_of_key (i := 36) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_34 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x3e]) = some m2v2B2FnBody_34 :=
  m2v2_fnLookup_nth_of_key (i := 37) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_33 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0b]) = some m2v2B2FnBody_33 :=
  m2v2_fnLookup_nth_of_key (i := 38) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_32 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x4f]) = some m2v2B2FnBody_32 :=
  m2v2_fnLookup_nth_of_key (i := 39) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_31 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x3f]) = some m2v2B2FnBody_31 :=
  m2v2_fnLookup_nth_of_key (i := 40) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_30 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x40]) = some m2v2B2FnBody_30 :=
  m2v2_fnLookup_nth_of_key (i := 41) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_29 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x72]) = some m2v2B2FnBody_29 :=
  m2v2_fnLookup_nth_of_key (i := 42) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_28 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x69]) = some m2v2B2FnBody_28 :=
  m2v2_fnLookup_nth_of_key (i := 43) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_27 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5a]) = some m2v2B2FnBody_27 :=
  m2v2_fnLookup_nth_of_key (i := 44) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_26 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x45]) = some m2v2B2FnBody_26 :=
  m2v2_fnLookup_nth_of_key (i := 45) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_25 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0e]) = some m2v2B2FnBody_25 :=
  m2v2_fnLookup_nth_of_key (i := 46) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_24 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x43]) = some m2v2B2FnBody_24 :=
  m2v2_fnLookup_nth_of_key (i := 47) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_23 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x73]) = some m2v2B2FnBody_23 :=
  m2v2_fnLookup_nth_of_key (i := 48) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_22 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5b]) = some m2v2B2FnBody_22 :=
  m2v2_fnLookup_nth_of_key (i := 49) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_21 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5c]) = some m2v2B2FnBody_21 :=
  m2v2_fnLookup_nth_of_key (i := 50) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_20 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5d]) = some m2v2B2FnBody_20 :=
  m2v2_fnLookup_nth_of_key (i := 51) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_19 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x0f]) = some m2v2B2FnBody_19 :=
  m2v2_fnLookup_nth_of_key (i := 52) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_18 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x3b]) = some m2v2B2FnBody_18 :=
  m2v2_fnLookup_nth_of_key (i := 53) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_17 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x74]) = some m2v2B2FnBody_17 :=
  m2v2_fnLookup_nth_of_key (i := 54) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_16 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5e]) = some m2v2B2FnBody_16 :=
  m2v2_fnLookup_nth_of_key (i := 55) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_15 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x75]) = some m2v2B2FnBody_15 :=
  m2v2_fnLookup_nth_of_key (i := 56) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_14 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x76]) = some m2v2B2FnBody_14 :=
  m2v2_fnLookup_nth_of_key (i := 57) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_13 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x42]) = some m2v2B2FnBody_13 :=
  m2v2_fnLookup_nth_of_key (i := 58) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_12 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x50]) = some m2v2B2FnBody_12 :=
  m2v2_fnLookup_nth_of_key (i := 59) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_11 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x77]) = some m2v2B2FnBody_11 :=
  m2v2_fnLookup_nth_of_key (i := 60) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_10 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6a]) = some m2v2B2FnBody_10 :=
  m2v2_fnLookup_nth_of_key (i := 61) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_9 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6b]) = some m2v2B2FnBody_9 :=
  m2v2_fnLookup_nth_of_key (i := 62) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_8 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6c]) = some m2v2B2FnBody_8 :=
  m2v2_fnLookup_nth_of_key (i := 63) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_7 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6d]) = some m2v2B2FnBody_7 :=
  m2v2_fnLookup_nth_of_key (i := 64) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_6 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x6e]) = some m2v2B2FnBody_6 :=
  m2v2_fnLookup_nth_of_key (i := 65) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_5 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x5f]) = some m2v2B2FnBody_5 :=
  m2v2_fnLookup_nth_of_key (i := 66) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_4 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x60]) = some m2v2B2FnBody_4 :=
  m2v2_fnLookup_nth_of_key (i := 67) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_3 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x61]) = some m2v2B2FnBody_3 :=
  m2v2_fnLookup_nth_of_key (i := 68) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_2 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x79]) = some m2v2B2FnBody_2 :=
  m2v2_fnLookup_nth_of_key (i := 69) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_1 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x58]) = some m2v2B2FnBody_1 :=
  m2v2_fnLookup_nth_of_key (i := 70) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)
theorem m2v2B2FnLookup_0 : fnLookup whirM2V2_blob2_fnTable (ByteArray.mk #[0x48]) = some m2v2B2FnBody_0 :=
  m2v2_fnLookup_nth_of_key (i := 71) (by rw [m2v2B2Tbl_len]; decide) rfl (by rw [m2v2B2Tbl_map_fst]; decide)

private def m2v2B3TblKeys : List ByteArray := [(ByteArray.mk #[0x62]), (ByteArray.mk #[0x41]), (ByteArray.mk #[0x3d]), (ByteArray.mk #[0x0c]), (ByteArray.mk #[0x42]), (ByteArray.mk #[0x0f]), (ByteArray.mk #[0x3c]), (ByteArray.mk #[0x0a]), (ByteArray.mk #[0x3b]), (ByteArray.mk #[0x0e]), (ByteArray.mk #[0x43]), (ByteArray.mk #[0x44]), (ByteArray.mk #[0x45]), (ByteArray.mk #[0x46]), (ByteArray.mk #[0x10]), (ByteArray.mk #[0x40]), (ByteArray.mk #[0x3e]), (ByteArray.mk #[0x0d]), (ByteArray.mk #[0x3f]), (ByteArray.mk #[0x0b])]
private theorem m2v2B3Tbl_map_fst : whirM2V2_blob3_fnTable.map Prod.fst = m2v2B3TblKeys := rfl
private theorem m2v2B3Tbl_len : whirM2V2_blob3_fnTable.length = 20 := rfl
theorem m2v2B3FnLookup_19 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x62]) = some m2v2B3FnBody_19 :=
  m2v2_fnLookup_nth_of_key (i := 0) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_18 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x41]) = some m2v2B3FnBody_18 :=
  m2v2_fnLookup_nth_of_key (i := 1) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_17 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x3d]) = some m2v2B3FnBody_17 :=
  m2v2_fnLookup_nth_of_key (i := 2) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_16 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0c]) = some m2v2B3FnBody_16 :=
  m2v2_fnLookup_nth_of_key (i := 3) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_15 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x42]) = some m2v2B3FnBody_15 :=
  m2v2_fnLookup_nth_of_key (i := 4) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_14 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0f]) = some m2v2B3FnBody_14 :=
  m2v2_fnLookup_nth_of_key (i := 5) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_13 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x3c]) = some m2v2B3FnBody_13 :=
  m2v2_fnLookup_nth_of_key (i := 6) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_12 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0a]) = some m2v2B3FnBody_12 :=
  m2v2_fnLookup_nth_of_key (i := 7) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_11 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x3b]) = some m2v2B3FnBody_11 :=
  m2v2_fnLookup_nth_of_key (i := 8) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_10 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0e]) = some m2v2B3FnBody_10 :=
  m2v2_fnLookup_nth_of_key (i := 9) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_9 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x43]) = some m2v2B3FnBody_9 :=
  m2v2_fnLookup_nth_of_key (i := 10) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_8 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x44]) = some m2v2B3FnBody_8 :=
  m2v2_fnLookup_nth_of_key (i := 11) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_7 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x45]) = some m2v2B3FnBody_7 :=
  m2v2_fnLookup_nth_of_key (i := 12) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_6 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x46]) = some m2v2B3FnBody_6 :=
  m2v2_fnLookup_nth_of_key (i := 13) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_5 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x10]) = some m2v2B3FnBody_5 :=
  m2v2_fnLookup_nth_of_key (i := 14) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_4 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x40]) = some m2v2B3FnBody_4 :=
  m2v2_fnLookup_nth_of_key (i := 15) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_3 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x3e]) = some m2v2B3FnBody_3 :=
  m2v2_fnLookup_nth_of_key (i := 16) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_2 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0d]) = some m2v2B3FnBody_2 :=
  m2v2_fnLookup_nth_of_key (i := 17) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_1 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x3f]) = some m2v2B3FnBody_1 :=
  m2v2_fnLookup_nth_of_key (i := 18) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)
theorem m2v2B3FnLookup_0 : fnLookup whirM2V2_blob3_fnTable (ByteArray.mk #[0x0b]) = some m2v2B3FnBody_0 :=
  m2v2_fnLookup_nth_of_key (i := 19) (by rw [m2v2B3Tbl_len]; decide) rfl (by rw [m2v2B3Tbl_map_fst]; decide)

private def m2v2B4TblKeys : List ByteArray := [(ByteArray.mk #[0x26]), (ByteArray.mk #[0x25]), (ByteArray.mk #[0x24])]
private theorem m2v2B4Tbl_map_fst : whirM2V2_blob4_fnTable.map Prod.fst = m2v2B4TblKeys := rfl
private theorem m2v2B4Tbl_len : whirM2V2_blob4_fnTable.length = 3 := rfl
theorem m2v2B4FnLookup_2 : fnLookup whirM2V2_blob4_fnTable (ByteArray.mk #[0x26]) = some m2v2B4FnBody_2 :=
  m2v2_fnLookup_nth_of_key (i := 0) (by rw [m2v2B4Tbl_len]; decide) rfl (by rw [m2v2B4Tbl_map_fst]; decide)
theorem m2v2B4FnLookup_1 : fnLookup whirM2V2_blob4_fnTable (ByteArray.mk #[0x25]) = some m2v2B4FnBody_1 :=
  m2v2_fnLookup_nth_of_key (i := 1) (by rw [m2v2B4Tbl_len]; decide) rfl (by rw [m2v2B4Tbl_map_fst]; decide)
theorem m2v2B4FnLookup_0 : fnLookup whirM2V2_blob4_fnTable (ByteArray.mk #[0x24]) = some m2v2B4FnBody_0 :=
  m2v2_fnLookup_nth_of_key (i := 2) (by rw [m2v2B4Tbl_len]; decide) rfl (by rw [m2v2B4Tbl_map_fst]; decide)

/-! ## Section 1: 100% Certified Shipped `whir-m2-blake3-v2/code/R.hex` (70/70 B, 8-Input Pinning) -/

/-- 8-input cross-input binding property enforced by shipped `whir-m2-blake3-v2/code/R.hex`. -/
def WhirM2V2CrossInputBinding (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = 8 ∧
  tx.sourceOutputs.size = 8 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 8907 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xc8, 0x22] ∧
    inp1.unlockingBytecode.extract 3 8907 = codeBlob ∧
    codeBlob.size = 8904 ∧
    Sha256.sha256 codeBlob = codeHash

private theorem whirM2V2_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 8)
    (hSrc8 : tx.sourceOutputs.size = 8)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R) ∧
    ∃ fuel',
      (runLoop fuel'
        { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 8 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  suffices hgen : ∀ (n : Nat) (i : Nat) (fuel : Nat),
      i < 8 → 8 - i = n →
      (runLoop fuel
        { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none →
      (∀ k : Nat, i ≤ k → (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R) ∧
      ∃ fuel',
        (runLoop fuel'
          { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 8 :: initStack, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }).error = none by
    exact hgen (8 - i) i fuel hi rfl hok
  intro n; induction n with
  | zero => intro i fuel hi hsub _; omega
  | succ m ih =>
    intro i fuel hi hsub hok
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit8 : FitsNum 8 := fitsNum_small 8 (by decide)
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < whirM2V2_R_ops.size)
    rw [h1] at hok; clear h1
    have hs5 : stepOne
        { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
        { ops := whirM2V2_R_ops, ip := 6, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [executionIsActive]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok; rw [hs5] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < whirM2V2_R_ops.size)
    rw [h2] at hok; clear h2
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have htoNatI : (Int.ofNat i).toNat = i := rfl
    have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
    | some errU =>
      have hs6 : stepOne
          { ops := whirM2V2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          fail
            { ops := whirM2V2_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } errU := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs6 : stepOne
          { ops := whirM2V2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          { ops := whirM2V2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < whirM2V2_R_ops.size)
      rw [h3] at hok; clear h3
      have hs7 : stepOne
          { ops := whirM2V2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
          { ops := whirM2V2_R_ops, ip := 8, codeSep := 0,
            stack := whirM2V2_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        have hsub : whirM2V2_R_ops.extract 0 whirM2V2_R_ops.size = whirM2V2_R_ops :=
          Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirM2V2_encode_R]
        exact pushChecked_okCfg hcfg (by change whirM2V2_R.size ≤ 10000; rw [whirM2V2_R_size]; decide) _
      change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok; rw [hs7] at hok
      obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < whirM2V2_R_ops.size) rfl rfl
      rw [h4] at hok; clear h4
      obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < whirM2V2_R_ops.size)
      rw [h5s] at hok; clear h5s
      have hs9 : stepOne
          { ops := whirM2V2_R_ops, ip := 9, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
          { ops := whirM2V2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive unaryNumOp
        have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
      change (runLoop f5 (stepOne _ .op1Add)).error = none at hok; rw [hs9] at hok
      obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < whirM2V2_R_ops.size)
      rw [h6] at hok; clear h6
      have hs10 : stepOne
          { ops := whirM2V2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          { ops := whirM2V2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f6 (stepOne _ .opDup)).error = none at hok; rw [hs10] at hok
      obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < whirM2V2_R_ops.size)
      rw [h7] at hok; clear h7
      have hs11 : stepOne
          { ops := whirM2V2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 8) =
          { ops := whirM2V2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 8 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f7 (stepOne _ (.opSmallInt 8))).error = none at hok; rw [hs11] at hok
      obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < whirM2V2_R_ops.size)
      rw [h8] at hok; clear h8
      have hs12 : stepOne
          { ops := whirM2V2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 8 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
          { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool (Int.ofNat (i + 1) == 8) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive binaryCmpOp
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfit8, decodeNum_okCfg_encode hcfg hfitI1]
      change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok; rw [hs12] at hok
      obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < whirM2V2_R_ops.size)
      rw [h9] at hok; clear h9
      change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
      by_cases hdone : i + 1 = 8
      · have hdec : (Int.ofNat (i + 1) == 8) = true := by rw [hdone]; decide
        have hs13 : stepOne
            { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool true :: encodeScriptNum 8 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 8 :: initStack,
              altStack := [], controlStack := [], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        rw [hdec, hdone] at hok
        have hok' : (runLoop f9
            { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 8 :: initStack, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
          simpa [hs13] using hok
        refine ⟨fun k hge hk => ?_, f9, hok'⟩
        have hkeq : k = i := by omega
        subst hkeq; exact hEqI
      · have hlt8 : i + 1 < 8 := by omega
        have hdec : (Int.ofNat (i + 1) == 8) = false := by simp; omega
        have hs13 : stepOne
            { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool false :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]; rfl
        rw [hdec, hs13] at hok
        obtain ⟨hrest, fEnd, hokEnd⟩ := ih (i + 1) f9 hlt8 (by omega) hok
        refine ⟨fun k hge hk => ?_, fEnd, hokEnd⟩
        by_cases hkeq : k = i
        · subst hkeq; exact hEqI
        · exact hrest k (by omega) hk

/-- **End-to-End 8-Input Covenant Pinning & `SHA256(blob1)` Authentication Theorem**
    for shipped `whir-m2-blake3-v2/code/R.hex` (`70/70 B`). -/
theorem whirM2V2_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg) (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2V2_R)
    (hacc : AcceptsTx tx cfg fuel) :
    WhirM2V2CrossInputBinding tx whirM2V2_R whirM2V2_blob1Hash := by
  have hSrcEq : tx.sourceOutputs.size = tx.inputs.size := hacc.1.symm
  have hEv0 := hacc.2 0 hpos
  unfold InputAccepts evalInput at hEv0
  have hIn0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hSrc0Pos : 0 < tx.sourceOutputs.size := by omega
  have hSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hSrc0Pos) := Array.getElem?_eq_getElem hSrc0Pos
  simp only [hIn0, hSrc0, hlock0 hSrc0Pos] at hEv0
  cases hdecU : decodeBytecode (tx.inputs[0]'hpos).unlockingBytecode with
  | none => simp [hdecU] at hEv0
  | some uOps =>
    simp only [hdecU] at hEv0
    by_cases hnonPush : cfg.requirePushOnlyUnlocking && !allPushOnly uOps
    · simp [hnonPush] at hEv0
    · simp only [hnonPush, Bool.false_eq_true, ↓reduceIte] at hEv0
      cases hu : evalOps uOps [] tx 0 cfg fuel with | mk _ _ _ sk _ _ _ _ _ _ err =>
      simp only [hu] at hEv0
      cases err with
      | some eU => simp at hEv0
      | none =>
        have hNotP2sh : isP2SH32 whirM2V2_R = none := by decide
        simp only [hNotP2sh, evalScript, whirM2V2_decode_R] at hEv0
        have hok : (runLoop fuel
          { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
            controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }).error = none := by
          unfold evalOps at hEv0
          cases hle : (runLoop fuel
              { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }).error with
          | none => rfl
          | some e => rw [hle] at hEv0; simp [hle] at hEv0
        obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirM2V2_R_ops.size)
        rw [h1] at hok; clear h1
        change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
        let nBytes := encodeScriptNum (Int.ofNat tx.inputs.size)
        have hs0 : stepOne
            { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opTxInputCount =
            { ops := whirM2V2_R_ops, ip := 1, codeSep := 0, stack := nBytes :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
          unfold stepOne stepActive; simp [executionIsActive, nBytes]
        rw [hs0] at hok
        obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirM2V2_R_ops.size)
        rw [h2] at hok; clear h2
        have hs1 : stepOne
            { ops := whirM2V2_R_ops, ip := 1, codeSep := 0, stack := nBytes :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 8) =
            { ops := whirM2V2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
              controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
          unfold stepOne stepActive; simp [executionIsActive]
        change (runLoop f2 (stepOne _ (.opSmallInt 8))).error = none at hok; rw [hs1] at hok
        obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirM2V2_R_ops.size)
        rw [h3] at hok; clear h3
        have hfit8 : FitsNum 8 := fitsNum_small 8 (by decide)
        change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
        cases hdecN : decodeNum cfg nBytes with
        | error eN =>
          have hs2 : stepOne
              { ops := whirM2V2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opNumEqualVerify =
              fail
                { ops := whirM2V2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } eN := by
            unfold stepOne stepActive; simp [executionIsActive, hdecN, decodeNum_okCfg_encode hcfg hfit8]
          rw [hs2, runLoop_error f3 _ eN rfl] at hok; simp [fail] at hok
        | ok nv =>
          have hnv : nv = Int.ofNat tx.inputs.size := by
            unfold decodeNum at hdecN
            split at hdecN
            · cases hdecN
            · split at hdecN
              · cases hdecN
              · have h := Except.ok.inj hdecN
                rw [← h]; exact decode_encode_id (Int.ofNat tx.inputs.size)
          by_cases hN8 : tx.inputs.size = 8
          · have hs2 : stepOne
              { ops := whirM2V2_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opNumEqualVerify =
                { ops := whirM2V2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hdecN, decodeNum_okCfg_encode hcfg hfit8, hnv, hN8]; simp
            rw [hs2] at hok
            obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < whirM2V2_R_ops.size)
            rw [h4] at hok; clear h4
            have hs3 : stepOne
              { ops := whirM2V2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.push .op0 ByteArray.empty) =
                { ops := whirM2V2_R_ops, ip := 4, codeSep := 0, stack := ByteArray.empty :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                         show cfg.requireMinimalEncoding = true from hcfg.1]
              exact pushChecked_okCfg hcfg (by decide) _
            change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok; rw [hs3] at hok
            obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < whirM2V2_R_ops.size)
            rw [h5] at hok; clear h5
            have hs4 : stepOne
              { ops := whirM2V2_R_ops, ip := 4, codeSep := 0, stack := ByteArray.empty :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opBegin =
                { ops := whirM2V2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                  controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne; simp [executionIsActive, encodeScriptNum]; rfl
            change (runLoop f5 (stepOne _ .opBegin)).error = none at hok; rw [hs4] at hok
            have hSrc8 : tx.sourceOutputs.size = 8 := by omega
            obtain ⟨hAllPin, f14, hok14⟩ := whirM2V2_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hSrc8 f5 hok
            -- ip 14: DROP
            obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < whirM2V2_R_ops.size)
            rw [h15] at hok14; clear h15
            have hs14 : stepOne
              { ops := whirM2V2_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 8 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                { ops := whirM2V2_R_ops, ip := 15, codeSep := 0, stack := sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14; rw [hs14] at hok14
            -- ip 15: OP_1
            obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < whirM2V2_R_ops.size)
            rw [h16] at hok14; clear h16
            have hs15 : stepOne
              { ops := whirM2V2_R_ops, ip := 15, codeSep := 0, stack := sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 1) =
                { ops := whirM2V2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14; rw [hs15] at hok14
            -- ip 16: OP_INPUTBYTECODE
            obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < whirM2V2_R_ops.size)
            rw [h17] at hok14; clear h17
            have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
            let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
            have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
            change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
            cases hchkU1 : checkItemLen cfg u1 with
            | some errU1 =>
              have hs16 : stepOne
                { ops := whirM2V2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                  fail
                      { ops := whirM2V2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                         altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
                unfold stepOne stepActive
                have hd1 := decodeNum_okCfg_encode hcfg hfit1
                simp [executionIsActive, hd1, hIn1, pushChecked, hchkU1, u1]
              rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
            | none =>
              have hs16 : stepOne
                { ops := whirM2V2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                  { ops := whirM2V2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                have hd1 := decodeNum_okCfg_encode hcfg hfit1
                simp [executionIsActive, hd1, hIn1, pushChecked, hchkU1, u1]
              rw [hs16] at hok14
              -- ip 17: OP_3
              obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < whirM2V2_R_ops.size)
              rw [h18] at hok14; clear h18
              have hs17 : stepOne
                { ops := whirM2V2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 3) =
                  { ops := whirM2V2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14; rw [hs17] at hok14
              -- ip 18: SPLIT at 3
              obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < whirM2V2_R_ops.size)
              rw [h19] at hok14; clear h19
              have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
              change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
              by_cases hgt3 : 3 > u1.size
              · have hs18 : stepOne
                  { ops := whirM2V2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    fail
                      { ops := whirM2V2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                           altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive; have hd3 := decodeNum_okCfg_encode hcfg hfit3; simp [executionIsActive, hd3, hgt3]
                rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt hgt3
                have hs18 : stepOne
                  { ops := whirM2V2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    { ops := whirM2V2_R_ops, ip := 19, codeSep := 0,
                      stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; have hd3 := decodeNum_okCfg_encode hcfg hfit3; simp [executionIsActive, hd3, hgt3]
                rw [hs18] at hok14
                -- ip 19: SWAP
                obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < whirM2V2_R_ops.size)
                rw [h20] at hok14; clear h20
                have hs19 : stepOne
                  { ops := whirM2V2_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSwap =
                    { ops := whirM2V2_R_ops, ip := 20, codeSep := 0,
                      stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14; rw [hs19] at hok14
                -- ip 20: PUSH(3)[4d c8 22]
                obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < whirM2V2_R_ops.size)
                rw [h21] at hok14; clear h21
                have hs20 : stepOne
                  { ops := whirM2V2_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 3) (ByteArray.mk #[0x4d, 0xc8, 0x22])) =
                    { ops := whirM2V2_R_ops, ip := 21, codeSep := 0,
                      stack := ByteArray.mk #[0x4d, 0xc8, 0x22] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0xc8, 0x22])))).error = none at hok14; rw [hs20] at hok14
                -- ip 21: EQUALVERIFY
                obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < whirM2V2_R_ops.size) rfl rfl
                rw [h22] at hok14; clear h22
                -- ip 22: PUSH(2)[c8 22] = 8904
                obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < whirM2V2_R_ops.size)
                rw [h23] at hok14; clear h23
                have h8904eq : ByteArray.mk #[0xc8, 0x22] = encodeScriptNum 8904 :=
                  (encodeScriptNum_of_pos_bytes 8904 [0xc8, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
                have hs22 : stepOne
                  { ops := whirM2V2_R_ops, ip := 22, codeSep := 0,
                    stack := u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 2) (ByteArray.mk #[0xc8, 0x22])) =
                    { ops := whirM2V2_R_ops, ip := 23, codeSep := 0,
                      stack := encodeScriptNum 8904 :: u1.extract 3 u1.size :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1, h8904eq]
                  exact pushChecked_okCfg hcfg (by rw [← h8904eq]; decide) _
                change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0xc8, 0x22])))).error = none at hok14; rw [hs22] at hok14
                -- ip 23: SPLIT at 8904
                obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < whirM2V2_R_ops.size)
                rw [h24] at hok14; clear h24
                let rem := u1.extract 3 u1.size
                have hfit8904 : FitsNum 8904 := fitsNum_small 8904 (by decide)
                change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
                by_cases hgt8904 : 8904 > rem.size
                · have hs23 : stepOne
                      { ops := whirM2V2_R_ops, ip := 23, codeSep := 0,
                        stack := encodeScriptNum 8904 :: rem :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                      fail
                      { ops := whirM2V2_R_ops, ip := 23, codeSep := 0,
                             stack := encodeScriptNum 8904 :: rem :: sk,
                             altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                    unfold stepOne stepActive; have hd8904 := decodeNum_okCfg_encode hcfg hfit8904; simp [executionIsActive, hd8904, hgt8904]
                  rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
                · have h8904le : 8904 ≤ rem.size := Nat.le_of_not_lt hgt8904
                  have hs23 : stepOne
                      { ops := whirM2V2_R_ops, ip := 23, codeSep := 0,
                        stack := encodeScriptNum 8904 :: rem :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                      { ops := whirM2V2_R_ops, ip := 24, codeSep := 0,
                        stack := rem.extract 8904 rem.size :: rem.extract 0 8904 :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                    unfold stepOne stepActive; have hd8904 := decodeNum_okCfg_encode hcfg hfit8904; simp [executionIsActive, hd8904, hgt8904]
                  rw [hs23] at hok14
                  -- ip 24: DROP
                  obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < whirM2V2_R_ops.size)
                  rw [h25] at hok14; clear h25
                  let codeBlob := rem.extract 0 8904
                  have hs24 : stepOne
                      { ops := whirM2V2_R_ops, ip := 24, codeSep := 0,
                        stack := rem.extract 8904 rem.size :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                      { ops := whirM2V2_R_ops, ip := 25, codeSep := 0, stack := codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                    unfold stepOne stepActive; simp [executionIsActive]
                  change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14; rw [hs24] at hok14
                  -- ip 25: DUP
                  obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < whirM2V2_R_ops.size)
                  rw [h26] at hok14; clear h26
                  have hs25 : stepOne
                      { ops := whirM2V2_R_ops, ip := 25, codeSep := 0, stack := codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDup =
                      { ops := whirM2V2_R_ops, ip := 26, codeSep := 0, stack := codeBlob :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                    unfold stepOne stepActive; simp [executionIsActive]
                  change (runLoop f26 (stepOne _ .opDup)).error = none at hok14; rw [hs25] at hok14
                  -- ip 26: SHA256
                  obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < whirM2V2_R_ops.size)
                  rw [h27] at hok14; clear h27
                  have hs26 : stepOne
                      { ops := whirM2V2_R_ops, ip := 26, codeSep := 0, stack := codeBlob :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSha256 =
                      { ops := whirM2V2_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 codeBlob :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                    unfold stepOne stepActive; simp [executionIsActive]
                  change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14; rw [hs26] at hok14
                  -- ip 27: PUSH(32)[blob1Hash]
                  obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < whirM2V2_R_ops.size)
                  rw [h28] at hok14; clear h28
                  have hs27 : stepOne
                      { ops := whirM2V2_R_ops, ip := 27, codeSep := 0,
                        stack := Sha256.sha256 codeBlob :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                      (.push (.direct 32) whirM2V2_blob1Hash) =
                      { ops := whirM2V2_R_ops, ip := 28, codeSep := 0,
                        stack := whirM2V2_blob1Hash :: Sha256.sha256 codeBlob :: codeBlob :: sk,
                        altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                    unfold stepOne stepActive
                    simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                               show cfg.requireMinimalEncoding = true from hcfg.1]
                    exact pushChecked_okCfg hcfg (by decide) _
                  change (runLoop f28 (stepOne _ (.push (.direct 32) whirM2V2_blob1Hash))).error = none at hok14; rw [hs27] at hok14
                  -- ip 28: EQUALVERIFY
                  obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < whirM2V2_R_ops.size) rfl rfl
                  have hRemSz : rem.size = u1.size - 3 := by
                    change (u1.extract 3 u1.size).size = u1.size - 3
                    rw [ba_size_extract u1 3 u1.size h3le]; simp
                  have hu1Ge : u1.size ≥ 8907 := by omega
                  have hCbSz : codeBlob.size = 8904 := by
                    change (rem.extract 0 8904).size = 8904
                    rw [ba_size_extract rem 0 8904 (by decide)]; omega
                  have hCbEq : u1.extract 3 8907 = codeBlob := by
                    change u1.extract 3 8907 = (u1.extract 3 u1.size).extract 0 8904
                    have he := ba_extract_extract u1 3 u1.size 0 8904 h3le (by omega)
                    simpa using he.symm
                  refine ⟨hN8, hSrc8, fun k hk => hAllPin k (Nat.zero_le k) (by omega),
                          tx.inputs[1]'(by omega), codeBlob, hIn1, hu1Ge, hHdrEq, hCbEq, hCbSz, hHashEq⟩
          · have hne : ¬ (Int.ofNat tx.inputs.size = 8) := fun h => hN8 (Int.ofNat.inj h)
            have hs2 : stepOne
              { ops := whirM2V2_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opNumEqualVerify =
                fail
                      { ops := whirM2V2_R_ops, ip := 2, codeSep := 0,
                        stack := encodeScriptNum 8 :: nBytes :: sk, altStack := [],
                        controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hdecN, decodeNum_okCfg_encode hcfg hfit8, hnv]; simp only [beq_false_of_ne hne]; rfl
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-! ## Section 2: 100% Certified Table Installs (All 4 Blobs) & 8-Input Dispatch -/

private theorem m2v2_define_triple_spec (st : VmState) (pk1 pk2 : PushKind)
    (bodyBytes idBytes : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip2 : st.ip + 2 < st.ops.size)
    (hop0 : st.ops[st.ip]'(by omega) = .push pk1 bodyBytes)
    (hop1 : st.ops[st.ip + 1]'(by omega) = .push pk2 idBytes)
    (hop2 : st.ops[st.ip + 2]'hip2 = .opDefine)
    (hmin1 : isMinimalPush pk1 bodyBytes = true)
    (hmin2 : isMinimalPush pk2 idBytes = true)
    (hszB : bodyBytes.size ≤ 10000) (hszI : idBytes.size ≤ 7)
    (hfresh : fnLookup st.fnTable idBytes = none) :
    RunsTo 3 st { st with fnTable := (idBytes, bodyBytes) :: st.fnTable, ip := st.ip + 3 } := by
  have h1 := step1_push st pk1 bodyBytes he hcfg hact (by omega) hop0 hmin1 (by change bodyBytes.size ≤ 10000; omega)
  have h2 := step1_push { st with stack := bodyBytes :: st.stack, ip := st.ip + 1 }
    pk2 idBytes he hcfg hact (by dsimp; omega) (by simpa using hop1) hmin2 (by change idBytes.size ≤ 10000; omega)
  have h3 := define_spec { st with stack := idBytes :: bodyBytes :: st.stack, ip := st.ip + 2 }
    idBytes bodyBytes st.stack he hact (by dsimp; omega) (by simpa using hop2) rfl
    (Nat.le_trans hszI hcfg.2.2.2) hfresh
  simpa [Nat.add_assoc] using runsTo_trans (runsTo_trans h1 h2) h3

private def m2v2CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def m2v2CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => m2v2CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def m2v2CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => m2v2CheckDefTriple ops ip idB bodyB && m2v2CheckDefPairs ops (ip + 3) rest

private def m2v2IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && m2v2IdsDistinct ks

private theorem m2v2_encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
                n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 2 [2] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 8 [8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 12 [12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 13 [13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 14 [14] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 15 [15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 16 [16] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem m2v2_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : m2v2CheckDefPairs ops ip pairs = true)
    (hdist : m2v2IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [m2v2CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, m2v2IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold m2v2CheckDefTriple m2v2CheckDefTripleOps at htriple
      cases h0 : ops[ip]? with
      | none => simp [h0] at htriple
      | some o0 =>
        cases h1 : ops[ip + 1]? with
        | none => simp [h0, h1] at htriple
        | some o1 =>
          cases h2 : ops[ip + 2]? with
          | none => simp [h0, h1, h2] at htriple
          | some o2 =>
            simp only [h0, h1, h2] at htriple
            have hlt2 : ip + 2 < ops.size := by
              apply Classical.byContradiction; intro hge
              have : ops[ip + 2]? = none := Array.getElem?_eq_none (by omega)
              rw [this] at h2; cases h2
            have hop0 : st.ops[st.ip]'(by rw [hops, hipEq]; omega) = o0 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h0]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop1 : st.ops[st.ip + 1]'(by rw [hops, hipEq]; omega) = o1 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h1]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop2 : st.ops[st.ip + 2]'(by rw [hops, hipEq]; omega) = o2 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h2]; exact Array.getElem?_eq_getElem hlt2)).symm
            cases o0 with
            | push pk1 b =>
              cases o1 with
              | push pk2 id =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmin1⟩, hmin2⟩, hbSz⟩, hiSz⟩ := htriple
                  have hr := m2v2_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
                  simpa [hipEq] using hr
                | _ => simp at htriple
              | opSmallInt n =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, hn1, hn16⟩, hidEq⟩, hmin1⟩, hbSz⟩, hiSz⟩ := htriple
                  have h1s := step1_push st pk1 b he hcfg hact (by rw [hops, hipEq]; omega) hop0 hmin1 hbSz
                  have h2s := step1_smallInt { st with stack := b :: st.stack, ip := st.ip + 1 } n
                    he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop1)
                  rw [m2v2_encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
                  have h3s := define_spec { st with stack := idB :: b :: st.stack, ip := st.ip + 2 }
                    idB b st.stack he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop2) rfl
                    (Nat.le_trans hiSz hcfg.2.2.2) hfreshId
                  simpa [hipEq, Nat.add_assoc] using runsTo_trans (runsTo_trans h1s h2s) h3s
                | _ => simp at htriple
              | _ => simp at htriple
            | _ => simp at htriple
    have hdisjTl : ∀ id ∈ tl.map Prod.fst, fnLookup ((idB, bodyB) :: st.fnTable) id = none := by
      intro id hid
      have hne : idB ≠ id := by
        intro heq; subst heq
        have hany : (tl.map Prod.fst).any (fun x => x == idB) = true :=
          List.any_eq_true.mpr ⟨idB, hid, beq_self_eq_true _⟩
        rw [hany] at hnotInTl; cases hnotInTl
      rw [fnLookup_cons_ne (beq_false_of_ne hne)]
      exact hdisj id (List.mem_cons_of_mem _ hid)
    have hrec := ih (ip + 3) { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 }
      he hcfg hact hops rfl hrestChk htlDist hdisjTl
    have hcomb := runsTo_trans hstep3 hrec
    have hrev : tl.reverse ++ (idB, bodyB) :: st.fnTable = ((idB, bodyB) :: tl).reverse ++ st.fnTable := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen : 3 + 3 * tl.length = 3 * (tl.length + 1) := by omega
    rw [List.length_cons, ← hlen, ← Nat.add_assoc, ← hrev]; exact hcomb

private def m2v2CheckDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    m2v2CheckDefTripleOps o0 o1 o2 idB bodyB && m2v2CheckDefPairsList rest ps
  | _, _ :: _ => false

private theorem m2v2CheckDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      m2v2CheckDefPairsList (ops.toList.drop ip) ps = true →
      m2v2CheckDefPairs ops ip ps = true
  | _, [], _ => rfl
  | ip, (idB, bodyB) :: ps, h => by
    cases hd : ops.toList.drop ip with
    | nil => rw [hd] at h; cases h
    | cons o0 r0 =>
      cases r0 with
      | nil => rw [hd] at h; cases h
      | cons o1 r1 =>
        cases r1 with
        | nil => rw [hd] at h; cases h
        | cons o2 r2 =>
          rw [hd] at h
          simp only [m2v2CheckDefPairsList, Bool.and_eq_true] at h
          have hlen : ip + 2 < ops.size := by
            have hdl := congrArg List.length hd
            simp [List.length_drop] at hdl; omega
          have hget : ∀ k, (hk : ip + k < ops.size) →
              (ops.toList.drop ip)[k]'(by simp [List.length_drop]; omega) = ops[ip + k]'hk := by
            intro k hk; simp [List.getElem_drop]
          have ho0 : ops[ip]? = some o0 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 0 (by omega); simp only [Nat.add_zero] at this; rw [← this]; simp [hd]
          have ho1 : ops[ip + 1]? = some o1 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 1 (by omega); rw [← this]; simp [hd]
          have ho2 : ops[ip + 2]? = some o2 := by
            rw [Array.getElem?_eq_getElem hlen]; congr 1
            have := hget 2 hlen; rw [← this]; simp [hd]
          have hdrop3 : ops.toList.drop (ip + 3) = r2 := by rw [← List.drop_drop, hd]; rfl
          unfold m2v2CheckDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, m2v2CheckDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold m2v2CheckDefTriple
          rw [ho0, ho1, ho2]; exact h.1

private theorem m2v2_checkTriple_push (pk1 pk2 : PushKind) (b id : ByteArray)
    (hmin1 : isMinimalPush pk1 b = true) (hmin2 : isMinimalPush pk2 id = true)
    (hb : b.size ≤ 10000) (hi : id.size ≤ 7) :
    m2v2CheckDefTripleOps (.push pk1 b) (.push pk2 id) .opDefine id b = true := by
  simp [m2v2CheckDefTripleOps, hmin1, hmin2, hb, hi]

private theorem m2v2_checkTriple_small (pk1 : PushKind) (n : Nat) (b id : ByteArray)
    (h1 : 1 ≤ n) (h16 : n ≤ 16) (hid : ByteArray.mk #[UInt8.ofNat n] = id)
    (hmin1 : isMinimalPush pk1 b = true) (hb : b.size ≤ 10000) (hi : id.size ≤ 7) :
    m2v2CheckDefTripleOps (.push pk1 b) (.opSmallInt n) .opDefine id b = true := by
  simp [m2v2CheckDefTripleOps, h1, h16, hid, hmin1, hb, hi]

-- Fast structural check for blob1 (95 defs) without unfolding large bodies!
set_option maxRecDepth 80000 in
private theorem m2v2B1_ids_distinct : m2v2IdsDistinct (whirM2V2_defPairs.map Prod.fst) = true := by
  change m2v2IdsDistinct m2v2TblKeys.reverse = true; decide

set_option maxRecDepth 40000 in
private theorem m2v2B1_no_neg1 : (whirM2V2_defPairs.map Prod.fst).any (fun k => k == ByteArray.mk #[0x81]) = false := by
  change m2v2TblKeys.reverse.any (fun k => k == ByteArray.mk #[0x81]) = false; decide


private def m2v2B1OpsList : List Opcode := [
  .push (.direct 44) m2v2FnBody_0,
  .push (.direct 1) (ByteArray.mk #[0x94]),
  .opDefine,
  .push (.direct 6) m2v2FnBody_1,
  .push (.direct 1) (ByteArray.mk #[0x95]),
  .opDefine,
  .push (.direct 10) m2v2FnBody_2,
  .push (.direct 1) (ByteArray.mk #[0x96]),
  .opDefine,
  .push (.direct 17) m2v2FnBody_3,
  .push (.direct 1) (ByteArray.mk #[0x97]),
  .opDefine,
  .push (.direct 20) m2v2FnBody_4,
  .push (.direct 1) (ByteArray.mk #[0x98]),
  .opDefine,
  .push (.direct 7) m2v2FnBody_5,
  .push (.direct 1) (ByteArray.mk #[0x99]),
  .opDefine,
  .push (.direct 18) m2v2FnBody_6,
  .push (.direct 1) (ByteArray.mk #[0x9a]),
  .opDefine,
  .push (.direct 18) m2v2FnBody_7,
  .push (.direct 1) (ByteArray.mk #[0x9b]),
  .opDefine,
  .push (.direct 49) m2v2FnBody_8,
  .push (.direct 1) (ByteArray.mk #[0x9c]),
  .opDefine,
  .push (.direct 11) m2v2FnBody_9,
  .push (.direct 1) (ByteArray.mk #[0x9d]),
  .opDefine,
  .push (.direct 11) m2v2FnBody_10,
  .push (.direct 1) (ByteArray.mk #[0x9e]),
  .opDefine,
  .push (.direct 11) m2v2FnBody_11,
  .push (.direct 1) (ByteArray.mk #[0x9f]),
  .opDefine,
  .push (.direct 10) m2v2FnBody_12,
  .push (.direct 1) (ByteArray.mk #[0xa0]),
  .opDefine,
  .push (.direct 6) m2v2FnBody_13,
  .push (.direct 1) (ByteArray.mk #[0xa1]),
  .opDefine,
  .push (.direct 12) m2v2FnBody_14,
  .push (.direct 1) (ByteArray.mk #[0xa2]),
  .opDefine,
  .push (.direct 8) m2v2FnBody_15,
  .push (.direct 1) (ByteArray.mk #[0xa3]),
  .opDefine,
  .push (.direct 8) m2v2FnBody_16,
  .push (.direct 1) (ByteArray.mk #[0xa4]),
  .opDefine,
  .push (.direct 10) m2v2FnBody_17,
  .push (.direct 1) (ByteArray.mk #[0xa5]),
  .opDefine,
  .push (.direct 55) m2v2FnBody_18,
  .push (.direct 1) (ByteArray.mk #[0xa6]),
  .opDefine,
  .push (.direct 15) m2v2FnBody_19,
  .push (.direct 1) (ByteArray.mk #[0xa7]),
  .opDefine,
  .push (.direct 15) m2v2FnBody_20,
  .push (.direct 1) (ByteArray.mk #[0xa8]),
  .opDefine,
  .push (.direct 15) m2v2FnBody_21,
  .push (.direct 1) (ByteArray.mk #[0xa9]),
  .opDefine,
  .push (.direct 12) m2v2FnBody_22,
  .push (.direct 1) (ByteArray.mk #[0xaa]),
  .opDefine,
  .push (.direct 6) m2v2FnBody_23,
  .push (.direct 1) (ByteArray.mk #[0xab]),
  .opDefine,
  .push (.direct 12) m2v2FnBody_24,
  .push (.direct 1) (ByteArray.mk #[0xac]),
  .opDefine,
  .push (.direct 60) m2v2FnBody_25,
  .push (.direct 1) (ByteArray.mk #[0xad]),
  .opDefine,
  .push (.direct 24) m2v2FnBody_26,
  .push (.direct 1) (ByteArray.mk #[0xae]),
  .opDefine,
  .push (.direct 23) m2v2FnBody_27,
  .push (.direct 1) (ByteArray.mk #[0xaf]),
  .opDefine,
  .push (.direct 23) m2v2FnBody_28,
  .push (.direct 1) (ByteArray.mk #[0xb0]),
  .opDefine,
  .push .pushData1 m2v2FnBody_29,
  .push (.direct 1) (ByteArray.mk #[0xb1]),
  .opDefine,
  .push (.direct 13) m2v2FnBody_30,
  .push (.direct 1) (ByteArray.mk #[0xb2]),
  .opDefine,
  .push (.direct 39) m2v2FnBody_31,
  .push (.direct 1) (ByteArray.mk #[0xb3]),
  .opDefine,
  .push (.direct 12) m2v2FnBody_32,
  .push (.direct 1) (ByteArray.mk #[0xb4]),
  .opDefine,
  .push (.direct 6) m2v2FnBody_33,
  .push (.direct 1) (ByteArray.mk #[0xb5]),
  .opDefine,
  .push (.direct 11) m2v2FnBody_34,
  .push (.direct 1) (ByteArray.mk #[0xb6]),
  .opDefine,
  .push (.direct 32) m2v2FnBody_35,
  .push (.direct 1) (ByteArray.mk #[0xb7]),
  .opDefine,
  .push (.direct 8) m2v2FnBody_36,
  .push (.direct 1) (ByteArray.mk #[0xb8]),
  .opDefine,
  .push (.direct 20) m2v2FnBody_37,
  .push (.direct 1) (ByteArray.mk #[0xb9]),
  .opDefine,
  .push (.direct 17) m2v2FnBody_38,
  .push (.direct 1) (ByteArray.mk #[0xba]),
  .opDefine,
  .push (.direct 27) m2v2FnBody_39,
  .push (.direct 1) (ByteArray.mk #[0xbb]),
  .opDefine,
  .push (.direct 36) m2v2FnBody_40,
  .push (.direct 1) (ByteArray.mk #[0xbc]),
  .opDefine,
  .push (.direct 73) m2v2FnBody_41,
  .push (.direct 1) (ByteArray.mk #[0xbd]),
  .opDefine,
  .push (.direct 18) m2v2FnBody_42,
  .push (.direct 1) (ByteArray.mk #[0xbe]),
  .opDefine,
  .push (.direct 43) m2v2FnBody_43,
  .push (.direct 1) (ByteArray.mk #[0xbf]),
  .opDefine,
  .push (.direct 44) m2v2FnBody_44,
  .push (.direct 1) (ByteArray.mk #[0xc0]),
  .opDefine,
  .push (.direct 38) m2v2FnBody_45,
  .push (.direct 1) (ByteArray.mk #[0xc1]),
  .opDefine,
  .push (.direct 70) m2v2FnBody_46,
  .push .op0 ByteArray.empty,
  .opDefine,
  .push (.direct 57) m2v2FnBody_47,
  .opSmallInt 1,
  .opDefine,
  .push (.direct 44) m2v2FnBody_48,
  .opSmallInt 2,
  .opDefine,
  .push (.direct 13) m2v2FnBody_49,
  .opSmallInt 3,
  .opDefine,
  .push (.direct 46) m2v2FnBody_50,
  .opSmallInt 4,
  .opDefine,
  .push (.direct 24) m2v2FnBody_51,
  .opSmallInt 5,
  .opDefine,
  .push (.direct 49) m2v2FnBody_52,
  .opSmallInt 6,
  .opDefine,
  .push (.direct 73) m2v2FnBody_53,
  .opSmallInt 7,
  .opDefine,
  .push (.direct 42) m2v2FnBody_54,
  .opSmallInt 8,
  .opDefine,
  .push (.direct 7) m2v2FnBody_55,
  .opSmallInt 9,
  .opDefine,
  .push (.direct 12) m2v2FnBody_56,
  .push (.direct 1) (ByteArray.mk #[0x11]),
  .opDefine,
  .push (.direct 43) m2v2FnBody_57,
  .push (.direct 1) (ByteArray.mk #[0x12]),
  .opDefine,
  .push (.direct 18) m2v2FnBody_58,
  .push (.direct 1) (ByteArray.mk #[0x13]),
  .opDefine,
  .push (.direct 42) m2v2FnBody_59,
  .push (.direct 1) (ByteArray.mk #[0x14]),
  .opDefine,
  .push (.direct 17) m2v2FnBody_60,
  .push (.direct 1) (ByteArray.mk #[0x15]),
  .opDefine,
  .push (.direct 36) m2v2FnBody_61,
  .push (.direct 1) (ByteArray.mk #[0x16]),
  .opDefine,
  .push (.direct 20) m2v2FnBody_62,
  .push (.direct 1) (ByteArray.mk #[0x17]),
  .opDefine,
  .push (.direct 52) m2v2FnBody_63,
  .push (.direct 1) (ByteArray.mk #[0x18]),
  .opDefine,
  .push (.direct 64) m2v2FnBody_64,
  .push (.direct 1) (ByteArray.mk #[0x32]),
  .opDefine,
  .push (.direct 17) m2v2FnBody_65,
  .push (.direct 1) (ByteArray.mk #[0x19]),
  .opDefine,
  .push (.direct 49) m2v2FnBody_66,
  .push (.direct 1) (ByteArray.mk #[0x1a]),
  .opDefine,
  .push .pushData1 m2v2FnBody_67,
  .push (.direct 1) (ByteArray.mk #[0x1b]),
  .opDefine,
  .push .pushData1 m2v2FnBody_68,
  .push (.direct 1) (ByteArray.mk #[0x1c]),
  .opDefine,
  .push (.direct 57) m2v2FnBody_69,
  .push (.direct 1) (ByteArray.mk #[0x29]),
  .opDefine,
  .push .pushData1 m2v2FnBody_70,
  .push (.direct 1) (ByteArray.mk #[0x1d]),
  .opDefine,
  .push (.direct 41) m2v2FnBody_71,
  .push (.direct 1) (ByteArray.mk #[0x1e]),
  .opDefine,
  .push .pushData1 m2v2FnBody_72,
  .push (.direct 1) (ByteArray.mk #[0x1f]),
  .opDefine,
  .push (.direct 58) m2v2FnBody_73,
  .push (.direct 1) (ByteArray.mk #[0x20]),
  .opDefine,
  .push (.direct 19) m2v2FnBody_74,
  .push (.direct 1) (ByteArray.mk #[0x23]),
  .opDefine,
  .push .pushData1 m2v2FnBody_75,
  .push (.direct 1) (ByteArray.mk #[0x22]),
  .opDefine,
  .push (.direct 44) m2v2FnBody_76,
  .push (.direct 1) (ByteArray.mk #[0x27]),
  .opDefine,
  .push .pushData1 m2v2FnBody_77,
  .push (.direct 1) (ByteArray.mk #[0x28]),
  .opDefine,
  .push (.direct 71) m2v2FnBody_78,
  .push (.direct 1) (ByteArray.mk #[0x2a]),
  .opDefine,
  .push (.direct 27) m2v2FnBody_79,
  .push (.direct 1) (ByteArray.mk #[0x2c]),
  .opDefine,
  .push .pushData1 m2v2FnBody_80,
  .push (.direct 1) (ByteArray.mk #[0x2d]),
  .opDefine,
  .push .pushData1 m2v2FnBody_81,
  .push (.direct 1) (ByteArray.mk #[0x2e]),
  .opDefine,
  .push .pushData2 m2v2FnBody_82,
  .push (.direct 1) (ByteArray.mk #[0x2f]),
  .opDefine,
  .push (.direct 41) m2v2FnBody_83,
  .push (.direct 1) (ByteArray.mk #[0x30]),
  .opDefine,
  .push .pushData2 m2v2FnBody_84,
  .push (.direct 1) (ByteArray.mk #[0x31]),
  .opDefine,
  .push (.direct 14) m2v2FnBody_85,
  .push (.direct 1) (ByteArray.mk #[0x34]),
  .opDefine,
  .push (.direct 74) m2v2FnBody_86,
  .push (.direct 1) (ByteArray.mk #[0x2b]),
  .opDefine,
  .push (.direct 71) m2v2FnBody_87,
  .push (.direct 1) (ByteArray.mk #[0x33]),
  .opDefine,
  .push .pushData2 m2v2FnBody_88,
  .push (.direct 1) (ByteArray.mk #[0x21]),
  .opDefine,
  .push .pushData2 m2v2FnBody_89,
  .push (.direct 1) (ByteArray.mk #[0x35]),
  .opDefine,
  .push (.direct 63) m2v2FnBody_90,
  .push (.direct 1) (ByteArray.mk #[0x36]),
  .opDefine,
  .push .pushData1 m2v2FnBody_91,
  .push (.direct 1) (ByteArray.mk #[0x37]),
  .opDefine,
  .push .pushData1 m2v2FnBody_92,
  .push (.direct 1) (ByteArray.mk #[0x38]),
  .opDefine,
  .push .pushData2 m2v2FnBody_93,
  .push (.direct 1) (ByteArray.mk #[0x39]),
  .opDefine,
  .push .pushData2 m2v2FnBody_94,
  .push (.direct 1) (ByteArray.mk #[0x3a]),
  .opDefine,
  .opInputIndex,
  .opDup,
  .opSmallInt 4,
  .opLessThan,
  .opIf,
  .push (.direct 1) (ByteArray.mk #[0x35]),
  .opAdd,
  .opElse,
  .opSmallInt 6,
  .opLessThan,
  .opIf,
  .push (.direct 1) (ByteArray.mk #[0x39]),
  .opElse,
  .push (.direct 1) (ByteArray.mk #[0x3a]),
  .opEndIf,
  .opEndIf,
  .opInvoke
]
set_option maxRecDepth 80000 in
private theorem whirM2V2_blob1_ops_toList : whirM2V2_blob1_ops.toList = m2v2B1OpsList := rfl

private def m2v2B2OpsList : List Opcode := [
  .push (.direct 4) m2v2B2FnBody_0,
  .push (.direct 1) (ByteArray.mk #[0x48]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_1,
  .push (.direct 1) (ByteArray.mk #[0x58]),
  .opDefine,
  .push (.direct 14) m2v2B2FnBody_2,
  .push (.direct 1) (ByteArray.mk #[0x79]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_3,
  .push (.direct 1) (ByteArray.mk #[0x61]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_4,
  .push (.direct 1) (ByteArray.mk #[0x60]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_5,
  .push (.direct 1) (ByteArray.mk #[0x5f]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_6,
  .push (.direct 1) (ByteArray.mk #[0x6e]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_7,
  .push (.direct 1) (ByteArray.mk #[0x6d]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_8,
  .push (.direct 1) (ByteArray.mk #[0x6c]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_9,
  .push (.direct 1) (ByteArray.mk #[0x6b]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_10,
  .push (.direct 1) (ByteArray.mk #[0x6a]),
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_11,
  .push (.direct 1) (ByteArray.mk #[0x77]),
  .opDefine,
  .push (.direct 4) m2v2B2FnBody_12,
  .push (.direct 1) (ByteArray.mk #[0x50]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_13,
  .push (.direct 1) (ByteArray.mk #[0x42]),
  .opDefine,
  .push (.direct 9) m2v2B2FnBody_14,
  .push (.direct 1) (ByteArray.mk #[0x76]),
  .opDefine,
  .push (.direct 10) m2v2B2FnBody_15,
  .push (.direct 1) (ByteArray.mk #[0x75]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_16,
  .push (.direct 1) (ByteArray.mk #[0x5e]),
  .opDefine,
  .push (.direct 10) m2v2B2FnBody_17,
  .push (.direct 1) (ByteArray.mk #[0x74]),
  .opDefine,
  .push (.direct 3) m2v2B2FnBody_18,
  .push (.direct 1) (ByteArray.mk #[0x3b]),
  .opDefine,
  .push (.direct 4) m2v2B2FnBody_19,
  .opSmallInt 15,
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_20,
  .push (.direct 1) (ByteArray.mk #[0x5d]),
  .opDefine,
  .push (.direct 7) m2v2B2FnBody_21,
  .push (.direct 1) (ByteArray.mk #[0x5c]),
  .opDefine,
  .push (.direct 7) m2v2B2FnBody_22,
  .push (.direct 1) (ByteArray.mk #[0x5b]),
  .opDefine,
  .push (.direct 13) m2v2B2FnBody_23,
  .push (.direct 1) (ByteArray.mk #[0x73]),
  .opDefine,
  .push (.direct 4) m2v2B2FnBody_24,
  .push (.direct 1) (ByteArray.mk #[0x43]),
  .opDefine,
  .push (.direct 4) m2v2B2FnBody_25,
  .opSmallInt 14,
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_26,
  .push (.direct 1) (ByteArray.mk #[0x45]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_27,
  .push (.direct 1) (ByteArray.mk #[0x5a]),
  .opDefine,
  .push (.direct 9) m2v2B2FnBody_28,
  .push (.direct 1) (ByteArray.mk #[0x69]),
  .opDefine,
  .push (.direct 14) m2v2B2FnBody_29,
  .push (.direct 1) (ByteArray.mk #[0x72]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_30,
  .push (.direct 1) (ByteArray.mk #[0x40]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_31,
  .push (.direct 1) (ByteArray.mk #[0x3f]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_32,
  .push (.direct 1) (ByteArray.mk #[0x4f]),
  .opDefine,
  .push (.direct 4) m2v2B2FnBody_33,
  .opSmallInt 11,
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_34,
  .push (.direct 1) (ByteArray.mk #[0x3e]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_35,
  .push (.direct 1) (ByteArray.mk #[0x3d]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_36,
  .push (.direct 1) (ByteArray.mk #[0x44]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_37,
  .opSmallInt 13,
  .opDefine,
  .push (.direct 15) m2v2B2FnBody_38,
  .push (.direct 1) (ByteArray.mk #[0x68]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_39,
  .opSmallInt 10,
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_40,
  .push (.direct 1) (ByteArray.mk #[0x4e]),
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_41,
  .push (.direct 1) (ByteArray.mk #[0x4d]),
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_42,
  .push (.direct 1) (ByteArray.mk #[0x4c]),
  .opDefine,
  .push (.direct 13) m2v2B2FnBody_43,
  .push (.direct 1) (ByteArray.mk #[0x7a]),
  .opDefine,
  .push (.direct 10) m2v2B2FnBody_44,
  .push (.direct 1) (ByteArray.mk #[0x66]),
  .opDefine,
  .push (.direct 7) m2v2B2FnBody_45,
  .opSmallInt 12,
  .opDefine,
  .push (.direct 14) m2v2B2FnBody_46,
  .push (.direct 1) (ByteArray.mk #[0x59]),
  .opDefine,
  .push (.direct 10) m2v2B2FnBody_47,
  .push (.direct 1) (ByteArray.mk #[0x4b]),
  .opDefine,
  .push (.direct 13) m2v2B2FnBody_48,
  .push (.direct 1) (ByteArray.mk #[0x57]),
  .opDefine,
  .push (.direct 12) m2v2B2FnBody_49,
  .push (.direct 1) (ByteArray.mk #[0x56]),
  .opDefine,
  .push (.direct 27) m2v2B2FnBody_50,
  .push (.direct 1) (ByteArray.mk #[0x71]),
  .opDefine,
  .push (.direct 11) m2v2B2FnBody_51,
  .push (.direct 1) (ByteArray.mk #[0x4a]),
  .opDefine,
  .push (.direct 18) m2v2B2FnBody_52,
  .push (.direct 1) (ByteArray.mk #[0x78]),
  .opDefine,
  .push (.direct 18) m2v2B2FnBody_53,
  .push (.direct 1) (ByteArray.mk #[0x65]),
  .opDefine,
  .push (.direct 15) m2v2B2FnBody_54,
  .push (.direct 1) (ByteArray.mk #[0x67]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_55,
  .push (.direct 1) (ByteArray.mk #[0x47]),
  .opDefine,
  .push (.direct 23) m2v2B2FnBody_56,
  .push (.direct 1) (ByteArray.mk #[0x54]),
  .opDefine,
  .push (.direct 24) m2v2B2FnBody_57,
  .push (.direct 1) (ByteArray.mk #[0x49]),
  .opDefine,
  .push (.direct 5) m2v2B2FnBody_58,
  .opSmallInt 16,
  .opDefine,
  .push (.direct 8) m2v2B2FnBody_59,
  .push (.direct 1) (ByteArray.mk #[0x51]),
  .opDefine,
  .push (.direct 6) m2v2B2FnBody_60,
  .push (.direct 1) (ByteArray.mk #[0x46]),
  .opDefine,
  .push (.direct 3) m2v2B2FnBody_61,
  .push (.direct 1) (ByteArray.mk #[0x52]),
  .opDefine,
  .push (.direct 7) m2v2B2FnBody_62,
  .push (.direct 1) (ByteArray.mk #[0x3c]),
  .opDefine,
  .push (.direct 59) m2v2B2FnBody_63,
  .push (.direct 1) (ByteArray.mk #[0x7b]),
  .opDefine,
  .push (.direct 11) m2v2B2FnBody_64,
  .push (.direct 1) (ByteArray.mk #[0x64]),
  .opDefine,
  .push .pushData1 m2v2B2FnBody_65,
  .push (.direct 1) (ByteArray.mk #[0x55]),
  .opDefine,
  .push .pushData1 m2v2B2FnBody_66,
  .push (.direct 1) (ByteArray.mk #[0x6f]),
  .opDefine,
  .push .pushData1 m2v2B2FnBody_67,
  .push (.direct 1) (ByteArray.mk #[0x70]),
  .opDefine,
  .push (.direct 58) m2v2B2FnBody_68,
  .push (.direct 1) (ByteArray.mk #[0x7c]),
  .opDefine,
  .push (.direct 22) m2v2B2FnBody_69,
  .push (.direct 1) (ByteArray.mk #[0x41]),
  .opDefine,
  .push (.direct 29) m2v2B2FnBody_70,
  .push (.direct 1) (ByteArray.mk #[0x53]),
  .opDefine,
  .push .pushData2 m2v2B2FnBody_71,
  .push (.direct 1) (ByteArray.mk #[0x63]),
  .opDefine,
  .push (.direct 1) (ByteArray.mk #[0x63]),
  .opInvoke
]
set_option maxRecDepth 80000 in
private theorem whirM2V2_blob2_ops_toList : whirM2V2_blob2_ops.toList = m2v2B2OpsList := rfl

private def m2v2B3OpsList : List Opcode := [
  .push (.direct 6) m2v2B3FnBody_0,
  .opSmallInt 11,
  .opDefine,
  .push (.direct 20) m2v2B3FnBody_1,
  .push (.direct 1) (ByteArray.mk #[0x3f]),
  .opDefine,
  .push (.direct 7) m2v2B3FnBody_2,
  .opSmallInt 13,
  .opDefine,
  .push (.direct 21) m2v2B3FnBody_3,
  .push (.direct 1) (ByteArray.mk #[0x3e]),
  .opDefine,
  .push (.direct 27) m2v2B3FnBody_4,
  .push (.direct 1) (ByteArray.mk #[0x40]),
  .opDefine,
  .push (.direct 34) m2v2B3FnBody_5,
  .opSmallInt 16,
  .opDefine,
  .push (.direct 21) m2v2B3FnBody_6,
  .push (.direct 1) (ByteArray.mk #[0x46]),
  .opDefine,
  .push (.direct 39) m2v2B3FnBody_7,
  .push (.direct 1) (ByteArray.mk #[0x45]),
  .opDefine,
  .push (.direct 31) m2v2B3FnBody_8,
  .push (.direct 1) (ByteArray.mk #[0x44]),
  .opDefine,
  .push (.direct 39) m2v2B3FnBody_9,
  .push (.direct 1) (ByteArray.mk #[0x43]),
  .opDefine,
  .push (.direct 18) m2v2B3FnBody_10,
  .opSmallInt 14,
  .opDefine,
  .push (.direct 26) m2v2B3FnBody_11,
  .push (.direct 1) (ByteArray.mk #[0x3b]),
  .opDefine,
  .push (.direct 15) m2v2B3FnBody_12,
  .opSmallInt 10,
  .opDefine,
  .push (.direct 12) m2v2B3FnBody_13,
  .push (.direct 1) (ByteArray.mk #[0x3c]),
  .opDefine,
  .push (.direct 48) m2v2B3FnBody_14,
  .opSmallInt 15,
  .opDefine,
  .push (.direct 39) m2v2B3FnBody_15,
  .push (.direct 1) (ByteArray.mk #[0x42]),
  .opDefine,
  .push (.direct 16) m2v2B3FnBody_16,
  .opSmallInt 12,
  .opDefine,
  .push .pushData1 m2v2B3FnBody_17,
  .push (.direct 1) (ByteArray.mk #[0x3d]),
  .opDefine,
  .push .pushData1 m2v2B3FnBody_18,
  .push (.direct 1) (ByteArray.mk #[0x41]),
  .opDefine,
  .push .pushData2 m2v2B3FnBody_19,
  .push (.direct 1) (ByteArray.mk #[0x62]),
  .opDefine,
  .push (.direct 1) (ByteArray.mk #[0x62]),
  .opInvoke
]
set_option maxRecDepth 40000 in
private theorem whirM2V2_blob3_ops_toList : whirM2V2_blob3_ops.toList = m2v2B3OpsList := rfl

private def m2v2B4OpsList : List Opcode := [
  .push .pushData2 m2v2B4FnBody_0,
  .push (.direct 1) (ByteArray.mk #[0x24]),
  .opDefine,
  .push (.direct 30) m2v2B4FnBody_1,
  .push (.direct 1) (ByteArray.mk #[0x25]),
  .opDefine,
  .push .pushData2 m2v2B4FnBody_2,
  .push (.direct 1) (ByteArray.mk #[0x26]),
  .opDefine
]
private theorem whirM2V2_blob4_ops_toList : whirM2V2_blob4_ops.toList = m2v2B4OpsList := rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 80000 in
private theorem m2v2B1_checkDefPairs : m2v2CheckDefPairs whirM2V2_blob1_ops 0 whirM2V2_defPairs = true := by
  apply m2v2CheckDefPairs_of_list
  rw [whirM2V2_blob1_ops_toList]
  unfold m2v2B1OpsList whirM2V2_defPairs whirM2V2_fnTable
  simp only [List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  simp only [m2v2CheckDefPairsList, m2v2CheckDefTripleOps, isMinimalPush, beq_self_eq_true, Bool.true_and, Bool.and_true,
             m2v2FnBody_0_size, m2v2FnBody_1_size, m2v2FnBody_2_size, m2v2FnBody_3_size, m2v2FnBody_4_size, m2v2FnBody_5_size, m2v2FnBody_6_size, m2v2FnBody_7_size, m2v2FnBody_8_size, m2v2FnBody_9_size, m2v2FnBody_10_size, m2v2FnBody_11_size, m2v2FnBody_12_size, m2v2FnBody_13_size, m2v2FnBody_14_size, m2v2FnBody_15_size, m2v2FnBody_16_size, m2v2FnBody_17_size, m2v2FnBody_18_size, m2v2FnBody_19_size, m2v2FnBody_20_size, m2v2FnBody_21_size, m2v2FnBody_22_size, m2v2FnBody_23_size, m2v2FnBody_24_size, m2v2FnBody_25_size, m2v2FnBody_26_size, m2v2FnBody_27_size, m2v2FnBody_28_size, m2v2FnBody_29_size, m2v2FnBody_30_size, m2v2FnBody_31_size, m2v2FnBody_32_size, m2v2FnBody_33_size, m2v2FnBody_34_size, m2v2FnBody_35_size, m2v2FnBody_36_size, m2v2FnBody_37_size, m2v2FnBody_38_size, m2v2FnBody_39_size, m2v2FnBody_40_size, m2v2FnBody_41_size, m2v2FnBody_42_size, m2v2FnBody_43_size, m2v2FnBody_44_size, m2v2FnBody_45_size, m2v2FnBody_46_size, m2v2FnBody_47_size, m2v2FnBody_48_size, m2v2FnBody_49_size, m2v2FnBody_50_size, m2v2FnBody_51_size, m2v2FnBody_52_size, m2v2FnBody_53_size, m2v2FnBody_54_size, m2v2FnBody_55_size, m2v2FnBody_56_size, m2v2FnBody_57_size, m2v2FnBody_58_size, m2v2FnBody_59_size, m2v2FnBody_60_size, m2v2FnBody_61_size, m2v2FnBody_62_size, m2v2FnBody_63_size, m2v2FnBody_64_size, m2v2FnBody_65_size, m2v2FnBody_66_size, m2v2FnBody_67_size, m2v2FnBody_68_size, m2v2FnBody_69_size, m2v2FnBody_70_size, m2v2FnBody_71_size, m2v2FnBody_72_size, m2v2FnBody_73_size, m2v2FnBody_74_size, m2v2FnBody_75_size, m2v2FnBody_76_size, m2v2FnBody_77_size, m2v2FnBody_78_size, m2v2FnBody_79_size, m2v2FnBody_80_size, m2v2FnBody_81_size, m2v2FnBody_82_size, m2v2FnBody_83_size, m2v2FnBody_84_size, m2v2FnBody_85_size, m2v2FnBody_86_size, m2v2FnBody_87_size, m2v2FnBody_88_size, m2v2FnBody_89_size, m2v2FnBody_90_size, m2v2FnBody_91_size, m2v2FnBody_92_size, m2v2FnBody_93_size, m2v2FnBody_94_size]
  decide

/-- **100% Certified `blob1.hex` Table Installation (95 `OP_DEFINE`s, 285 steps).** -/
theorem whirM2V2_blob1_install_table (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) :
    RunsTo 285
      { ops := whirM2V2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := [(ByteArray.mk #[0x81], whirM2V2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_blob1_ops, ip := 285, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hdisj : ∀ id ∈ whirM2V2_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], whirM2V2_blob1)] id = none := by
    intro id hid
    have hne : (ByteArray.mk #[0x81] == id) = false := by
      by_cases heq : ByteArray.mk #[0x81] = id
      · subst heq
        have hany : (whirM2V2_defPairs.map Prod.fst).any (fun k => k == ByteArray.mk #[0x81]) = true :=
          List.any_eq_true.mpr ⟨ByteArray.mk #[0x81], hid, beq_self_eq_true _⟩
        have hno := m2v2B1_no_neg1; rw [hany] at hno; cases hno
      · exact beq_false_of_ne heq
    simp [fnLookup, hne]
  have h := m2v2_runsTo_installDefPairs whirM2V2_blob1_ops whirM2V2_defPairs 0
    { ops := whirM2V2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
      controlStack := ctrl, fnTable := [(ByteArray.mk #[0x81], whirM2V2_blob1)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg hact rfl rfl m2v2B1_checkDefPairs m2v2B1_ids_distinct hdisj
  have hrev : whirM2V2_defPairs.reverse = whirM2V2_fnTable := List.reverse_reverse _
  have hlen : 3 * whirM2V2_defPairs.length = 285 := by decide
  simpa [hrev, hlen] using h

-- Fast structural checks for blob2 (72 defs), blob3 (20 defs), and blob4 (3 defs)
set_option maxRecDepth 80000 in
private theorem m2v2B2_ids_distinct : m2v2IdsDistinct (whirM2V2_blob2_defPairs.map Prod.fst) = true := by
  change m2v2IdsDistinct m2v2B2TblKeys.reverse = true; decide

set_option maxRecDepth 80000 in
private theorem m2v2B2_disjoint_b1 :
    m2v2B2TblKeys.all (fun k => ((ByteArray.mk #[0x62] :: m2v2TblKeys ++ [ByteArray.mk #[0x81]]).all (fun x => !(x == k)))) = true := by
  decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 80000 in
private theorem m2v2B2_checkDefPairs : m2v2CheckDefPairs whirM2V2_blob2_ops 0 whirM2V2_blob2_defPairs = true := by
  apply m2v2CheckDefPairs_of_list
  rw [whirM2V2_blob2_ops_toList]
  unfold m2v2B2OpsList whirM2V2_blob2_defPairs whirM2V2_blob2_fnTable
  simp only [List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  simp only [m2v2CheckDefPairsList, m2v2CheckDefTripleOps, isMinimalPush, beq_self_eq_true, Bool.true_and, Bool.and_true,
             m2v2B2FnBody_0_size, m2v2B2FnBody_1_size, m2v2B2FnBody_2_size, m2v2B2FnBody_3_size, m2v2B2FnBody_4_size, m2v2B2FnBody_5_size, m2v2B2FnBody_6_size, m2v2B2FnBody_7_size, m2v2B2FnBody_8_size, m2v2B2FnBody_9_size, m2v2B2FnBody_10_size, m2v2B2FnBody_11_size, m2v2B2FnBody_12_size, m2v2B2FnBody_13_size, m2v2B2FnBody_14_size, m2v2B2FnBody_15_size, m2v2B2FnBody_16_size, m2v2B2FnBody_17_size, m2v2B2FnBody_18_size, m2v2B2FnBody_19_size, m2v2B2FnBody_20_size, m2v2B2FnBody_21_size, m2v2B2FnBody_22_size, m2v2B2FnBody_23_size, m2v2B2FnBody_24_size, m2v2B2FnBody_25_size, m2v2B2FnBody_26_size, m2v2B2FnBody_27_size, m2v2B2FnBody_28_size, m2v2B2FnBody_29_size, m2v2B2FnBody_30_size, m2v2B2FnBody_31_size, m2v2B2FnBody_32_size, m2v2B2FnBody_33_size, m2v2B2FnBody_34_size, m2v2B2FnBody_35_size, m2v2B2FnBody_36_size, m2v2B2FnBody_37_size, m2v2B2FnBody_38_size, m2v2B2FnBody_39_size, m2v2B2FnBody_40_size, m2v2B2FnBody_41_size, m2v2B2FnBody_42_size, m2v2B2FnBody_43_size, m2v2B2FnBody_44_size, m2v2B2FnBody_45_size, m2v2B2FnBody_46_size, m2v2B2FnBody_47_size, m2v2B2FnBody_48_size, m2v2B2FnBody_49_size, m2v2B2FnBody_50_size, m2v2B2FnBody_51_size, m2v2B2FnBody_52_size, m2v2B2FnBody_53_size, m2v2B2FnBody_54_size, m2v2B2FnBody_55_size, m2v2B2FnBody_56_size, m2v2B2FnBody_57_size, m2v2B2FnBody_58_size, m2v2B2FnBody_59_size, m2v2B2FnBody_60_size, m2v2B2FnBody_61_size, m2v2B2FnBody_62_size, m2v2B2FnBody_63_size, m2v2B2FnBody_64_size, m2v2B2FnBody_65_size, m2v2B2FnBody_66_size, m2v2B2FnBody_67_size, m2v2B2FnBody_68_size, m2v2B2FnBody_69_size, m2v2B2FnBody_70_size, m2v2B2FnBody_71_size, m2v2B2FnBody_65_data_size, m2v2B2FnBody_66_data_size, m2v2B2FnBody_71_data_size]
  decide

/-- **100% Certified `blob2.hex` Table Installation (72 `OP_DEFINE`s, 216 steps) + `0x63` Invoke.** -/
theorem whirM2V2_blob2_install_table (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray))
    (hdisj : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup fn id = none) :
    RunsTo 216
      { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_blob2_ops, ip := 216, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := whirM2V2_blob2_fnTable ++ fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have h := m2v2_runsTo_installDefPairs whirM2V2_blob2_ops whirM2V2_blob2_defPairs 0
    { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg hact rfl rfl m2v2B2_checkDefPairs m2v2B2_ids_distinct hdisj
  have hrev : whirM2V2_blob2_defPairs.reverse = whirM2V2_blob2_fnTable := List.reverse_reverse _
  have hlen : 3 * whirM2V2_blob2_defPairs.length = 216 := by decide
  simpa [hrev, hlen] using h

set_option maxRecDepth 40000 in
private theorem m2v2B3_ids_distinct : m2v2IdsDistinct (whirM2V2_blob3_defPairs.map Prod.fst) = true := by
  change m2v2IdsDistinct m2v2B3TblKeys.reverse = true; decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 60000 in
private theorem m2v2B3_checkDefPairs : m2v2CheckDefPairs whirM2V2_blob3_ops 0 whirM2V2_blob3_defPairs = true := by
  apply m2v2CheckDefPairs_of_list
  rw [whirM2V2_blob3_ops_toList]
  unfold m2v2B3OpsList whirM2V2_blob3_defPairs whirM2V2_blob3_fnTable
  simp only [List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  simp only [m2v2CheckDefPairsList, m2v2CheckDefTripleOps, isMinimalPush, beq_self_eq_true, Bool.true_and, Bool.and_true,
             m2v2B3FnBody_0_size, m2v2B3FnBody_1_size, m2v2B3FnBody_2_size, m2v2B3FnBody_3_size, m2v2B3FnBody_4_size, m2v2B3FnBody_5_size, m2v2B3FnBody_6_size, m2v2B3FnBody_7_size, m2v2B3FnBody_8_size, m2v2B3FnBody_9_size, m2v2B3FnBody_10_size, m2v2B3FnBody_11_size, m2v2B3FnBody_12_size, m2v2B3FnBody_13_size, m2v2B3FnBody_14_size, m2v2B3FnBody_15_size, m2v2B3FnBody_16_size, m2v2B3FnBody_17_size, m2v2B3FnBody_18_size, m2v2B3FnBody_19_size, m2v2B3FnBody_19_data_size]
  decide

/-- **100% Certified `blob3.hex` Table Installation (20 `OP_DEFINE`s, 60 steps).** -/
theorem whirM2V2_blob3_install_table (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray))
    (hdisj : ∀ id ∈ whirM2V2_blob3_defPairs.map Prod.fst, fnLookup fn id = none) :
    RunsTo 60
      { ops := whirM2V2_blob3_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_blob3_ops, ip := 60, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := whirM2V2_blob3_fnTable ++ fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have h := m2v2_runsTo_installDefPairs whirM2V2_blob3_ops whirM2V2_blob3_defPairs 0
    { ops := whirM2V2_blob3_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg hact rfl rfl m2v2B3_checkDefPairs m2v2B3_ids_distinct hdisj
  have hrev : whirM2V2_blob3_defPairs.reverse = whirM2V2_blob3_fnTable := List.reverse_reverse _
  have hlen : 3 * whirM2V2_blob3_defPairs.length = 60 := by decide
  simpa [hrev, hlen] using h

set_option maxRecDepth 40000 in
private theorem m2v2B4_ids_distinct : m2v2IdsDistinct (whirM2V2_blob4_defPairs.map Prod.fst) = true := by
  change m2v2IdsDistinct m2v2B4TblKeys.reverse = true; decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 60000 in
private theorem m2v2B4_checkDefPairs : m2v2CheckDefPairs whirM2V2_blob4_ops 0 whirM2V2_blob4_defPairs = true := by
  apply m2v2CheckDefPairs_of_list
  rw [whirM2V2_blob4_ops_toList]
  unfold m2v2B4OpsList whirM2V2_blob4_defPairs whirM2V2_blob4_fnTable
  simp only [List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
  simp only [m2v2CheckDefPairsList, m2v2CheckDefTripleOps, isMinimalPush, beq_self_eq_true, Bool.true_and, Bool.and_true,
             m2v2B4FnBody_0_size, m2v2B4FnBody_1_size, m2v2B4FnBody_2_size, m2v2B4FnBody_0_data_size, m2v2B4FnBody_2_data_size]
  decide

/-- **100% Certified `blob4.hex` Table Installation (3 `OP_DEFINE`s, 9 steps).** -/
theorem whirM2V2_blob4_install_table (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray))
    (hdisj : ∀ id ∈ whirM2V2_blob4_defPairs.map Prod.fst, fnLookup fn id = none) :
    RunsTo 9
      { ops := whirM2V2_blob4_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_blob4_ops, ip := 9, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := whirM2V2_blob4_fnTable ++ fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have h := m2v2_runsTo_installDefPairs whirM2V2_blob4_ops whirM2V2_blob4_defPairs 0
    { ops := whirM2V2_blob4_ops, ip := 0, codeSep := 0, stack := sk, altStack := alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg hact rfl rfl m2v2B4_checkDefPairs m2v2B4_ids_distinct hdisj
  have hrev : whirM2V2_blob4_defPairs.reverse = whirM2V2_blob4_fnTable := List.reverse_reverse _
  have hlen : 3 * whirM2V2_blob4_defPairs.length = 9 := by decide
  simpa [hrev, hlen] using h

/-- Role body dispatched by `whirM2V2_blob1` for each of the 8 transaction inputs `0..7`. -/
def m2v2ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  if inputIdx = 0 then m2v2FnBody_89
  else if inputIdx = 1 then m2v2FnBody_90
  else if inputIdx = 2 then m2v2FnBody_91
  else if inputIdx = 3 then m2v2FnBody_92
  else if inputIdx < 6 then m2v2FnBody_93
  else m2v2FnBody_94

private theorem whirM2V2_blob1_dispatch_gen (ops : Array Opcode)
    (hip : ∀ k < 17, 285 + k < ops.size)
    (hOp : ∀ (k : Nat) (hk : k < 17),
      ops[285 + k]'(hip k hk) =
      (#[.opInputIndex, .opDup, .opSmallInt 4, .opLessThan, .opIf,
         .push (.direct 1) (ByteArray.mk #[0x35]), .opAdd, .opElse,
         .opSmallInt 6, .opLessThan, .opIf,
         .push (.direct 1) (ByteArray.mk #[0x39]), .opElse,
         .push (.direct 1) (ByteArray.mk #[0x3a]), .opEndIf, .opEndIf, .opInvoke])[k]'hk)
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (hidx : inputIdx < 8)
    (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (roleOps : Array Opcode)
    (hdecRole : decodeBytecode (m2v2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 17
      { ops := ops, ip := 285, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := .callFrame ops 302 0 :: ctrl,
        fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hfitIdx : FitsNum (Int.ofNat inputIdx) := fitsNum_small inputIdx (by omega)
  have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
  have hfit6 : FitsNum 6 := fitsNum_small 6 (by decide)
  have hfit53 : FitsNum 53 := fitsNum_small 53 (by decide)
  have h35eq : ByteArray.mk #[0x35] = encodeScriptNum 53 :=
    (encodeScriptNum_of_pos_bytes 53 [0x35] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 13)))) (by decide)
  apply rt_inputIndex hact (hip 0 (by decide)) (hOp 0 (by decide))
  apply rt_dup hact (hip 1 (by decide)) (hOp 1 (by decide))
  apply rt_smallInt 4 hact (hip 2 (by decide)) (hOp 2 (by decide))
  apply rt_lt hcfg hact (hip 3 (by decide)) (hOp 3 (by decide)) hfitIdx hfit4
  have hcases : inputIdx = 0 ∨ inputIdx = 1 ∨ inputIdx = 2 ∨ inputIdx = 3 ∨
                inputIdx = 4 ∨ inputIdx = 5 ∨ inputIdx = 6 ∨ inputIdx = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_true _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg (by simp [executionIsActive, hact]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide) (by decide)
    rw [h35eq]
    apply rt_add hcfg (by simp [executionIsActive, hact]) (hip 6 (by decide)) (hOp 6 (by decide)) hfitIdx hfit53 (fitsNum_small 53 (by decide))
    rw [show Int.ofNat 0 + 53 = 53 by decide, ← h35eq]
    apply runsTo_trans (step1_else_true _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 8 (by decide)) (hOp 8 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 9 (by decide)) (hOp 9 (by decide)) (by decide))
    apply runsTo_trans (step1_if_inactive _ rfl (by simp [executionIsActive]) (hip 10 (by decide)) (hOp 10 (by decide)))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_89
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x35]) m2v2FnBody_89 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · have h36eq : encodeScriptNum 54 = ByteArray.mk #[0x36] := encodeScriptNum_of_pos_bytes 54 [0x36] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_true _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg (by simp [executionIsActive, hact]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide) (by decide)
    rw [h35eq]
    apply rt_add hcfg (by simp [executionIsActive, hact]) (hip 6 (by decide)) (hOp 6 (by decide)) hfitIdx hfit53 (fitsNum_small 54 (by decide))
    rw [show Int.ofNat 1 + 53 = 54 by decide, h36eq]
    apply runsTo_trans (step1_else_true _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 8 (by decide)) (hOp 8 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 9 (by decide)) (hOp 9 (by decide)) (by decide))
    apply runsTo_trans (step1_if_inactive _ rfl (by simp [executionIsActive]) (hip 10 (by decide)) (hOp 10 (by decide)))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_90
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x36]) m2v2FnBody_90 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · have h37eq : encodeScriptNum 55 = ByteArray.mk #[0x37] := encodeScriptNum_of_pos_bytes 55 [0x37] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_true _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg (by simp [executionIsActive, hact]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide) (by decide)
    rw [h35eq]
    apply rt_add hcfg (by simp [executionIsActive, hact]) (hip 6 (by decide)) (hOp 6 (by decide)) hfitIdx hfit53 (fitsNum_small 55 (by decide))
    rw [show Int.ofNat 2 + 53 = 55 by decide, h37eq]
    apply runsTo_trans (step1_else_true _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 8 (by decide)) (hOp 8 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 9 (by decide)) (hOp 9 (by decide)) (by decide))
    apply runsTo_trans (step1_if_inactive _ rfl (by simp [executionIsActive]) (hip 10 (by decide)) (hOp 10 (by decide)))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_91
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x37]) m2v2FnBody_91 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · have h38eq : encodeScriptNum 56 = ByteArray.mk #[0x38] := encodeScriptNum_of_pos_bytes 56 [0x38] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_true _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg (by simp [executionIsActive, hact]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide) (by decide)
    rw [h35eq]
    apply rt_add hcfg (by simp [executionIsActive, hact]) (hip 6 (by decide)) (hOp 6 (by decide)) hfitIdx hfit53 (fitsNum_small 56 (by decide))
    rw [show Int.ofNat 3 + 53 = 56 by decide, h38eq]
    apply runsTo_trans (step1_else_true _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 8 (by decide)) (hOp 8 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 9 (by decide)) (hOp 9 (by decide)) (by decide))
    apply runsTo_trans (step1_if_inactive _ rfl (by simp [executionIsActive]) (hip 10 (by decide)) (hOp 10 (by decide)))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_92
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x38]) m2v2FnBody_92 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_false _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 6 (by decide)) (hOp 6 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    dsimp only
    apply rt_smallInt 6 (by simp [executionIsActive, hact]) (hip 8 (by decide)) (hOp 8 (by decide))
    apply rt_lt hcfg (by simp [executionIsActive, hact]) (hip 9 (by decide)) (hOp 9 (by decide)) hfitIdx hfit6
    apply runsTo_trans (step1_if_true _ _ _ rfl (by simp [executionIsActive, hact]) (hip 10 (by decide)) (hOp 10 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg (by simp [executionIsActive, hact]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide) (by decide)
    apply runsTo_trans (step1_else_true _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_93
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x39]) m2v2FnBody_93 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_false _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 6 (by decide)) (hOp 6 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    dsimp only
    apply rt_smallInt 6 (by simp [executionIsActive, hact]) (hip 8 (by decide)) (hOp 8 (by decide))
    apply rt_lt hcfg (by simp [executionIsActive, hact]) (hip 9 (by decide)) (hOp 9 (by decide)) hfitIdx hfit6
    apply runsTo_trans (step1_if_true _ _ _ rfl (by simp [executionIsActive, hact]) (hip 10 (by decide)) (hOp 10 (by decide)) rfl (by decide))
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg (by simp [executionIsActive, hact]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide) (by decide)
    apply runsTo_trans (step1_else_true _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide))
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_93
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x39]) m2v2FnBody_93 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_false _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 6 (by decide)) (hOp 6 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    dsimp only
    apply rt_smallInt 6 (by simp [executionIsActive, hact]) (hip 8 (by decide)) (hOp 8 (by decide))
    apply rt_lt hcfg (by simp [executionIsActive, hact]) (hip 9 (by decide)) (hOp 9 (by decide)) hfitIdx hfit6
    apply runsTo_trans (step1_if_false _ _ _ rfl (by simp [executionIsActive, hact]) (hip 10 (by decide)) (hOp 10 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg (by simp [executionIsActive, hact]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide) (by decide)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_94
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x3a]) m2v2FnBody_94 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)
  · apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
    apply runsTo_trans (step1_if_false _ _ _ rfl hact (hip 4 (by decide)) (hOp 4 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 5 (by decide)) (hOp 5 (by decide)) (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 6 (by decide)) (hOp 6 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 7 (by decide)) (hOp 7 (by decide)) rfl)
    dsimp only
    apply rt_smallInt 6 (by simp [executionIsActive, hact]) (hip 8 (by decide)) (hOp 8 (by decide))
    apply rt_lt hcfg (by simp [executionIsActive, hact]) (hip 9 (by decide)) (hOp 9 (by decide)) hfitIdx hfit6
    apply runsTo_trans (step1_if_false _ _ _ rfl (by simp [executionIsActive, hact]) (hip 10 (by decide)) (hOp 10 (by decide)) rfl (by decide))
    apply runsTo_trans (step1_skip _ _ rfl (by simp [executionIsActive]) (hip 11 (by decide)) (hOp 11 (by decide)) (by decide))
    apply runsTo_trans (step1_else_false _ rfl (hip 12 (by decide)) (hOp 12 (by decide)) rfl)
    dsimp only
    apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg (by simp [executionIsActive, hact]) (hip 13 (by decide)) (hOp 13 (by decide)) (by decide) (by decide)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 14 (by decide)) (hOp 14 (by decide)) rfl)
    apply runsTo_trans (step1_endif _ _ _ rfl (hip 15 (by decide)) (hOp 15 (by decide)) rfl)
    have hlk := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_94
    exact runsTo_trans (step1_invoke _ (ByteArray.mk #[0x3a]) m2v2FnBody_94 roleOps sk rfl hact (hip 16 (by decide)) (hOp 16 (by decide)) rfl hlk hdecRole) (runsTo_refl _)

set_option maxRecDepth 80000 in
/-- Exact step count of `blob1` dispatch tail (`ip = 285..302`) — all 8 inputs execute
    exactly 17 sequential ops (including skipped inactive-branch ops) = 17 steps! -/
theorem whirM2V2_blob1_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (hidx : inputIdx < 8)
    (sk alt : List ByteArray) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (roleOps : Array Opcode)
    (hdecRole : decodeBytecode (m2v2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 17
      { ops := whirM2V2_blob1_ops, ip := 285, codeSep := 0, stack := sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := alt,
        controlStack := .callFrame whirM2V2_blob1_ops 302 0 :: ctrl,
        fnTable := fn, tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hsz : whirM2V2_blob1_ops.size = 302 := whirM2V2_blob1_ops_size
  have hip : ∀ k < 17, 285 + k < whirM2V2_blob1_ops.size := fun k hk => by omega
  have hOp : ∀ (k : Nat) (hk : k < 17),
      whirM2V2_blob1_ops[285 + k]'(hip k hk) =
      (#[.opInputIndex, .opDup, .opSmallInt 4, .opLessThan, .opIf,
         .push (.direct 1) (ByteArray.mk #[0x35]), .opAdd, .opElse,
         .opSmallInt 6, .opLessThan, .opIf,
         .push (.direct 1) (ByteArray.mk #[0x39]), .opElse,
         .push (.direct 1) (ByteArray.mk #[0x3a]), .opEndIf, .opEndIf, .opInvoke])[k]'hk := by
    intro k hk
    have hget : whirM2V2_blob1_ops[285 + k]'(hip k hk) = m2v2B1OpsList[285 + k]'(by rw [← whirM2V2_blob1_ops_toList]; exact hip k hk) := by
      rw [← Array.getElem_toList]; simp [whirM2V2_blob1_ops_toList]
    rw [hget]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                  k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact whirM2V2_blob1_dispatch_gen whirM2V2_blob1_ops hip hOp tx inputIdx cfg hcfg hidx sk alt ctrl hact fn htbl roleOps hdecRole

private theorem whirM2V2_R_loop_forward (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray)
    (hSrc8 : tx.sourceOutputs.size = 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R) :
    ∀ (n i : Nat), i < 8 → 8 - i = n →
      RunsTo (9 * n)
        { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 8 :: sk, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
  intro n; induction n with
  | zero => intro i hi hsub; omega
  | succ m ih =>
    intro i hi hsub
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit8 : FitsNum 8 := fitsNum_small 8 (by first | decide | (dsimp; decide))
    have hact : executionIsActive [.loop 4 false] = true := rfl
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hRi : (tx.sourceOutputs[i]'(by omega)).lockingBytecode = whirM2V2_R := hAllR i hi
    have hRsz : whirM2V2_R.data.size ≤ 10000 := by change whirM2V2_R.size ≤ 10000; rw [whirM2V2_R_size]; decide
    have hsubR : whirM2V2_R_ops.extract 0 whirM2V2_R_ops.size = whirM2V2_R_ops :=
      Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    have hIter8 : RunsTo 8
        { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
          stack := encodeBool (decide (Int.ofNat (i + 1) = 8)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_dup hact (by decide) rfl
      apply runsTo_trans (runsTo_step_eq _ _ .opUtxoBytecode rfl (by decide : 6 < whirM2V2_R_ops.size) rfl (by
        unfold stepOne stepActive
        have hnn : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
        have hto : (Int.ofNat i).toNat = i := rfl
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hfitI, hnn, hto, hUtxo, hRi]
        exact pushChecked_okCfg hcfg hRsz _))
      apply runsTo_trans (runsTo_step_eq _ _ .opActiveBytecode rfl (by decide : 7 < whirM2V2_R_ops.size) rfl (by
        unfold stepOne stepActive
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsubR, whirM2V2_encode_R]
        exact pushChecked_okCfg hcfg hRsz _))
      dsimp only
      apply rt_eqVerify hact (by decide) rfl rfl
      have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by simp only [Int.ofNat_eq_coe]; omega
      apply rt_1add hcfg hact (by decide) rfl hfitI (by rw [hadd]; exact hfitI1)
      rw [hadd]
      apply rt_dup hact (by decide) rfl
      apply rt_smallInt 8 hact (by decide) rfl
      apply rt_numEq hcfg hact (by decide) rfl hfitI1 hfit8
      exact runsTo_refl _
    by_cases hdone : i + 1 = 8
    · have hm0 : m = 0 := by omega
      subst hm0
      have hdec : decide (Int.ofNat (i + 1) = 8) = true := by rw [hdone]; decide
      rw [hdec, hdone] at hIter8
      have h13 : RunsTo 1
          { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool true :: encodeScriptNum 8 :: sk, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }
          { ops := whirM2V2_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 8 :: sk, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } :=
        runsTo_step_eq _ _ .opUntil rfl (by decide : 13 < whirM2V2_R_ops.size) rfl (by unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes])
      exact rt_cast_cost (by decide) (runsTo_trans hIter8 h13)
    · have hdec : decide (Int.ofNat (i + 1) = 8) = false := by
        simp only [decide_eq_false_iff_not]; intro h; exact hdone (Int.ofNat.inj h)
      rw [hdec] at hIter8
      have h13 : RunsTo 1
          { ops := whirM2V2_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool false :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }
          { ops := whirM2V2_R_ops, ip := 5, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } :=
        runsTo_step_eq _ _ .opUntil rfl (by decide : 13 < whirM2V2_R_ops.size) rfl (by unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]; rfl)
      have hrec := ih (i + 1) (by omega) (by omega)
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hIter8 h13) hrec)

/-- **End-to-End 8-Input Dispatch Theorem (`RunsTo 398`):**
    From `whirM2V2_R_ops` at `ip = 0` on ANY input `0..7`, executes all 33 ops of `R.hex`
    (`96` steps), installs all 95 `OP_DEFINE`s of `blob1.hex` (`285` steps), and dispatches
    to the exact role body `m2v2ExpectedRoleBody inputIdx` (`17` steps; total `398` steps)! -/
theorem whirM2V2_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (hidx : inputIdx < 8)
    (hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode =
      ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (m2v2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 398
      { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame whirM2V2_blob1_ops 302 0,
          .callFrame whirM2V2_R_ops 33 0
        ],
        fnTable := whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  have hact0 : executionIsActive [] = true := rfl
  have hfit8 : FitsNum 8 := fitsNum_small 8 (by decide)
  have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
  have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hfit8904 : FitsNum 8904 := fitsNum_small 8904 (by decide)
  have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
  have hPrefSz : (ByteArray.mk #[0x4d, 0xc8, 0x22]).size = 3 := rfl
  have hB1Sz : whirM2V2_blob1.size = 8904 := whirM2V2_blob1_size
  have hU1Ext03 : u1.extract 0 3 = ByteArray.mk #[0x4d, 0xc8, 0x22] := by
    have hu : u1 = ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail := hU1; rw [hu]
    have hassoc : ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail = ByteArray.mk #[0x4d, 0xc8, 0x22] ++ (whirM2V2_blob1 ++ u1Tail) := by apply ba_ext; simp [ba_data_append, Array.append_assoc]
    rw [hassoc]
    have h := m2v2_ba_extract_append_left (ByteArray.mk #[0x4d, 0xc8, 0x22]) (whirM2V2_blob1 ++ u1Tail)
    simpa [hPrefSz] using h
  have hU1Ext3 : u1.extract 3 u1.size = whirM2V2_blob1 ++ u1Tail := by
    have hu : u1 = ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail := hU1; rw [hu]
    have hassoc : ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail = ByteArray.mk #[0x4d, 0xc8, 0x22] ++ (whirM2V2_blob1 ++ u1Tail) := by apply ba_ext; simp [ba_data_append, Array.append_assoc]
    rw [hassoc]
    have h := m2v2_ba_extract_append_right (ByteArray.mk #[0x4d, 0xc8, 0x22]) (whirM2V2_blob1 ++ u1Tail)
    simpa [hPrefSz] using h
  have hU1Le3 : 3 ≤ u1.size := by
    have h : u1.size = (ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail).size := congrArg ByteArray.size hU1
    rw [m2v2_ba_size_append, m2v2_ba_size_append, hPrefSz, hB1Sz] at h; omega
  have hRemLe : 8904 ≤ (whirM2V2_blob1 ++ u1Tail).size := by
    rw [m2v2_ba_size_append, hB1Sz]; omega
  have hRemExt0 : (whirM2V2_blob1 ++ u1Tail).extract 0 8904 = whirM2V2_blob1 := by
    have h := m2v2_ba_extract_append_left whirM2V2_blob1 u1Tail
    simpa [hB1Sz] using h
  have h8904eq : ByteArray.mk #[0xc8, 0x22] = encodeScriptNum 8904 :=
    (encodeScriptNum_of_pos_bytes 8904 [0xc8, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hR_pre : RunsTo 5
      { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply runsTo_trans (runsTo_step_eq
      { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum (Int.ofNat 8) :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      .opTxInputCount rfl (by decide : 0 < whirM2V2_R_ops.size) rfl (by
        unfold stepOne stepActive; simp [hact0, hN8]))
    dsimp only
    apply rt_smallInt 8 hact0 (by decide) rfl
    apply rt_numEqVerify hcfg hact0 (by decide) rfl (fitsNum_small 8 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact0 (by decide) rfl (by decide) (by decide)
    apply runsTo_trans (runsTo_step_eq _ _ .opBegin rfl (by decide : 4 < whirM2V2_R_ops.size) rfl (by
      unfold stepOne; simp [hact0, encodeScriptNum]; rfl))
    exact runsTo_refl _
  have hR_loop := whirM2V2_R_loop_forward tx inputIdx cfg hcfg sk hSrc8 hAllR 8 0 (by decide) rfl
  have hR_post : RunsTo 19
      { ops := whirM2V2_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 8 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirM2V2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame whirM2V2_R_ops 33 0],
        fnTable := [(ByteArray.mk #[0x81], whirM2V2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))) (by decide)
    apply rt_drop hact0 (by decide) rfl
    apply rt_smallInt 1 hact0 (by decide) rfl
    apply rt_inputBytecode hcfg hact0 (by decide) rfl hfit1 hIn1 (by change u1.size ≤ 10000; exact hU1Sz)
    apply rt_smallInt 3 hact0 (by decide) rfl
    apply rt_split hcfg hact0 (by decide) rfl hfit3 hU1Le3
    rw [hU1Ext03, hU1Ext3]
    apply rt_swap hact0 (by decide) rfl
    apply rt_push (.direct 3) (ByteArray.mk #[0x4d, 0xc8, 0x22]) hcfg hact0 (by decide) rfl (by decide) (by decide)
    apply rt_eqVerify hact0 (by decide) rfl rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc8, 0x22]) hcfg hact0 (by decide) rfl (by decide) (by decide)
    rw [h8904eq]
    apply rt_split hcfg hact0 (by decide) rfl hfit8904 hRemLe
    rw [hRemExt0]
    apply rt_drop hact0 (by decide) rfl
    apply rt_dup hact0 (by decide) rfl
    apply rt_sha256 hact0 (by decide) rfl
    rw [whirM2V2_sha256_blob1]
    apply rt_push (.direct 32) whirM2V2_blob1Hash hcfg hact0 (by decide) rfl (by decide) (by decide)
    apply rt_eqVerify hact0 (by decide) rfl rfl
    apply rt_op1Negate hact0 (by decide) rfl
    apply runsTo_trans (define_spec _ (ByteArray.mk #[0x81]) whirM2V2_blob1 sk rfl hact0 (by decide : 30 < whirM2V2_R_ops.size) rfl rfl (Nat.le_trans (by decide : 1 ≤ 7) hcfg.2.2.2) rfl)
    dsimp only
    apply rt_op1Negate hact0 (by decide) rfl
    apply runsTo_trans (step1_invoke _ (ByteArray.mk #[0x81]) whirM2V2_blob1 whirM2V2_blob1_ops sk rfl hact0 (by decide : 32 < whirM2V2_R_ops.size) rfl rfl (by simp [fnLookup]) whirM2V2_decode_blob1)
    exact runsTo_refl _
  have hInst := whirM2V2_blob1_install_table tx inputIdx cfg hcfg sk [] [.callFrame whirM2V2_R_ops 33 0] rfl
  have hDisp := whirM2V2_blob1_dispatch tx inputIdx cfg hcfg hidx sk [] [.callFrame whirM2V2_R_ops 33 0] rfl
    (whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)]) hasWhirM2V2Table_after_R roleOps hdecRole
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hR_pre hR_loop) hR_post) hInst) hDisp)

/-! ## Section 3: Bidirectional `iff` Security Primitives (6 Core Security Checks) -/

theorem m2v2_ops_61_eq : m2v2FnOps_61 = v2FnOps_5 := rfl

private theorem m2v2_fn60_UNP_F_pos :
    FnSpec m2v2FnOps_60 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 7 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 8 ∧
        FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, bs, rest, hbsSz, hcanon, rfl, rfl⟩
  let v : Int := Int.ofNat (decodeNatLE bs.data.toList)
  have hvFit : FitsNum v := fitsNum_canon hcanon
  have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
    rw [ba_data_append, Array.size_append]; change bs.size + 1 = 9; omega
  have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = v :=
    decodeScriptNum_append_zero bs
  have hlt : decide (v < P) = true := decide_eq_true hcanon.2
  let st0 : VmState := {
    ops := m2v2FnOps_60, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s1 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
    bs (ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s2 := step1_bin2num { st0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
    (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega) (by rw [hdec]; exact hvFit)
  rw [hdec] at s2
  have s3 := step1_dup { st0 with stack := encodeScriptNum v :: rest, ip := 3 }
    (encodeScriptNum v) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_push { st0 with stack := encodeScriptNum v :: encodeScriptNum v :: rest, ip := 4 }
    (.direct 9) pGoldilocksBytes
    rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at s4
  have s5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum v :: encodeScriptNum v :: rest, ip := 5 }
    v P (encodeScriptNum v :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvFit fitsNum_P rfl
  rw [hlt] at s5
  have s6 := step1_verify { st0 with stack := encodeBool true :: encodeScriptNum v :: rest, ip := 6 }
    (encodeBool true) (encodeScriptNum v :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  exact runsTo_trans s0 (runsTo_trans s1 (runsTo_trans s2 (runsTo_trans s3 (runsTo_trans s4 (runsTo_trans s5 s6)))))

/-- **Bidirectional `iff` (`fn60` `UNP_F`, 7 ops):** accepts iff canonical `< P`. -/
theorem cert_m2v2_fn60_UNP_F_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray)
    (fuel : Nat) (hfuel : fuel ≥ 7) :
    let st0 : VmState := {
      ops := m2v2FnOps_60, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
      FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) := by
  intro st0 fin
  let v : Int := Int.ofNat (decodeNatLE bs.data.toList)
  constructor
  · intro ⟨hok, _⟩
    have hvNn : 0 ≤ v := Int.ofNat_nonneg _
    have hlt64 : decodeNatLE bs.data.toList < 256 ^ 8 := by
      have h := decodeNatLE_lt_256_pow bs.data.toList
      have hlen : bs.data.toList.length = 8 := hbsSz
      rw [hlen] at h; exact h
    have hvFit : FitsNum v := fitsNum_small (decodeNatLE bs.data.toList) (by
      have : 256 ^ 8 < 256 ^ 10 := by decide
      omega)
    have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
      rw [ba_data_append, Array.size_append]; change bs.size + 1 = 9; omega
    have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = v := decodeScriptNum_append_zero bs
    have hact0 : executionIsActive ([] : List ControlEntry) = true := rfl
    have s0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
    have s1 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
      bs (ByteArray.mk #[0x00]) rest rfl hcfg hact0 (by dsimp [st0]; decide) rfl rfl (by omega)
    have s2 := step1_bin2num { st0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
      (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact0 (by dsimp [st0]; decide) rfl rfl (by omega) (by rw [hdec]; exact hvFit)
    rw [hdec] at s2
    have s3 := step1_dup { st0 with stack := encodeScriptNum v :: rest, ip := 3 }
      (encodeScriptNum v) rest rfl hact0 (by dsimp [st0]; decide) rfl rfl
    have s4 := step1_push { st0 with stack := encodeScriptNum v :: encodeScriptNum v :: rest, ip := 4 }
      (.direct 9) pGoldilocksBytes
      rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks] at s4
    have s5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum v :: encodeScriptNum v :: rest, ip := 5 }
      v P (encodeScriptNum v :: rest) rfl hcfg hact0 (by dsimp [st0]; decide) rfl hvFit fitsNum_P rfl
    have p6 : RunsTo 6 st0 { st0 with stack := encodeBool (decide (v < P)) :: encodeScriptNum v :: rest, ip := 6 } :=
      runsTo_trans s0 (runsTo_trans s1 (runsTo_trans s2 (runsTo_trans s3 (runsTo_trans s4 s5))))
    have hrun6 := p6 (fuel - 6)
    rw [show 6 + (fuel - 6) = fuel by omega] at hrun6
    change (runLoop fuel st0).error = none at hok
    rw [hrun6] at hok
    by_cases hvLt : v < P
    · exact ⟨hvNn, hvLt⟩
    · have hbf : decide (v < P) = false := decide_eq_false hvLt
      rw [hbf] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < m2v2FnOps_60.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: encodeScriptNum v :: rest, ip := 6 } .opVerify =
          fail { st0 with stack := encodeBool false :: encodeScriptNum v :: rest, ip := 6 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact0, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok
      simp [fail] at hok
  · intro hcanon
    have hfull := m2v2_fn60_UNP_F_pos tx idx cfg fn (bs :: rest) [] 7
      (encodeScriptNum v :: rest) [] fn
      ⟨hcfg, rfl, rfl, rfl, bs, rest, hbsSz, hcanon, rfl, rfl⟩ 0 [] rfl (fuel - 7)
    rw [show 7 + (fuel - 7) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 7) { st0 with stack := encodeScriptNum v :: rest, ip := 7 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

/-- **Bidirectional `iff` (`fn61` `UNP_EF`, 24 ops):** accepts iff all 3 limbs canonical `< P`. -/
theorem cert_m2v2_fn61_UNP_EF_iff
    (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (hsz : bs.size = 24) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let e := decodeEF3_24 bs
    let fin := evalOps m2v2FnOps_61 (bs :: rest) tx idx cfg fuel
    (fin.error = none ∧
     fin.stack = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) ↔
      e.canonical := by
  rw [m2v2_ops_61_eq]
  exact cert_v2_fn5_UNP_EF_iff bs rest tx idx cfg hcfg hsz fuel hfuel

private theorem m2v2_fitsNum_nonneg_lt (z : Int) (k : Nat) (hk : k ≤ 99) (h0 : 0 ≤ z)
    (hlt : z < Int.ofNat (256 ^ k)) : FitsNum z := by
  apply fitsNum_of_natAbs_lt z k (by omega)
  cases z with
  | ofNat n => exact Int.ofNat_lt.mp hlt
  | negSucc n => omega

private theorem m2v2_B136_val : B136 = Int.ofNat (256 ^ 17) := by
  have h : 256 ^ 17 = 2 ^ 136 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  change Int.ofNat (2 ^ 136) = Int.ofNat (256 ^ 17)
  rw [h]

private theorem m2v2_pow256_mul (a b : Nat) :
    Int.ofNat (256 ^ a) * Int.ofNat (256 ^ b) = Int.ofNat (256 ^ (a + b)) := by
  change Int.ofNat (256 ^ a * 256 ^ b) = Int.ofNat (256 ^ (a + b))
  rw [← Nat.pow_add]

private theorem m2v2_two_mul_pow256_lt (a : Nat) :
    2 * Int.ofNat (256 ^ a) < Int.ofNat (256 ^ (a + 1)) := by
  have h1 : 256 ^ (a + 1) = 256 ^ a * 256 := Nat.pow_succ 256 a
  have hpos : 0 < 256 ^ a := Nat.pow_pos (by omega)
  have h2 : 2 * 256 ^ a < 256 ^ (a + 1) := by omega
  change Int.ofNat (2 * 256 ^ a) < Int.ofNat (256 ^ (a + 1))
  exact Int.ofNat_lt.mpr h2

/-- **Bidirectional `iff` (`fn50` `UNP_EF_PK17`, 30 ops):** accepts iff all 3 limbs canonical `< P`,
    returning `pack17 ⟨c0, c1, c2⟩`. -/
theorem cert_m2v2_fn50_UNP_EF_PK17_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (bs : ByteArray) (rest : List ByteArray) (hbs : bs.size = 24) :
    let c0 := decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00])
    let c1 := decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00])
    let c2 := decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00])
    let st0 : VmState :=
      { ops := m2v2FnOps_50, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((runLoop 30 st0).error = none ↔ (c0 < P ∧ c1 < P ∧ c2 < P)) ∧
    ((c0 < P ∧ c1 < P ∧ c2 < P) →
      RunsTo 30 st0
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest }) := by
  intro c0 c1 c2 st0
  have h8le24 : 8 ≤ bs.data.size := by change 8 ≤ bs.size; omega
  have hrem1 : (bs.extract 8 bs.size).size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have h8le16 : 8 ≤ (bs.extract 8 bs.size).data.size := by change 8 ≤ (bs.extract 8 bs.size).size; omega
  have hseg1 : (bs.extract 8 bs.size).extract 0 8 = bs.extract 8 16 := by
    apply ba_ext
    rw [ba_data_extract _ _ _ (by omega), ba_data_extract _ _ _ (by omega),
        ba_data_extract _ _ _ (by omega), Array.extract_extract]
    congr 1; omega
  have hseg2 : (bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size = bs.extract 16 24 := by
    rw [hrem1]
    apply ba_ext
    rw [ba_data_extract _ _ _ (by omega), ba_data_extract _ _ _ (by omega),
        ba_data_extract _ _ _ (by omega), Array.extract_extract]
    congr 1; omega
  have hsz0 : (bs.extract 0 8).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsz1 : (bs.extract 8 16).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsz2 : (bs.extract 16 24).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hcatSz : ∀ x : ByteArray, x.size = 8 → (x ++ ByteArray.mk #[0x00]).data.size = 9 := by
    intro x hx
    rw [ba_data_append, Array.size_append]; change x.size + 1 = 9; omega
  have hc0P := decode8_props (bs.extract 0 8) hsz0
  have hc1P := decode8_props (bs.extract 8 16) hsz1
  have hc2P := decode8_props (bs.extract 16 24) hsz2
  have hc0B : 0 ≤ c0 ∧ c0 < Int.ofNat (256 ^ 8) := ⟨hc0P.1, hc0P.2.1⟩
  have hc1B : 0 ≤ c1 ∧ c1 < Int.ofNat (256 ^ 8) := ⟨hc1P.1, hc1P.2.1⟩
  have hc2B : 0 ≤ c2 ∧ c2 < Int.ofNat (256 ^ 8) := ⟨hc2P.1, hc2P.2.1⟩
  have hfit0 : FitsNum c0 := hc0P.2.2.1
  have hfit1 : FitsNum c1 := hc1P.2.2.1
  have hfit2 : FitsNum c2 := hc2P.2.2.1
  let m12 : Int := if c1 > c2 then c1 else c2
  let m012 : Int := if m12 > c0 then m12 else c0
  have hfitM12 : FitsNum m12 := by
    dsimp only [m12]; split
    · exact hfit1
    · exact hfit2
  have hfitM012 : FitsNum m012 := by
    dsimp only [m012]; split
    · exact hfitM12
    · exact hfit0
  have hfitP : FitsNum P := fitsNum_P
  have hltEq : (m012 < P) ↔ (c0 < P ∧ c1 < P ∧ c2 < P) := by
    dsimp only [m012, m12]
    split <;> split <;> constructor <;> intro h <;> omega
  have hPre : RunsTo 23 st0
      { ops := m2v2FnOps_50, ip := 23, codeSep := cs,
        stack := encodeBool (decide (m012 < P)) ::
                 encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    dsimp only [st0]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) = 23)
    apply rt_smallInt 8 rfl (by decide) rfl
    apply rt_split hcfg rfl (by decide) rfl (fitsNum_small 8 (by decide)) h8le24
    apply rt_smallInt 8 rfl (by decide) rfl
    apply rt_split hcfg rfl (by decide) rfl (fitsNum_small 8 (by decide)) h8le16
    rw [hseg1, hseg2]
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz2]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz2]; decide) hfit2
    apply rt_rot rfl (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz0]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz0]; decide) hfit0
    apply rt_rot rfl (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz1]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz1]; decide) hfit1
    apply rt_rot rfl (by decide) rfl
    apply rt_2dup rfl (by decide) rfl
    apply rt_max hcfg rfl (by decide) rfl hfit1 hfit2
    apply rt_smallInt 3 rfl (by decide) rfl
    apply rt_pick hcfg rfl (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_max hcfg rfl (by decide) rfl hfitM12 hfit0
    apply rt_push (.direct 9) _ hcfg rfl (by decide) rfl (by decide) (by decide)
    have hPEq : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
      encodeScriptNum_pGoldilocks.symm
    rw [hPEq]
    apply rt_lt hcfg rfl (by decide) rfl hfitM012 hfitP
    exact runsTo_refl _
  have hSucc : (c0 < P ∧ c1 < P ∧ c2 < P) →
      RunsTo 30 st0
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest } := by
    intro hcan
    have hlt : m012 < P := hltEq.mpr hcan
    have hBpos : (0 : Int) < B136 := by
      rw [m2v2_B136_val]; exact Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
    have hsh : Int.ofNat (2 ^ 136) = B136 := rfl
    have hfit136 : FitsNum (Int.ofNat 136) := fitsNum_small 136 (by decide)
    have h256_8_lt_B : Int.ofNat (256 ^ 8) < B136 := by
      rw [m2v2_B136_val]; exact Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by omega : 1 < 256) (by omega))
    have hs1_0 : 0 ≤ c2 * B136 := Int.mul_nonneg hc2B.1 (by omega)
    have hs1_H : c2 * B136 < Int.ofNat (256 ^ 34) := by
      have h1 : c2 * B136 < B136 * B136 := Int.mul_lt_mul_of_pos_right (by omega) hBpos
      have h2 : B136 * B136 = Int.ofNat (256 ^ 34) := by rw [m2v2_B136_val]; exact m2v2_pow256_mul 17 17
      omega
    have hfitS1 : FitsNum (c2 * B136) := m2v2_fitsNum_nonneg_lt _ 34 (by omega) hs1_0 hs1_H
    have hsum1_H : c1 + c2 * B136 < Int.ofNat (256 ^ 35) := by
      have h1 : c1 < Int.ofNat (256 ^ 34) := by
        have hle : Int.ofNat (256 ^ 8) ≤ Int.ofNat (256 ^ 34) :=
          Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 0 < 256) (by omega : 8 ≤ 34))
        omega
      have h2 : 2 * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 35) := m2v2_two_mul_pow256_lt 34
      omega
    have hfitSum1 : FitsNum (c1 + c2 * B136) := m2v2_fitsNum_nonneg_lt _ 35 (by omega) (by omega) hsum1_H
    have hs2_0 : 0 ≤ (c1 + c2 * B136) * B136 := Int.mul_nonneg (by omega) (by omega)
    have hs2_H : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 52) := by
      have h1 : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 35) * B136 :=
        Int.mul_lt_mul_of_pos_right hsum1_H hBpos
      have h2 : Int.ofNat (256 ^ 35) * B136 = Int.ofNat (256 ^ 52) := by
        rw [m2v2_B136_val]; exact m2v2_pow256_mul 35 17
      omega
    have hfitS2 : FitsNum ((c1 + c2 * B136) * B136) := m2v2_fitsNum_nonneg_lt _ 52 (by omega) hs2_0 hs2_H
    have hres_H : c0 + (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 53) := by
      have h1 : c0 < Int.ofNat (256 ^ 52) := by
        have hle : Int.ofNat (256 ^ 8) ≤ Int.ofNat (256 ^ 52) :=
          Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 0 < 256) (by omega : 8 ≤ 52))
        omega
      have h2 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2v2_two_mul_pow256_lt 52
      omega
    have hfitRes : FitsNum (c0 + (c1 + c2 * B136) * B136) := m2v2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) hres_H
    have hpkEq : c0 + (c1 + c2 * B136) * B136 = pack17 ⟨c0, c1, c2⟩ := by
      unfold pack17 B272; dsimp only
      rw [Int.add_mul, Int.mul_assoc, ← Int.add_assoc]
    have h136Eq : ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) :=
      encodeScriptNum_136.symm
    have hPost : RunsTo 7
        { ops := m2v2FnOps_50, ip := 23, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest } := by
      dsimp only [st0]
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
      apply rt_verify rfl (by decide) rfl (by decide)
      apply rt_push (.direct 2) _ hcfg rfl (by decide) rfl (by decide) (by decide)
      rw [h136Eq]
      apply rt_lshift hcfg rfl (by decide) rfl hfit2 hfit136 (by decide) (by rw [hsh]; exact hfitS1)
      rw [hsh]
      apply rt_add hcfg rfl (by decide) rfl hfit1 hfitS1 hfitSum1
      apply rt_push (.direct 2) _ hcfg rfl (by decide) rfl (by decide) (by decide)
      rw [h136Eq]
      apply rt_lshift hcfg rfl (by decide) rfl hfitSum1 hfit136 (by decide) (by rw [hsh]; exact hfitS2)
      rw [hsh]
      apply rt_add hcfg rfl (by decide) rfl hfit0 hfitS2 hfitRes
      rw [hpkEq]
      exact runsTo_refl _
    have hPre' := hPre
    have hdecT : decide (m012 < P) = true := decide_eq_true hlt
    rw [hdecT] at hPre'
    exact runsTo_trans hPre' hPost
  refine ⟨⟨?_, fun hcan => ?_⟩, hSucc⟩
  · intro herr
    by_cases hcan : c0 < P ∧ c1 < P ∧ c2 < P
    · exact hcan
    · have hnlt : ¬ (m012 < P) := fun h => hcan (hltEq.mp h)
      have hdecF : decide (m012 < P) = false := decide_eq_false hnlt
      have hPre' := hPre
      rw [hdecF] at hPre'
      have hRun23 := hPre' 7
      rw [show (30 : Nat) = 23 + 7 from rfl, hRun23] at herr
      have hop23 : m2v2FnOps_50[23]'(by decide) = .opVerify := rfl
      have hlt23 : (23 : Nat) < m2v2FnOps_50.size := by decide
      have hnge23 : ¬ ((23 : Nat) ≥ m2v2FnOps_50.size) := by decide
      have htb0 : toBool (encodeBool false) = false := rfl
      unfold runLoop at herr
      simp only [unwindFrames, hnge23, ↓reduceIte, hlt23, ↓reduceDIte, hop23] at herr
      unfold stepOne stepActive at herr
      simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htb0, fail] at herr
      unfold runLoop at herr
      simp only at herr
      cases herr
  · have hRun := (hSucc hcan) 0
    rw [show (30 : Nat) = 30 + 0 from rfl, hRun]
    have hge30 : (30 : Nat) ≥ m2v2FnOps_50.size := by decide
    have hnlt30 : ¬ ((30 : Nat) < m2v2FnOps_50.size) := by decide
    unfold runLoop
    simp only [st0, unwindFrames, hge30, hnlt30, ↓reduceIte, ↓reduceDIte, List.isEmpty]

/-- **Bidirectional `iff` (`fn65` `CHK_POW`, 16 ops):**
    `[bound, nonce, state] -> [SHA256(state || 0x03 || nonce)]` succeeds iff `chkPowValid state nonce bound`! -/
theorem cert_m2v2_fn65_CHK_POW_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray)
    (fuel : Nat) (hfuel : fuel ≥ 16) :
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := m2v2FnOps_65, ip := 0, codeSep := 0,
      stack := encodeScriptNum bound :: nonce :: state :: rest,
      altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound := by
  dsimp only
  generalize hh : chkPowNext state nonce = h
  have hshaEq : Sha256.sha256 (state ++ ByteArray.mk #[0x03] ++ nonce) = h := hh
  let st0 : VmState := {
    ops := m2v2FnOps_65, ip := 0, codeSep := 0,
    stack := encodeScriptNum bound :: nonce :: state :: rest,
    altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hact : executionIsActive [] = true := rfl
  have h3eq : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsz1 : (state ++ ByteArray.mk #[0x03]).data.size ≤ 10000 := by
    change (state ++ ByteArray.mk #[0x03]).size ≤ 10000; rw [m2v2_ba_size_append]; change state.size + 1 ≤ 10000; omega
  have hsz2 : (state ++ ByteArray.mk #[0x03] ++ nonce).data.size ≤ 10000 := by
    change (state ++ ByteArray.mk #[0x03] ++ nonce).size ≤ 10000
    rw [m2v2_ba_size_append, m2v2_ba_size_append]; change state.size + 1 + nonce.size ≤ 10000; omega
  have hHsz : h.size = 32 := by rw [← hshaEq]; exact WhirLayer2.sha256_size _
  have h4le : 4 ≤ h.size := by omega
  have hH4sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide)]; omega
  have h5le : (h.extract 0 4 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
    change (h.extract 0 4 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [m2v2_ba_size_append, hH4sz]; decide
  have hValDec : decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) :=
    decodeScriptNum_append_zeroByte _
  have hValLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := hH4sz
    rw [hl] at this; exact this
  have hValFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :=
    fitsNum_of_nonneg_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr (Nat.lt_trans hValLt (by decide : 256 ^ 4 < 256 ^ 8))) (by decide)
  have hPre : RunsTo 15 st0
      { ops := m2v2FnOps_65, ip := 15, codeSep := 0,
        stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_rot hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    rw [h3eq]
    apply rt_cat hcfg hact (by decide) rfl hsz1
    apply rt_rot hact (by decide) rfl
    apply rt_cat hcfg hact (by decide) rfl hsz2
    apply rt_sha256 hact (by decide) rfl
    rw [hshaEq]
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) h4le
    apply rt_drop hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg hact (by decide) rfl h5le
    apply rt_bin2num hcfg hact (by decide) rfl h5le (by rw [hValDec]; exact hValFit)
    rw [hValDec]
    apply rt_rot hact (by decide) rfl
    apply rt_lt hcfg hact (by decide) rfl hValFit hbdFit
    exact runsTo_refl _
  have hFuelEq : fuel = 15 + (fuel - 15) := by omega
  have hFinEq : runLoop fuel st0 = runLoop (fuel - 15)
      { ops := m2v2FnOps_65, ip := 15, codeSep := 0,
        stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hp := hPre (fuel - 15)
    rw [← hFuelEq] at hp
    exact hp
  obtain ⟨k, hk⟩ : ∃ k, fuel - 15 = k + 1 := ⟨fuel - 16, by omega⟩
  change (runLoop fuel st0).error = none ∧ (runLoop fuel st0).stack = h :: rest ↔ _
  rw [show runLoop fuel st0 = runLoop (k + 1)
      { ops := m2v2FnOps_65, ip := 15, codeSep := 0,
        stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      from by rw [← hk]; exact hFinEq]
  have hStep15 : runLoop (k + 1)
      { ops := m2v2FnOps_65, ip := 15, codeSep := 0,
        stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest,
        altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      runLoop k (stepOne
        { ops := m2v2FnOps_65, ip := 15, codeSep := 0,
          stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opVerify) := by
    rw [runLoop.eq_def]; simp only [unwindFrames, show ¬ (15 ≥ m2v2FnOps_65.size) by decide, ↓reduceIte, show (15 : Nat) < m2v2FnOps_65.size by decide, ↓reduceDIte]; rfl
  rw [hStep15]
  by_cases hvalid : chkPowValid state nonce bound
  · have hdec : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = true := by
      unfold chkPowValid at hvalid
      rw [hh, hValDec] at hvalid
      exact decide_eq_true hvalid
    rw [hdec]
    have hst : stepOne
        { ops := m2v2FnOps_65, ip := 15, codeSep := 0, stack := encodeBool true :: h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opVerify =
        { ops := m2v2FnOps_65, ip := 16, codeSep := 0, stack := h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hbt : toBool (encodeBool true) = true := rfl
      unfold stepOne stepActive; simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbt]
    have hdone : runLoop k
        { ops := m2v2FnOps_65, ip := 16, codeSep := 0, stack := h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
        { ops := m2v2FnOps_65, ip := 16, codeSep := 0, stack := h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      cases k with
      | zero => rfl
      | succ k' => rw [runLoop.eq_def]; simp only [unwindFrames, show 16 ≥ m2v2FnOps_65.size by decide, ↓reduceIte, show ¬ (16 < m2v2FnOps_65.size) by decide, ↓reduceDIte, List.isEmpty_nil]
    rw [hst, hdone]
    exact ⟨fun _ => hvalid, fun _ => ⟨rfl, rfl⟩⟩
  · have hdec : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = false := by
      unfold chkPowValid at hvalid
      rw [hh, hValDec] at hvalid
      exact decide_eq_false hvalid
    rw [hdec]
    have hst : stepOne
        { ops := m2v2FnOps_65, ip := 15, codeSep := 0, stack := encodeBool false :: h :: rest,
          altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opVerify =
        fail
          { ops := m2v2FnOps_65, ip := 15, codeSep := 0, stack := encodeBool false :: h :: rest,
            altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .failedVerify := by
      have hbf : toBool (encodeBool false) = false := rfl; unfold stepOne stepActive; simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbf]
    rw [hst, runLoop_error k _ .failedVerify rfl]
    simp [fail, hvalid]

/-- All-zero byte array of exact length `n` (`OP_NUM2BIN(0, n)`). -/
def m2v2ZeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (List.replicate n (0x00 : UInt8)).toArray

/-- **Positive `RunsTo` (`fn30` `CHECK_ZEROPAD`, 13 steps) under any active `ctrl`:** -/
theorem cert_m2v2_fn30_CHECK_ZEROPAD_runsTo
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (n : Nat) (hn : n ≤ buf.size) (hbufSz : buf.size ≤ 10000)
    (rest : List ByteArray)
    (hPad : buf.extract n buf.size = m2v2ZeroBytes (buf.size - n)) :
    RunsTo 13
      { ops := m2v2FnOps_30, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_30, ip := 13, codeSep := cs,
        stack := buf.extract 0 n :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hfitN : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have htailSz : (buf.extract n buf.size).size = buf.size - n := by rw [ba_size_extract buf n buf.size hn]; simp
  have hfitT : FitsNum (Int.ofNat (buf.size - n)) := fitsNum_small (buf.size - n) (by omega)
  have hPre : RunsTo 5
      { ops := m2v2FnOps_30, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_30, ip := 5, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (buf.size - n)) :: encodeScriptNum (Int.ofNat (buf.size - n)) ::
                 buf.extract n buf.size :: buf.extract 0 n :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_split hcfg hact (by decide) rfl hfitN hn
    apply rt_dup hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    change RunsTo _ { ops := m2v2FnOps_30, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat (buf.extract n buf.size).size) :: buf.extract n buf.size :: buf.extract n buf.size :: buf.extract 0 n :: rest, altStack := alt, controlStack := _, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    rw [htailSz]
    apply rt_nip hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    exact runsTo_refl _
  by_cases hrem0 : buf.size - n = 0
  · have hElse : RunsTo 8
        { ops := m2v2FnOps_30, ip := 5, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (buf.size - n)) :: encodeScriptNum (Int.ofNat (buf.size - n)) ::
                   buf.extract n buf.size :: buf.extract 0 n :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_30, ip := 13, codeSep := cs,
          stack := buf.extract 0 n :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [hrem0]
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply runsTo_trans (step1_if_false _ (encodeScriptNum 0) _ rfl hact (by decide : 5 < m2v2FnOps_30.size) rfl rfl (by decide))
      apply runsTo_trans (step1_skip _ (.push .op0 ByteArray.empty) rfl (by simp [executionIsActive]) (by decide : 6 < m2v2FnOps_30.size) rfl (by decide))
      apply runsTo_trans (step1_skip _ .opSwap rfl (by simp [executionIsActive]) (by decide : 7 < m2v2FnOps_30.size) rfl (by decide))
      apply runsTo_trans (step1_skip _ .opNum2Bin rfl (by simp [executionIsActive]) (by decide : 8 < m2v2FnOps_30.size) rfl (by decide))
      apply runsTo_trans (step1_skip _ .opEqualVerify rfl (by simp [executionIsActive]) (by decide : 9 < m2v2FnOps_30.size) rfl (by decide))
      apply runsTo_trans (step1_else_false _ rfl (by decide : 10 < m2v2FnOps_30.size) rfl rfl)
      dsimp only
      apply rt_2drop (by simp [executionIsActive, hact]) (by decide) rfl
      apply runsTo_trans (step1_endif _ _ _ rfl (by decide : 12 < m2v2FnOps_30.size) rfl rfl)
      exact runsTo_refl _
    exact rt_cast_cost (by decide) (runsTo_trans hPre hElse)
  · have hBoolT : toBool (encodeScriptNum (Int.ofNat (buf.size - n))) = true :=
      m2v2_toBool_encode_of_ne_zero (Int.ofNat (buf.size - n)) (by intro hz; exact hrem0 (Int.ofNat.inj hz))
    have hThen : RunsTo 8
        { ops := m2v2FnOps_30, ip := 5, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (buf.size - n)) :: encodeScriptNum (Int.ofNat (buf.size - n)) ::
                   buf.extract n buf.size :: buf.extract 0 n :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_30, ip := 13, codeSep := cs,
          stack := buf.extract 0 n :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply runsTo_trans (step1_if_true _ _ _ rfl hact (by decide : 5 < m2v2FnOps_30.size) rfl rfl hBoolT)
      dsimp only
      apply rt_push .op0 ByteArray.empty hcfg (by simp [executionIsActive, hact]) (by decide) rfl (by decide) (by decide)
      apply rt_swap (by simp [executionIsActive, hact]) (by decide) rfl
      apply rt_num2bin hcfg (by simp [executionIsActive, hact]) (by decide) rfl hfitT (by omega) (fitsNum_small 0 (by decide)) (padScriptNum_zero (buf.size - n))
      apply rt_eqVerify (by simp [executionIsActive, hact]) (by decide) rfl hPad
      apply runsTo_trans (step1_else_true _ rfl (by decide : 10 < m2v2FnOps_30.size) rfl rfl)
      apply runsTo_trans (step1_skip _ .op2Drop rfl (by simp [executionIsActive]) (by decide : 11 < m2v2FnOps_30.size) rfl (by decide))
      apply runsTo_trans (step1_endif _ _ _ rfl (by decide : 12 < m2v2FnOps_30.size) rfl rfl)
      exact runsTo_refl _
    exact rt_cast_cost (by decide) (runsTo_trans hPre hThen)

/-- **Bidirectional `iff` (`fn30` `CHECK_ZEROPAD`, 13 ops):**
    `[n, buf] -> [buf.extract 0 n]` succeeds iff `buf.extract n buf.size = m2v2ZeroBytes (buf.size - n)`! -/
theorem cert_m2v2_fn30_CHECK_ZEROPAD_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (buf : ByteArray) (n : Nat) (hn : n ≤ buf.size) (hbufSz : buf.size ≤ 10000)
    (rest : List ByteArray) :
    let st0 : VmState := {
      ops := m2v2FnOps_30, ip := 0, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
      altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((runLoop 13 st0).error = none ↔ buf.extract n buf.size = m2v2ZeroBytes (buf.size - n)) ∧
    (buf.extract n buf.size = m2v2ZeroBytes (buf.size - n) →
      RunsTo 13 st0 { st0 with ip := 13, stack := buf.extract 0 n :: rest }) := by
  intro st0
  have hPos : buf.extract n buf.size = m2v2ZeroBytes (buf.size - n) →
      RunsTo 13 st0 { st0 with ip := 13, stack := buf.extract 0 n :: rest } :=
    cert_m2v2_fn30_CHECK_ZEROPAD_runsTo tx idx cfg hcfg fn alt cs [] rfl buf n hn hbufSz rest
  refine ⟨⟨?_, fun hPad => by have hrun := hPos hPad 0; rw [Nat.add_zero] at hrun; rw [hrun]; rfl⟩, hPos⟩
  intro hok
  apply Classical.byContradiction; intro hPadNe
  have hact : executionIsActive [] = true := rfl
  have hfitN : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have htailSz : (buf.extract n buf.size).size = buf.size - n := by rw [ba_size_extract buf n buf.size hn]; simp
  have hfitT : FitsNum (Int.ofNat (buf.size - n)) := fitsNum_small (buf.size - n) (by omega)
  have hrem0 : buf.size - n ≠ 0 := by
    intro h0
    have hempty : buf.extract n buf.size = ByteArray.empty := by
      apply ba_ext; apply Array.ext_iff.mpr
      have : (buf.extract n buf.size).data.size = 0 := by rw [← ByteArray.size, htailSz, h0]
      exact ⟨this, fun i hi _ => by omega⟩
    exact hPadNe (by rw [hempty, h0]; rfl)
  have hBoolT : toBool (encodeScriptNum (Int.ofNat (buf.size - n))) = true :=
    m2v2_toBool_encode_of_ne_zero (Int.ofNat (buf.size - n)) (by intro hz; exact hrem0 (Int.ofNat.inj hz))
  have hPre9 : RunsTo 9 st0
      { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
        stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
        altStack := alt, controlStack := [.cond true], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_split hcfg hact (by decide) rfl hfitN hn
    apply rt_dup hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    change RunsTo _ { ops := m2v2FnOps_30, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat (buf.extract n buf.size).size) :: buf.extract n buf.size :: buf.extract n buf.size :: buf.extract 0 n :: rest, altStack := alt, controlStack := _, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
    rw [htailSz]
    apply rt_nip hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply runsTo_trans (step1_if_true _ _ _ rfl hact (by decide : 5 < m2v2FnOps_30.size) rfl rfl hBoolT)
    dsimp only
    apply rt_push .op0 ByteArray.empty hcfg (by simp [executionIsActive, hact]) (by decide) rfl (by decide) (by decide)
    apply rt_swap (by simp [executionIsActive, hact]) (by decide) rfl
    apply rt_num2bin hcfg (by simp [executionIsActive, hact]) (by decide) rfl hfitT (by omega) (fitsNum_small 0 (by decide)) (padScriptNum_zero (buf.size - n))
    exact runsTo_refl _
  have h9 := hPre9 4
  rw [show 9 + 4 = 13 by decide] at h9
  rw [h9, runLoop.eq_def] at hok
  simp only [unwindFrames, show ¬ (9 ≥ m2v2FnOps_30.size) by decide, ↓reduceIte, show (9 : Nat) < m2v2FnOps_30.size by decide, ↓reduceDIte] at hok
  have hs9 : stepOne
      { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
        stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
        altStack := alt, controlStack := [.cond true], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opEqualVerify =
      fail
        { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
          stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
          altStack := alt, controlStack := [.cond true], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .failedVerify := by
    unfold stepOne stepActive; simp [executionIsActive, beq_false_of_ne hPadNe]
  change (runLoop 3 (stepOne _ .opEqualVerify)).error = none at hok
  rw [hs9, runLoop_error 3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-- **Bidirectional `iff` (`fn85` `SPLIT_CHECK_ZEROPAD`, 13 + 13 = 26 steps):**
    `[n, target, buf] -> [buf.extract 0 n]` succeeds iff
    `buf.size = target ∧ n ≤ target ∧ buf.extract n target = m2v2ZeroBytes (target - n)`! -/
theorem cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (alt : List ByteArray) (cs : Nat)
    (buf : ByteArray) (target n : Nat) (hbufSz : buf.size ≤ 10000) (htSz : target ≤ 10000) (hnSz : n ≤ 10000)
    (rest : List ByteArray) :
    let st0 : VmState := {
      ops := m2v2FnOps_85, ip := 0, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
      altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((runLoop 26 st0).error = none ↔
      (buf.size = target ∧ n ≤ target ∧ buf.extract n target = m2v2ZeroBytes (target - n))) ∧
    ((buf.size = target ∧ n ≤ target ∧ buf.extract n target = m2v2ZeroBytes (target - n)) →
      RunsTo 26 st0 { st0 with ip := 13, stack := buf.extract 0 n :: rest }) := by
  intro st0
  have hact : executionIsActive [] = true := rfl
  have hfitB : FitsNum (Int.ofNat buf.size) := fitsNum_small buf.size (by omega)
  have hfitT : FitsNum (Int.ofNat target) := fitsNum_small target (by omega)
  have hfitN : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have hPre6 : RunsTo 6 st0
      { ops := m2v2FnOps_85, ip := 6, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat target) :: encodeScriptNum (Int.ofNat buf.size) ::
                 encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (rfl : (encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest)[2]? = some buf)
    apply rt_size hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (rfl : (encodeScriptNum (Int.ofNat buf.size) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest)[2]? = some (encodeScriptNum (Int.ofNat target)))
    exact runsTo_refl _
  by_cases hEqSz : buf.size = target
  · have h6_10 : RunsTo 4
        { ops := m2v2FnOps_85, ip := 6, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat target) :: encodeScriptNum (Int.ofNat buf.size) ::
                   encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_85, ip := 10, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat n ≤ Int.ofNat target)) ::
                   encodeScriptNum (Int.ofNat n) :: buf :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
      apply rt_numEqVerify hcfg hact (by decide) rfl hfitB hfitT (congrArg Int.ofNat hEqSz)
      apply rt_dup hact (by decide) rfl
      apply rt_rot hact (by decide) rfl
      apply rt_le hcfg hact (by decide) rfl hfitN hfitT
      exact runsTo_refl _
    have hPre10 : RunsTo 10 st0
        { ops := m2v2FnOps_85, ip := 10, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat n ≤ Int.ofNat target)) ::
                   encodeScriptNum (Int.ofNat n) :: buf :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
      rt_cast_cost (by decide) (runsTo_trans hPre6 h6_10)
    by_cases hLe : n ≤ target
    · have hdecLe : decide (Int.ofNat n ≤ Int.ofNat target) = true := by
        simp only [decide_eq_true_eq]; exact Int.ofNat_le.mpr hLe
      rw [hdecLe] at hPre10
      have h10_13 : RunsTo 3
          { ops := m2v2FnOps_85, ip := 10, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum (Int.ofNat n) :: buf :: rest,
            altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := m2v2FnOps_30, ip := 0, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
            altStack := alt, controlStack := [.callFrame m2v2FnOps_85 13 cs],
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
        apply rt_verify hact (by decide) rfl (by decide : toBool (encodeBool true) = true)
        apply rt_push (.direct 1) (ByteArray.mk #[0xb2]) hcfg hact (by decide) rfl (by decide) (by decide)
        have hlk30 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_30
        apply runsTo_trans (step1_invoke { ops := m2v2FnOps_85, ip := 12, codeSep := cs, stack := ByteArray.mk #[0xb2] :: encodeScriptNum (Int.ofNat n) :: buf :: rest, altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } (ByteArray.mk #[0xb2]) m2v2FnBody_30 m2v2FnOps_30 _ rfl hact (by decide : 12 < m2v2FnOps_85.size) rfl rfl hlk30 decode_m2v2FnBody_30)
        exact runsTo_refl _
      have hPre30 := runsTo_trans hPre10 h10_13
      by_cases hPad : buf.extract n target = m2v2ZeroBytes (target - n)
      · have hPad' : buf.extract n buf.size = m2v2ZeroBytes (buf.size - n) := by rw [hEqSz]; exact hPad
        have h30run := cert_m2v2_fn30_CHECK_ZEROPAD_runsTo tx idx cfg hcfg fn alt cs
          [.callFrame m2v2FnOps_85 13 cs] rfl buf n (by omega) hbufSz rest hPad'
        have hUnw := runsTo_unwind
          { ops := m2v2FnOps_30, ip := 13, codeSep := cs, stack := buf.extract 0 n :: rest,
            altStack := alt, controlStack := [.callFrame m2v2FnOps_85 13 cs],
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          m2v2FnOps_85 13 cs [] rfl (by decide : 13 ≥ m2v2FnOps_30.size) rfl
        have hFull : RunsTo 26 st0 { st0 with ip := 13, stack := buf.extract 0 n :: rest } :=
          rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre30 h30run) hUnw)
        have hRun : runLoop 26 st0 = { st0 with ip := 13, stack := buf.extract 0 n :: rest } := by
          have hrun := hFull 0; rw [Nat.add_zero] at hrun; exact hrun
        exact ⟨⟨fun _ => ⟨hEqSz, hLe, hPad⟩, fun _ => by rw [hRun]⟩, fun _ => hFull⟩
      · have hPad' : buf.extract n buf.size ≠ m2v2ZeroBytes (buf.size - n) := by rw [hEqSz]; exact hPad
        have hErr26 : (runLoop 26 st0).error ≠ none := by
          have h13 := hPre30 13
          rw [show 10 + 3 + 13 = 26 by decide] at h13
          rw [h13]
          have hrem0 : buf.size - n ≠ 0 := by
            intro h0
            have htailSz : (buf.extract n buf.size).size = 0 := by rw [ba_size_extract buf n buf.size (by omega)]; simp [h0]
            have hempty : buf.extract n buf.size = ByteArray.empty := by
              apply ba_ext; apply Array.ext_iff.mpr; have hds : (buf.extract n buf.size).data.size = 0 := htailSz; exact ⟨hds, fun i hi _ => by omega⟩
            exact hPad' (by rw [hempty, h0]; rfl)
          have htailSz : (buf.extract n buf.size).size = buf.size - n := by rw [ba_size_extract buf n buf.size (by omega)]; simp
          have hfitRem : FitsNum (Int.ofNat (buf.size - n)) := fitsNum_small (buf.size - n) (by omega)
          have hBoolT : toBool (encodeScriptNum (Int.ofNat (buf.size - n))) = true :=
            m2v2_toBool_encode_of_ne_zero (Int.ofNat (buf.size - n)) (by intro hz; exact hrem0 (Int.ofNat.inj hz))
          have hactC : executionIsActive [.callFrame m2v2FnOps_85 13 cs] = true := rfl
          have hPre9' : RunsTo 9
              { ops := m2v2FnOps_30, ip := 0, codeSep := cs,
                stack := encodeScriptNum (Int.ofNat n) :: buf :: rest,
                altStack := alt, controlStack := [.callFrame m2v2FnOps_85 13 cs],
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
                stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
                altStack := alt, controlStack := [.cond true, .callFrame m2v2FnOps_85 13 cs],
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
            apply rt_split hcfg hactC (by decide) rfl hfitN (by omega)
            apply rt_dup hactC (by decide) rfl
            apply rt_size hactC (by decide) rfl
            change RunsTo _ { ops := m2v2FnOps_30, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat (buf.extract n buf.size).size) :: buf.extract n buf.size :: buf.extract n buf.size :: buf.extract 0 n :: rest, altStack := alt, controlStack := [.callFrame m2v2FnOps_85 13 cs], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
            rw [htailSz]
            apply rt_nip hactC (by decide) rfl
            apply rt_dup hactC (by decide) rfl
            apply runsTo_trans (step1_if_true _ _ _ rfl hactC (by decide : 5 < m2v2FnOps_30.size) rfl rfl hBoolT)
            dsimp only
            apply rt_push .op0 ByteArray.empty hcfg (by simp [executionIsActive, hactC]) (by decide) rfl (by decide) (by decide)
            apply rt_swap (by simp [executionIsActive, hactC]) (by decide) rfl
            apply rt_num2bin hcfg (by simp [executionIsActive, hactC]) (by decide) rfl hfitRem (by omega) (fitsNum_small 0 (by decide)) (padScriptNum_zero (buf.size - n))
            exact runsTo_refl _
          have h9' := hPre9' 4
          rw [show 9 + 4 = 13 by decide] at h9'
          rw [h9', runLoop.eq_def]
          simp only [unwindFrames, show ¬ (9 ≥ m2v2FnOps_30.size) by decide, ↓reduceIte, show (9 : Nat) < m2v2FnOps_30.size by decide, ↓reduceDIte]
          have hs9 : stepOne
              { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
                stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
                altStack := alt, controlStack := [.cond true, .callFrame m2v2FnOps_85 13 cs],
                fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opEqualVerify =
              fail
                { ops := m2v2FnOps_30, ip := 9, codeSep := cs,
                  stack := m2v2ZeroBytes (buf.size - n) :: buf.extract n buf.size :: buf.extract 0 n :: rest,
                  altStack := alt, controlStack := [.cond true, .callFrame m2v2FnOps_85 13 cs],
                  fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .failedVerify := by
            unfold stepOne stepActive; simp [executionIsActive, beq_false_of_ne hPad']
          change (runLoop 3 (stepOne _ .opEqualVerify)).error ≠ none
          rw [hs9, runLoop_error 3 _ .failedVerify rfl]; simp [fail]
        exact ⟨⟨fun hok => absurd hok hErr26, fun h => absurd h.2.2 hPad⟩, fun h => absurd h.2.2 hPad⟩
    · have hdecLe : decide (Int.ofNat n ≤ Int.ofNat target) = false := by
        simp only [decide_eq_false_iff_not]; intro h; exact hLe (Int.ofNat_le.mp h)
      rw [hdecLe] at hPre10
      have hRun : (runLoop 26 st0).error ≠ none := by
        have h10 := hPre10 16
        rw [show 10 + 16 = 26 by decide] at h10
        rw [h10, runLoop.eq_def]
        simp only [unwindFrames, show ¬ (10 ≥ m2v2FnOps_85.size) by decide, ↓reduceIte, show (10 : Nat) < m2v2FnOps_85.size by decide, ↓reduceDIte]
        have hs10 : stepOne
            { ops := m2v2FnOps_85, ip := 10, codeSep := cs, stack := encodeBool false :: encodeScriptNum (Int.ofNat n) :: buf :: rest,
              altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opVerify =
            fail
              { ops := m2v2FnOps_85, ip := 10, codeSep := cs, stack := encodeBool false :: encodeScriptNum (Int.ofNat n) :: buf :: rest,
                altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .failedVerify := by
          have hbf : toBool (encodeBool false) = false := rfl
          unfold stepOne stepActive
          simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbf]
        change (runLoop 15 (stepOne _ .opVerify)).error ≠ none
        rw [hs10, runLoop_error 15 _ .failedVerify rfl]; simp [fail]
      exact ⟨⟨fun hok => absurd hok hRun, fun h => absurd h.2.1 hLe⟩, fun h => absurd h.2.1 hLe⟩
  · have hRun : (runLoop 26 st0).error ≠ none := by
      have h6 := hPre6 20
      rw [show 6 + 20 = 26 by decide] at h6
      rw [h6, runLoop.eq_def]
      simp only [unwindFrames, show ¬ (6 ≥ m2v2FnOps_85.size) by decide, ↓reduceIte, show (6 : Nat) < m2v2FnOps_85.size by decide, ↓reduceDIte]
      have hne : Int.ofNat buf.size ≠ Int.ofNat target := fun h => hEqSz (Int.ofNat.inj h)
      have hs6 : stepOne
          { ops := m2v2FnOps_85, ip := 6, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat target) :: encodeScriptNum (Int.ofNat buf.size) ::
                     encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
            altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opNumEqualVerify =
          fail
            { ops := m2v2FnOps_85, ip := 6, codeSep := cs,
              stack := encodeScriptNum (Int.ofNat target) :: encodeScriptNum (Int.ofNat buf.size) ::
                       encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat target) :: buf :: rest,
              altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .failedVerify := by
        unfold stepOne stepActive
        simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfitB, decodeNum_okCfg_encode hcfg hfitT]
        simp only [beq_false_of_ne hne]; rfl
      change (runLoop 19 (stepOne _ .opNumEqualVerify)).error ≠ none
      rw [hs6, runLoop_error 19 _ .failedVerify rfl]; simp [fail]
    exact ⟨⟨fun hok => absurd hok hRun, fun h => absurd h.1 hEqSz⟩, fun h => absurd h.1 hEqSz⟩

end CashVM.WhirM2Blake3V2Cert
