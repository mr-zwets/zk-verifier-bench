import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13Cert
import CashVM.WhirD13V2Cert
import CashVM.MiniVmV2CertBase
import CashVM.MiniVmV3Bytes
import CashVM.MiniVmV3ShaBlob1
import CashVM.MiniVmV3Decode

/-!
# CashVM.MiniVmV3CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes**
of `minivm-v3/code/R.hex` (`70 B`, 4-input covenant) and `minivm-v3/code/blob1.hex`
(`8,967 B`, 90 `OP_DEFINE`s + 4-input dispatch tail) —
**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.

Certifies:
- 100% of `code/R.hex` (`70/70 B`, 4-input covenant pinning & `SHA256(blob1)` lock)
- 100% of `code/blob1.hex` table install (`90` `OP_DEFINE`s, `270` steps) & 4-input role dispatch
  (`0 -> fn87 ROLE_HEAD`, `1 -> fn88 ROLE_CODE`, `2..3 -> fn89 ROLE_T0`)
- Fast O(1) `fnLookup` lemmas for ALL 90 `OP_DEFINE` entries
- Bidirectional `iff` certifications for `fn41` (`UNP_F`), `fn42` (`UNP_EF`), `fn48` (`CHK_POW`),
  and `fn89` (`ROLE_T0` dual-shard zero-pad `4,800 B / 4,352 B`)
- Exact 53-byte `ROLE_HEAD` (`fn87`) `CTX` output-commitment loop certification
-/

namespace CashVM.MiniVmV3Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes
open CashVM.MiniVmV3Decode

/-! ## Section 0: 90-Entry Table Predicate & Fast `fnLookup` Lemmas -/

/-- Exact 90-element `(id, body)` definition order of `miniVmV3_blob1_ops[0..270)`. -/
def miniVmV3_defPairs : List (ByteArray × ByteArray) := miniVmV3_fnTable.reverse

/-- A function table `tbl` contains the complete 90-function `miniVmV3_blob1` dictionary. -/
def HasMiniVmV3Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = miniVmV3_fnTable ++ tail

theorem hasMiniVmV3Table_self : HasMiniVmV3Table miniVmV3_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasMiniVmV3Table_after_R :
    HasMiniVmV3Table (miniVmV3_fnTable ++ [(ByteArray.mk #[0x81], miniVmV3_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], miniVmV3_blob1)], rfl⟩

theorem mv3FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table tbl)
    {k v : ByteArray} (h : fnLookup miniVmV3_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

private theorem mv3_fnLookup_cons_ne {k1 k2 v : ByteArray} {tl : List (ByteArray × ByteArray)}
    (h : (k1 == k2) = false) : fnLookup ((k1, v) :: tl) k2 = fnLookup tl k2 := by simp [fnLookup, h]

private theorem mv3_fnLookup_nth_of_key {tbl : List (ByteArray × ByteArray)} {i : Nat} {k v : ByteArray}
    (hi : i < tbl.length)
    (hkv : tbl[i]'hi = (k, v))
    (hprev : ((tbl.take i).map Prod.fst).all (fun x => !(x == k)) = true) :
    fnLookup tbl k = some v := by
  induction tbl generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hkv; rw [hkv]; simp [fnLookup]
    | succ j =>
      simp only [List.take_succ_cons, List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hprev
      rw [mv3_fnLookup_cons_ne hprev.1]
      exact ih (by simpa using hi) (by simpa using hkv) hprev.2

private def mv3TblKeys : List ByteArray := [
  (ByteArray.mk #[0x3e]),
  (ByteArray.mk #[0x3d]),
  (ByteArray.mk #[0x3c]),
  (ByteArray.mk #[0x59]),
  (ByteArray.mk #[0x58]),
  (ByteArray.mk #[0x49]),
  (ByteArray.mk #[0x57]),
  (ByteArray.mk #[0x56]),
  (ByteArray.mk #[0x33]),
  (ByteArray.mk #[0x55]),
  (ByteArray.mk #[0x48]),
  (ByteArray.mk #[0x47]),
  (ByteArray.mk #[0x0b]),
  (ByteArray.mk #[0x32]),
  (ByteArray.mk #[0x46]),
  (ByteArray.mk #[0x54]),
  (ByteArray.mk #[0x45]),
  (ByteArray.mk #[0x14]),
  (ByteArray.mk #[0x1a]),
  (ByteArray.mk #[0x22]),
  (ByteArray.mk #[0x05]),
  (ByteArray.mk #[0x28]),
  (ByteArray.mk #[0x13]),
  (ByteArray.mk #[0x0f]),
  ByteArray.empty,
  (ByteArray.mk #[0x08]),
  (ByteArray.mk #[0x53]),
  (ByteArray.mk #[0x52]),
  (ByteArray.mk #[0x51]),
  (ByteArray.mk #[0x50]),
  (ByteArray.mk #[0x4f]),
  (ByteArray.mk #[0x07]),
  (ByteArray.mk #[0x31]),
  (ByteArray.mk #[0x0e]),
  (ByteArray.mk #[0x4e]),
  (ByteArray.mk #[0x19]),
  (ByteArray.mk #[0x0a]),
  (ByteArray.mk #[0x0c]),
  (ByteArray.mk #[0x0d]),
  (ByteArray.mk #[0x12]),
  (ByteArray.mk #[0x4d]),
  (ByteArray.mk #[0x44]),
  (ByteArray.mk #[0x16]),
  (ByteArray.mk #[0x30]),
  (ByteArray.mk #[0x4c]),
  (ByteArray.mk #[0x4b]),
  (ByteArray.mk #[0x04]),
  (ByteArray.mk #[0x09]),
  (ByteArray.mk #[0x4a]),
  (ByteArray.mk #[0x15]),
  (ByteArray.mk #[0x06]),
  (ByteArray.mk #[0x02]),
  (ByteArray.mk #[0x2f]),
  (ByteArray.mk #[0x03]),
  (ByteArray.mk #[0x01]),
  (ByteArray.mk #[0x11]),
  (ByteArray.mk #[0x27]),
  (ByteArray.mk #[0x1c]),
  (ByteArray.mk #[0x21]),
  (ByteArray.mk #[0x2e]),
  (ByteArray.mk #[0x43]),
  (ByteArray.mk #[0x20]),
  (ByteArray.mk #[0x18]),
  (ByteArray.mk #[0x17]),
  (ByteArray.mk #[0x1b]),
  (ByteArray.mk #[0x26]),
  (ByteArray.mk #[0x10]),
  (ByteArray.mk #[0x42]),
  (ByteArray.mk #[0x1f]),
  (ByteArray.mk #[0x25]),
  (ByteArray.mk #[0x1e]),
  (ByteArray.mk #[0x2d]),
  (ByteArray.mk #[0x41]),
  (ByteArray.mk #[0x40]),
  (ByteArray.mk #[0x2c]),
  (ByteArray.mk #[0x3f]),
  (ByteArray.mk #[0x24]),
  (ByteArray.mk #[0x23]),
  (ByteArray.mk #[0x3b]),
  (ByteArray.mk #[0x2b]),
  (ByteArray.mk #[0x3a]),
  (ByteArray.mk #[0x1d]),
  (ByteArray.mk #[0x39]),
  (ByteArray.mk #[0x38]),
  (ByteArray.mk #[0x37]),
  (ByteArray.mk #[0x2a]),
  (ByteArray.mk #[0x29]),
  (ByteArray.mk #[0x36]),
  (ByteArray.mk #[0x35]),
  (ByteArray.mk #[0x34])
]

private theorem mv3_map_fst_fnTable : miniVmV3_fnTable.map Prod.fst = mv3TblKeys := rfl

private theorem mv3_fnLookup_by_pos (i : Nat) (hi : i < miniVmV3_fnTable.length)
    (k v : ByteArray) (hkv : miniVmV3_fnTable[i]'hi = (k, v))
    (hprev : (mv3TblKeys.take i).all (fun x => !(x == k)) = true) :
    fnLookup miniVmV3_fnTable k = some v := by
  apply mv3_fnLookup_nth_of_key hi hkv
  rw [List.map_take, mv3_map_fst_fnTable]; exact hprev

theorem mv3FnLookup_89 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3e]) = some mv3FnBody_89 :=
  mv3_fnLookup_by_pos 0 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_88 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3d]) = some mv3FnBody_88 :=
  mv3_fnLookup_by_pos 1 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_87 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3c]) = some mv3FnBody_87 :=
  mv3_fnLookup_by_pos 2 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_86 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x59]) = some mv3FnBody_86 :=
  mv3_fnLookup_by_pos 3 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_85 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x58]) = some mv3FnBody_85 :=
  mv3_fnLookup_by_pos 4 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_84 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x49]) = some mv3FnBody_84 :=
  mv3_fnLookup_by_pos 5 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_83 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x57]) = some mv3FnBody_83 :=
  mv3_fnLookup_by_pos 6 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_82 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x56]) = some mv3FnBody_82 :=
  mv3_fnLookup_by_pos 7 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_81 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x33]) = some mv3FnBody_81 :=
  mv3_fnLookup_by_pos 8 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_80 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x55]) = some mv3FnBody_80 :=
  mv3_fnLookup_by_pos 9 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_79 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x48]) = some mv3FnBody_79 :=
  mv3_fnLookup_by_pos 10 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_78 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x47]) = some mv3FnBody_78 :=
  mv3_fnLookup_by_pos 11 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_77 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0b]) = some mv3FnBody_77 :=
  mv3_fnLookup_by_pos 12 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_76 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x32]) = some mv3FnBody_76 :=
  mv3_fnLookup_by_pos 13 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_75 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x46]) = some mv3FnBody_75 :=
  mv3_fnLookup_by_pos 14 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_74 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x54]) = some mv3FnBody_74 :=
  mv3_fnLookup_by_pos 15 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_73 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x45]) = some mv3FnBody_73 :=
  mv3_fnLookup_by_pos 16 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_72 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x14]) = some mv3FnBody_72 :=
  mv3_fnLookup_by_pos 17 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_71 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1a]) = some mv3FnBody_71 :=
  mv3_fnLookup_by_pos 18 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_70 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x22]) = some mv3FnBody_70 :=
  mv3_fnLookup_by_pos 19 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_69 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x05]) = some mv3FnBody_69 :=
  mv3_fnLookup_by_pos 20 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_68 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x28]) = some mv3FnBody_68 :=
  mv3_fnLookup_by_pos 21 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_67 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x13]) = some mv3FnBody_67 :=
  mv3_fnLookup_by_pos 22 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_66 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0f]) = some mv3FnBody_66 :=
  mv3_fnLookup_by_pos 23 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_65 : fnLookup miniVmV3_fnTable ByteArray.empty = some mv3FnBody_65 :=
  mv3_fnLookup_by_pos 24 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_64 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x08]) = some mv3FnBody_64 :=
  mv3_fnLookup_by_pos 25 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_63 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x53]) = some mv3FnBody_63 :=
  mv3_fnLookup_by_pos 26 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_62 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x52]) = some mv3FnBody_62 :=
  mv3_fnLookup_by_pos 27 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_61 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x51]) = some mv3FnBody_61 :=
  mv3_fnLookup_by_pos 28 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_60 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x50]) = some mv3FnBody_60 :=
  mv3_fnLookup_by_pos 29 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_59 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4f]) = some mv3FnBody_59 :=
  mv3_fnLookup_by_pos 30 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_58 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x07]) = some mv3FnBody_58 :=
  mv3_fnLookup_by_pos 31 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_57 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x31]) = some mv3FnBody_57 :=
  mv3_fnLookup_by_pos 32 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_56 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0e]) = some mv3FnBody_56 :=
  mv3_fnLookup_by_pos 33 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_55 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4e]) = some mv3FnBody_55 :=
  mv3_fnLookup_by_pos 34 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_54 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x19]) = some mv3FnBody_54 :=
  mv3_fnLookup_by_pos 35 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_53 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0a]) = some mv3FnBody_53 :=
  mv3_fnLookup_by_pos 36 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_52 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0c]) = some mv3FnBody_52 :=
  mv3_fnLookup_by_pos 37 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_51 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x0d]) = some mv3FnBody_51 :=
  mv3_fnLookup_by_pos 38 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_50 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x12]) = some mv3FnBody_50 :=
  mv3_fnLookup_by_pos 39 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_49 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4d]) = some mv3FnBody_49 :=
  mv3_fnLookup_by_pos 40 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_48 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x44]) = some mv3FnBody_48 :=
  mv3_fnLookup_by_pos 41 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_47 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x16]) = some mv3FnBody_47 :=
  mv3_fnLookup_by_pos 42 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_46 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x30]) = some mv3FnBody_46 :=
  mv3_fnLookup_by_pos 43 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_45 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4c]) = some mv3FnBody_45 :=
  mv3_fnLookup_by_pos 44 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_44 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4b]) = some mv3FnBody_44 :=
  mv3_fnLookup_by_pos 45 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_43 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x04]) = some mv3FnBody_43 :=
  mv3_fnLookup_by_pos 46 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_42 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x09]) = some mv3FnBody_42 :=
  mv3_fnLookup_by_pos 47 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_41 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x4a]) = some mv3FnBody_41 :=
  mv3_fnLookup_by_pos 48 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_40 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x15]) = some mv3FnBody_40 :=
  mv3_fnLookup_by_pos 49 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_39 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x06]) = some mv3FnBody_39 :=
  mv3_fnLookup_by_pos 50 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_38 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x02]) = some mv3FnBody_38 :=
  mv3_fnLookup_by_pos 51 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_37 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2f]) = some mv3FnBody_37 :=
  mv3_fnLookup_by_pos 52 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_36 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x03]) = some mv3FnBody_36 :=
  mv3_fnLookup_by_pos 53 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_35 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x01]) = some mv3FnBody_35 :=
  mv3_fnLookup_by_pos 54 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_34 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x11]) = some mv3FnBody_34 :=
  mv3_fnLookup_by_pos 55 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_33 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x27]) = some mv3FnBody_33 :=
  mv3_fnLookup_by_pos 56 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_32 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1c]) = some mv3FnBody_32 :=
  mv3_fnLookup_by_pos 57 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_31 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x21]) = some mv3FnBody_31 :=
  mv3_fnLookup_by_pos 58 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_30 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2e]) = some mv3FnBody_30 :=
  mv3_fnLookup_by_pos 59 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_29 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x43]) = some mv3FnBody_29 :=
  mv3_fnLookup_by_pos 60 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_28 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x20]) = some mv3FnBody_28 :=
  mv3_fnLookup_by_pos 61 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_27 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x18]) = some mv3FnBody_27 :=
  mv3_fnLookup_by_pos 62 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_26 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x17]) = some mv3FnBody_26 :=
  mv3_fnLookup_by_pos 63 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_25 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1b]) = some mv3FnBody_25 :=
  mv3_fnLookup_by_pos 64 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_24 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x26]) = some mv3FnBody_24 :=
  mv3_fnLookup_by_pos 65 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_23 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x10]) = some mv3FnBody_23 :=
  mv3_fnLookup_by_pos 66 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_22 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x42]) = some mv3FnBody_22 :=
  mv3_fnLookup_by_pos 67 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_21 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1f]) = some mv3FnBody_21 :=
  mv3_fnLookup_by_pos 68 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_20 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x25]) = some mv3FnBody_20 :=
  mv3_fnLookup_by_pos 69 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_19 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1e]) = some mv3FnBody_19 :=
  mv3_fnLookup_by_pos 70 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_18 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2d]) = some mv3FnBody_18 :=
  mv3_fnLookup_by_pos 71 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_17 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x41]) = some mv3FnBody_17 :=
  mv3_fnLookup_by_pos 72 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_16 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x40]) = some mv3FnBody_16 :=
  mv3_fnLookup_by_pos 73 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_15 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2c]) = some mv3FnBody_15 :=
  mv3_fnLookup_by_pos 74 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_14 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3f]) = some mv3FnBody_14 :=
  mv3_fnLookup_by_pos 75 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_13 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x24]) = some mv3FnBody_13 :=
  mv3_fnLookup_by_pos 76 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_12 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x23]) = some mv3FnBody_12 :=
  mv3_fnLookup_by_pos 77 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_11 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3b]) = some mv3FnBody_11 :=
  mv3_fnLookup_by_pos 78 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_10 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2b]) = some mv3FnBody_10 :=
  mv3_fnLookup_by_pos 79 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_9 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x3a]) = some mv3FnBody_9 :=
  mv3_fnLookup_by_pos 80 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_8 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x1d]) = some mv3FnBody_8 :=
  mv3_fnLookup_by_pos 81 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_7 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x39]) = some mv3FnBody_7 :=
  mv3_fnLookup_by_pos 82 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_6 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x38]) = some mv3FnBody_6 :=
  mv3_fnLookup_by_pos 83 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_5 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x37]) = some mv3FnBody_5 :=
  mv3_fnLookup_by_pos 84 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_4 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x2a]) = some mv3FnBody_4 :=
  mv3_fnLookup_by_pos 85 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_3 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x29]) = some mv3FnBody_3 :=
  mv3_fnLookup_by_pos 86 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_2 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x36]) = some mv3FnBody_2 :=
  mv3_fnLookup_by_pos 87 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_1 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x35]) = some mv3FnBody_1 :=
  mv3_fnLookup_by_pos 88 (by decide) _ _ rfl (by decide)
theorem mv3FnLookup_0 : fnLookup miniVmV3_fnTable (ByteArray.mk #[0x34]) = some mv3FnBody_0 :=
  mv3_fnLookup_by_pos 89 (by decide) _ _ rfl (by decide)

/-- 4-input cross-input binding property enforced by shipped `minivm-v3/code/R.hex`. -/
def MiniVmV3CrossInputBinding (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = 4 ∧
  tx.sourceOutputs.size = 4 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 8970 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x07, 0x23] ∧
    inp1.unlockingBytecode.extract 3 8970 = codeBlob ∧
    codeBlob.size = 8967 ∧
    Sha256.sha256 codeBlob = codeHash

/-! ## Section 1: 100% Certified Shipped `minivm-v3/code/R.hex` (70/70 B) -/

private theorem miniVmV3_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 4)
    (hSrc4 : tx.sourceOutputs.size = 4)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R) ∧
    ∃ fuel',
      (runLoop fuel'
        { ops := miniVmV3_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 4 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  suffices hgen : ∀ (n : Nat) (i : Nat) (fuel : Nat),
      i < 4 → 4 - i = n →
      (runLoop fuel
        { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none →
      (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R) ∧
      ∃ fuel',
        (runLoop fuel'
          { ops := miniVmV3_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 4 :: initStack, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }).error = none by
    exact hgen (4 - i) i fuel hi rfl hok
  intro n
  induction n with
  | zero => intro i fuel hi hsub _; omega
  | succ m ih =>
    intro i fuel hi hsub hok
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < miniVmV3_R_ops.size)
    rw [h1] at hok; clear h1
    have hs5 : stepOne
        { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
        { ops := miniVmV3_R_ops, ip := 6, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [executionIsActive]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hs5] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < miniVmV3_R_ops.size)
    rw [h2] at hok; clear h2
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have htoNatI : (Int.ofNat i).toNat = i := rfl
    have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
    | some errU =>
      have hs6 : stepOne
          { ops := miniVmV3_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          fail
            { ops := miniVmV3_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } errU := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs6 : stepOne
          { ops := miniVmV3_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          { ops := miniVmV3_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < miniVmV3_R_ops.size)
      rw [h3] at hok; clear h3
      have hs7 : stepOne
          { ops := miniVmV3_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
          { ops := miniVmV3_R_ops, ip := 8, codeSep := 0,
            stack := miniVmV3_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        have hsub : miniVmV3_R_ops.extract 0 miniVmV3_R_ops.size = miniVmV3_R_ops :=
          Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, miniVmV3_encode_R]
        exact pushChecked_okCfg hcfg (by change miniVmV3_R.size ≤ 10000; rw [miniVmV3_R_size]; decide) _
      change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok
      rw [hs7] at hok
      obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < miniVmV3_R_ops.size) rfl rfl
      rw [h4] at hok; clear h4
      obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < miniVmV3_R_ops.size)
      rw [h5s] at hok; clear h5s
      have hs9 : stepOne
          { ops := miniVmV3_R_ops, ip := 9, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
          { ops := miniVmV3_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive unaryNumOp
        have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
      change (runLoop f5 (stepOne _ .op1Add)).error = none at hok
      rw [hs9] at hok
      obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < miniVmV3_R_ops.size)
      rw [h6] at hok; clear h6
      have hs10 : stepOne
          { ops := miniVmV3_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          { ops := miniVmV3_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f6 (stepOne _ .opDup)).error = none at hok
      rw [hs10] at hok
      obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < miniVmV3_R_ops.size)
      rw [h7] at hok; clear h7
      have hs11 : stepOne
          { ops := miniVmV3_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 4) =
          { ops := miniVmV3_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f7 (stepOne _ (.opSmallInt 4))).error = none at hok
      rw [hs11] at hok
      obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < miniVmV3_R_ops.size)
      rw [h8] at hok; clear h8
      have hs12 : stepOne
          { ops := miniVmV3_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
          { ops := miniVmV3_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive binaryCmpOp
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
      change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok
      rw [hs12] at hok
      obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < miniVmV3_R_ops.size)
      rw [h9] at hok; clear h9
      cases m with
      | zero =>
        have hi3 : i = 3 := by omega
        subst hi3
        have hs13 : stepOne
            { ops := miniVmV3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool ((4 : Int) == 4) :: encodeScriptNum 4 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := miniVmV3_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 4 :: initStack, altStack := [],
              controlStack := [], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        have h31 : Int.ofNat (3 + 1) = 4 := rfl
        change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
        rw [show (Int.ofNat (3 + 1) == 4) = ((4 : Int) == 4) from rfl, h31] at hok
        rw [hs13] at hok
        refine ⟨fun k hk1 hk2 => ?_, f9, hok⟩
        have hk3 : k = 3 := by omega
        subst hk3; exact hEqI
      | succ m' =>
        have hne4 : (Int.ofNat (i + 1) == 4) = false := by simp; omega
        have hs13 : stepOne
            { ops := miniVmV3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; rw [hne4]; simp [executionIsActive, encodeBool, toBool, toBoolBytes]; rfl
        have hok' : (runLoop f9 (stepOne
            { ops := miniVmV3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil)).error = none := hok
        rw [hs13] at hok'
        obtain ⟨hTail, fEnd, hEnd⟩ := ih (i + 1) f9 (by omega) (by omega) hok'
        refine ⟨fun k hk1 hk2 => ?_, fEnd, hEnd⟩
        by_cases hki : k = i
        · subst hki; exact hEqI
        · exact hTail k (by omega) hk2

/-- **100% Shipped `minivm-v3/code/R.hex` Covenant Pinning & Code-Hash Authentication Theorem:** -/
theorem miniVmV3_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV3_R)
    (hacc : AcceptsTx tx cfg fuel) :
    MiniVmV3CrossInputBinding tx miniVmV3_R miniVmV3_codeHash := by
  obtain ⟨hEqSz, hAllAcc⟩ := hacc
  have hSrcPos : 0 < tx.sourceOutputs.size := by omega
  have h0acc := hAllAcc 0 hpos
  unfold InputAccepts evalInput at h0acc
  have hIn0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hSrcPos) := Array.getElem?_eq_getElem hSrcPos
  have hR0 : (tx.sourceOutputs[0]'hSrcPos).lockingBytecode = miniVmV3_R := hlock0 hSrcPos
  simp only [hIn0, hSrc0, hR0] at h0acc
  cases hdecU : decodeBytecode (tx.inputs[0]'hpos).unlockingBytecode with
  | none => simp [hdecU] at h0acc
  | some uOps =>
    simp only [hdecU] at h0acc
    by_cases hpush : cfg.requirePushOnlyUnlocking && !allPushOnly uOps
    · simp [hpush] at h0acc
    · simp only [hpush, Bool.false_eq_true, ↓reduceIte] at h0acc
      cases hu : evalOps uOps [] tx 0 cfg fuel with | mk _ _ _ sk _ _ _ _ _ _ err =>
      simp only [hu] at h0acc
      cases err with
      | some e => simp at h0acc
      | none =>
        have hNotP2sh : isP2SH32 miniVmV3_R = none := by decide
        simp only [hNotP2sh, evalScript, miniVmV3_decode_R] at h0acc
        have hok : (evalOps miniVmV3_R_ops sk tx 0 cfg fuel).error = none := by
          cases hle : (evalOps miniVmV3_R_ops sk tx 0 cfg fuel).error with
          | none => rfl
          | some e => rw [hle] at h0acc; simp [hle] at h0acc
        unfold evalOps at hok
        by_cases hN4 : tx.inputs.size = 4
        · have hSrc4 : tx.sourceOutputs.size = 4 := by omega
          have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
          obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < miniVmV3_R_ops.size)
          rw [h1] at hok; clear h1
          have hs0 : stepOne
              { ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := miniVmV3_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN4]; rfl
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hs0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < miniVmV3_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := miniVmV3_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := miniVmV3_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < miniVmV3_R_ops.size)
          rw [h3] at hok; clear h3
          have hs2 : stepOne
              { ops := miniVmV3_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opNumEqualVerify =
              { ops := miniVmV3_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hfit4]
            rfl
          change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
          rw [hs2] at hok
          obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < miniVmV3_R_ops.size)
          rw [h4] at hok; clear h4
          have hs3 : stepOne
              { ops := miniVmV3_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.push .op0 ByteArray.empty) =
              { ops := miniVmV3_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                       show cfg.requireMinimalEncoding = true from hcfg.1]
            exact pushChecked_okCfg hcfg (by decide) _
          change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok
          rw [hs3] at hok
          obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < miniVmV3_R_ops.size)
          rw [h5] at hok; clear h5
          have hs4 : stepOne
              { ops := miniVmV3_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opBegin =
              { ops := miniVmV3_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive]
          change (runLoop f5 (stepOne _ .opBegin)).error = none at hok
          rw [hs4] at hok
          obtain ⟨hAllPin, f14, hok14⟩ := miniVmV3_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hSrc4 f5 hok
          obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < miniVmV3_R_ops.size)
          rw [h15] at hok14; clear h15
          have hs14 : stepOne
              { ops := miniVmV3_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
              { ops := miniVmV3_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14
          rw [hs14] at hok14
          obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < miniVmV3_R_ops.size)
          rw [h16] at hok14; clear h16
          have hs15 : stepOne
              { ops := miniVmV3_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 1) =
              { ops := miniVmV3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14
          rw [hs15] at hok14
          obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < miniVmV3_R_ops.size)
          rw [h17] at hok14; clear h17
          let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
          change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs16 : stepOne
                { ops := miniVmV3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                fail { ops := miniVmV3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                       controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
          | none =>
            have hs16 : stepOne
                { ops := miniVmV3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                { ops := miniVmV3_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16] at hok14
            obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < miniVmV3_R_ops.size)
            rw [h18] at hok14; clear h18
            have hs17 : stepOne
                { ops := miniVmV3_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 3) =
                { ops := miniVmV3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14
            rw [hs17] at hok14
            obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < miniVmV3_R_ops.size)
            rw [h19] at hok14; clear h19
            change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
            by_cases h3gt : 3 > u1.size
            · have hs18 : stepOne
                  { ops := miniVmV3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  fail { ops := miniVmV3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                         controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
            · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt h3gt
              have hs18 : stepOne
                  { ops := miniVmV3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  { ops := miniVmV3_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18] at hok14
              obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < miniVmV3_R_ops.size)
              rw [h20] at hok14; clear h20
              have hs19 : stepOne
                  { ops := miniVmV3_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSwap =
                  { ops := miniVmV3_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14
              rw [hs19] at hok14
              obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < miniVmV3_R_ops.size)
              rw [h21] at hok14; clear h21
              have hs20 : stepOne
                  { ops := miniVmV3_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 3) (ByteArray.mk #[0x4d, 0x07, 0x23])) =
                  { ops := miniVmV3_R_ops, ip := 21, codeSep := 0,
                    stack := ByteArray.mk #[0x4d, 0x07, 0x23] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0x07, 0x23])))).error = none at hok14
              rw [hs20] at hok14
              obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < miniVmV3_R_ops.size) rfl rfl
              rw [h22] at hok14; clear h22
              obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < miniVmV3_R_ops.size)
              rw [h23] at hok14; clear h23
              have h8967 : ByteArray.mk #[0x07, 0x23] = encodeScriptNum 8967 :=
                (encodeScriptNum_of_pos_bytes 8967 [0x07, 0x23] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
              have hs22 : stepOne
                  { ops := miniVmV3_R_ops, ip := 22, codeSep := 0,
                    stack := u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 2) (ByteArray.mk #[0x07, 0x23])) =
                  { ops := miniVmV3_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 8967 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1, h8967]
                exact pushChecked_okCfg hcfg (encodeScriptNum_size_of_fits (fitsNum_small 8967 (by decide))) _
              change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0x07, 0x23])))).error = none at hok14
              rw [hs22] at hok14
              obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < miniVmV3_R_ops.size)
              rw [h24] at hok14; clear h24
              change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
              let rem := u1.extract 3 u1.size
              have hremSz : rem.size = u1.size - 3 := by rw [ba_size_extract u1 3 u1.size h3le]; omega
              by_cases h8gt : 8967 > rem.size
              · have hs23 : stepOne
                    { ops := miniVmV3_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8967 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    fail { ops := miniVmV3_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8967 :: rem :: sk,
                           altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd8 : decodeNum cfg (encodeScriptNum 8967) = .ok 8967 := decodeNum_okCfg_encode hcfg (fitsNum_small 8967 (by decide))
                  rw [hd8]; simp [h8gt]
                rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h8le : 8967 ≤ rem.size := Nat.le_of_not_lt h8gt
                have hs23 : stepOne
                    { ops := miniVmV3_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8967 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    { ops := miniVmV3_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 8967 rem.size :: rem.extract 0 8967 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd8 : decodeNum cfg (encodeScriptNum 8967) = .ok 8967 := decodeNum_okCfg_encode hcfg (fitsNum_small 8967 (by decide))
                  rw [hd8]; simp [h8gt]
                rw [hs23] at hok14
                obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < miniVmV3_R_ops.size)
                rw [h25] at hok14; clear h25
                have hs24 : stepOne
                    { ops := miniVmV3_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 8967 rem.size :: rem.extract 0 8967 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                    { ops := miniVmV3_R_ops, ip := 25, codeSep := 0,
                      stack := rem.extract 0 8967 :: sk, altStack := [], controlStack := [], fnTable := [],
                      tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14
                rw [hs24] at hok14
                obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < miniVmV3_R_ops.size)
                rw [h26] at hok14; clear h26
                let cb := rem.extract 0 8967
                have hs25 : stepOne
                    { ops := miniVmV3_R_ops, ip := 25, codeSep := 0, stack := cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDup =
                    { ops := miniVmV3_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f26 (stepOne _ .opDup)).error = none at hok14
                rw [hs25] at hok14
                obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < miniVmV3_R_ops.size)
                rw [h27] at hok14; clear h27
                have hs26 : stepOne
                    { ops := miniVmV3_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSha256 =
                    { ops := miniVmV3_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14
                rw [hs26] at hok14
                obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < miniVmV3_R_ops.size)
                rw [h28] at hok14; clear h28
                have hs27 : stepOne
                    { ops := miniVmV3_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 32) miniVmV3_codeHash) =
                    { ops := miniVmV3_R_ops, ip := 28, codeSep := 0,
                      stack := miniVmV3_codeHash :: Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f28 (stepOne _ (.push (.direct 32) miniVmV3_codeHash))).error = none at hok14
                rw [hs27] at hok14
                obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < miniVmV3_R_ops.size) rfl rfl
                have hcbEq : u1.extract 3 8970 = cb := by
                  symm; exact ba_extract_extract u1 3 u1.size 0 8967 (by omega) (by omega)
                have hcbSz : cb.size = 8967 := by rw [ba_size_extract rem 0 8967 (by decide)]; omega
                have hu1_ge : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≥ 8970 := by
                  change u1.size ≥ 8970; omega
                exact ⟨hN4, hSrc4, fun k hk => hAllPin k (Nat.zero_le k) (by omega),
                       tx.inputs[1]'(by omega), cb, hIn1, hu1_ge, hHdrEq, hcbEq, hcbSz, hHashEq⟩
        · obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < miniVmV3_R_ops.size)
          rw [h1] at hok; clear h1
          have hStep0 : stepOne
              { ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := miniVmV3_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hStep0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < miniVmV3_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := miniVmV3_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := miniVmV3_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < miniVmV3_R_ops.size)
          rw [h3] at hok; clear h3
          have hne4 : (Int.ofNat tx.inputs.size == 4) = false := by simp; omega
          have hd4 : decodeNum cfg (encodeScriptNum 4) = .ok 4 := decodeNum_okCfg_encode hcfg (fitsNum_small 4 (by decide))
          cases hdec : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs2 : stepOne
                { ops := miniVmV3_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := miniVmV3_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } e := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ e rfl] at hok; simp [fail] at hok
          | ok av =>
            have hav : av = Int.ofNat tx.inputs.size := by
              unfold decodeNum at hdec
              split at hdec
              · cases hdec
              · split at hdec
                · cases hdec
                · rw [decode_encode_id] at hdec; exact (Except.ok.inj hdec).symm
            subst hav
            have hs2 : stepOne
                { ops := miniVmV3_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := miniVmV3_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, hd4, hne4]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-! ## Section 2: 100% Certified Shipped `blob1.hex` 90-Function Installer & 4-Input Dispatch -/

private theorem mv3_define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip + 2 < st.ops.size)
    (hop0 : st.ops[st.ip]'(by omega) = .push pk1 bodyBytes)
    (hop1 : st.ops[st.ip + 1]'(by omega) = .push pk2 idBytes)
    (hop2 : st.ops[st.ip + 2]'hip = .opDefine)
    (hmin1 : isMinimalPush pk1 bodyBytes = true) (hmin2 : isMinimalPush pk2 idBytes = true)
    (hszB : bodyBytes.size ≤ 10000) (hszI : idBytes.size ≤ 7)
    (hfresh : fnLookup st.fnTable idBytes = none) :
    RunsTo 3 st { st with fnTable := (idBytes, bodyBytes) :: st.fnTable, ip := st.ip + 3 } := by
  have h1 := step1_push st pk1 bodyBytes he hcfg hact (by omega) hop0 hmin1 hszB
  have h2 := step1_push { st with stack := bodyBytes :: st.stack, ip := st.ip + 1 }
    pk2 idBytes he hcfg hact (by dsimp; omega) (by simpa using hop1) hmin2 (by change idBytes.size ≤ 10000; omega)
  have h3 := define_spec { st with stack := idBytes :: bodyBytes :: st.stack, ip := st.ip + 2 }
    idBytes bodyBytes st.stack he hact (by dsimp; omega) (by simpa using hop2) rfl
    (Nat.le_trans hszI hcfg.2.2.2) hfresh
  simpa [Nat.add_assoc] using runsTo_trans (runsTo_trans h1 h2) h3

private def mv3CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def mv3CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => mv3CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def mv3CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => mv3CheckDefTriple ops ip idB bodyB && mv3CheckDefPairs ops (ip + 3) rest

private def mv3IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && mv3IdsDistinct ks

private theorem mv3_encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  have hge128 : ¬ ((UInt8.ofNat n).toNat ≥ 128) := by rw [uint8_ofNat_toNat_mod]; omega
  exact encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
    (by simp)
    (by
      intro h; simp only [List.getLast?_singleton, Option.some.injEq] at h
      have h0 : (UInt8.ofNat n).toNat = 0 := congrArg UInt8.toNat h
      rw [uint8_ofNat_toNat_mod] at h0; omega)
    (by simp [decodeNatLE, uint8_ofNat_toNat_mod]; omega)
    (by omega)
    (by simp [attachSign, hge128]; omega)

private theorem mv3_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : mv3CheckDefPairs ops ip pairs = true)
    (hdist : mv3IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [mv3CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, mv3IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold mv3CheckDefTriple mv3CheckDefTripleOps at htriple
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
                  have hr := mv3_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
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
                  rw [mv3_encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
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

private def mv3Blob1Keys : List ByteArray := miniVmV3_defPairs.map Prod.fst

set_option maxRecDepth 40000 in
private theorem mv3Blob1_ids_distinct : mv3IdsDistinct mv3Blob1Keys = true := by decide

set_option maxRecDepth 20000 in
private theorem mv3Blob1_no_neg1 : mv3Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = false := by decide

private def mv3CheckDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    mv3CheckDefTripleOps o0 o1 o2 idB bodyB && mv3CheckDefPairsList rest ps
  | _, _ :: _ => false

private theorem mv3CheckDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      mv3CheckDefPairsList (ops.toList.drop ip) ps = true →
      mv3CheckDefPairs ops ip ps = true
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
          simp only [mv3CheckDefPairsList, Bool.and_eq_true] at h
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
          unfold mv3CheckDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, mv3CheckDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold mv3CheckDefTriple
          rw [ho0, ho1, ho2]; exact h.1

private def mv3Blob1OpsList : List Opcode := [
  .push (.direct 12) mv3FnBody_0, .push (.direct 1) (ByteArray.mk #[0x34]), .opDefine,
  .push (.direct 12) mv3FnBody_1, .push (.direct 1) (ByteArray.mk #[0x35]), .opDefine,
  .push (.direct 12) mv3FnBody_2, .push (.direct 1) (ByteArray.mk #[0x36]), .opDefine,
  .push (.direct 8) mv3FnBody_3, .push (.direct 1) (ByteArray.mk #[0x29]), .opDefine,
  .push (.direct 8) mv3FnBody_4, .push (.direct 1) (ByteArray.mk #[0x2a]), .opDefine,
  .push (.direct 14) mv3FnBody_5, .push (.direct 1) (ByteArray.mk #[0x37]), .opDefine,
  .push (.direct 14) mv3FnBody_6, .push (.direct 1) (ByteArray.mk #[0x38]), .opDefine,
  .push (.direct 15) mv3FnBody_7, .push (.direct 1) (ByteArray.mk #[0x39]), .opDefine,
  .push (.direct 6) mv3FnBody_8, .push (.direct 1) (ByteArray.mk #[0x1d]), .opDefine,
  .push (.direct 16) mv3FnBody_9, .push (.direct 1) (ByteArray.mk #[0x3a]), .opDefine,
  .push (.direct 10) mv3FnBody_10, .push (.direct 1) (ByteArray.mk #[0x2b]), .opDefine,
  .push (.direct 14) mv3FnBody_11, .push (.direct 1) (ByteArray.mk #[0x3b]), .opDefine,
  .push (.direct 8) mv3FnBody_12, .push (.direct 1) (ByteArray.mk #[0x23]), .opDefine,
  .push (.direct 8) mv3FnBody_13, .push (.direct 1) (ByteArray.mk #[0x24]), .opDefine,
  .push (.direct 20) mv3FnBody_14, .push (.direct 1) (ByteArray.mk #[0x3f]), .opDefine,
  .push (.direct 13) mv3FnBody_15, .push (.direct 1) (ByteArray.mk #[0x2c]), .opDefine,
  .push (.direct 23) mv3FnBody_16, .push (.direct 1) (ByteArray.mk #[0x40]), .opDefine,
  .push (.direct 23) mv3FnBody_17, .push (.direct 1) (ByteArray.mk #[0x41]), .opDefine,
  .push (.direct 14) mv3FnBody_18, .push (.direct 1) (ByteArray.mk #[0x2d]), .opDefine,
  .push (.direct 9) mv3FnBody_19, .push (.direct 1) (ByteArray.mk #[0x1e]), .opDefine,
  .push (.direct 11) mv3FnBody_20, .push (.direct 1) (ByteArray.mk #[0x25]), .opDefine,
  .push (.direct 10) mv3FnBody_21, .push (.direct 1) (ByteArray.mk #[0x1f]), .opDefine,
  .push (.direct 31) mv3FnBody_22, .push (.direct 1) (ByteArray.mk #[0x42]), .opDefine,
  .push (.direct 4) mv3FnBody_23, .opSmallInt 16, .opDefine,
  .push (.direct 14) mv3FnBody_24, .push (.direct 1) (ByteArray.mk #[0x26]), .opDefine,
  .push (.direct 10) mv3FnBody_25, .push (.direct 1) (ByteArray.mk #[0x1b]), .opDefine,
  .push (.direct 10) mv3FnBody_26, .push (.direct 1) (ByteArray.mk #[0x17]), .opDefine,
  .push (.direct 9) mv3FnBody_27, .push (.direct 1) (ByteArray.mk #[0x18]), .opDefine,
  .push (.direct 12) mv3FnBody_28, .push (.direct 1) (ByteArray.mk #[0x20]), .opDefine,
  .push (.direct 44) mv3FnBody_29, .push (.direct 1) (ByteArray.mk #[0x43]), .opDefine,
  .push (.direct 18) mv3FnBody_30, .push (.direct 1) (ByteArray.mk #[0x2e]), .opDefine,
  .push (.direct 18) mv3FnBody_31, .push (.direct 1) (ByteArray.mk #[0x21]), .opDefine,
  .push (.direct 13) mv3FnBody_32, .push (.direct 1) (ByteArray.mk #[0x1c]), .opDefine,
  .push (.direct 35) mv3FnBody_33, .push (.direct 1) (ByteArray.mk #[0x27]), .opDefine,
  .push (.direct 12) mv3FnBody_34, .push (.direct 1) (ByteArray.mk #[0x11]), .opDefine,
  .push (.direct 37) mv3FnBody_35, .opSmallInt 1, .opDefine,
  .push (.direct 70) mv3FnBody_36, .opSmallInt 3, .opDefine,
  .push (.direct 26) mv3FnBody_37, .push (.direct 1) (ByteArray.mk #[0x2f]), .opDefine,
  .push (.direct 43) mv3FnBody_38, .opSmallInt 2, .opDefine,
  .push .pushData1 mv3FnBody_39, .opSmallInt 6, .opDefine,
  .push (.direct 42) mv3FnBody_40, .push (.direct 1) (ByteArray.mk #[0x15]), .opDefine,
  .push (.direct 8) mv3FnBody_41, .push (.direct 1) (ByteArray.mk #[0x4a]), .opDefine,
  .push (.direct 36) mv3FnBody_42, .opSmallInt 9, .opDefine,
  .push (.direct 20) mv3FnBody_43, .opSmallInt 4, .opDefine,
  .push (.direct 43) mv3FnBody_44, .push (.direct 1) (ByteArray.mk #[0x4b]), .opDefine,
  .push .pushData1 mv3FnBody_45, .push (.direct 1) (ByteArray.mk #[0x4c]), .opDefine,
  .push (.direct 7) mv3FnBody_46, .push (.direct 1) (ByteArray.mk #[0x30]), .opDefine,
  .push (.direct 52) mv3FnBody_47, .push (.direct 1) (ByteArray.mk #[0x16]), .opDefine,
  .push (.direct 15) mv3FnBody_48, .push (.direct 1) (ByteArray.mk #[0x44]), .opDefine,
  .push .pushData2 mv3FnBody_49, .push (.direct 1) (ByteArray.mk #[0x4d]), .opDefine,
  .push (.direct 49) mv3FnBody_50, .push (.direct 1) (ByteArray.mk #[0x12]), .opDefine,
  .push .pushData1 mv3FnBody_51, .opSmallInt 13, .opDefine,
  .push .pushData1 mv3FnBody_52, .opSmallInt 12, .opDefine,
  .push (.direct 57) mv3FnBody_53, .opSmallInt 10, .opDefine,
  .push (.direct 57) mv3FnBody_54, .push (.direct 1) (ByteArray.mk #[0x19]), .opDefine,
  .push .pushData1 mv3FnBody_55, .push (.direct 1) (ByteArray.mk #[0x4e]), .opDefine,
  .push (.direct 44) mv3FnBody_56, .opSmallInt 14, .opDefine,
  .push .pushData1 mv3FnBody_57, .push (.direct 1) (ByteArray.mk #[0x31]), .opDefine,
  .push (.direct 49) mv3FnBody_58, .opSmallInt 7, .opDefine,
  .push .pushData2 mv3FnBody_59, .push (.direct 1) (ByteArray.mk #[0x4f]), .opDefine,
  .push .pushData2 mv3FnBody_60, .push (.direct 1) (ByteArray.mk #[0x50]), .opDefine,
  .push (.direct 64) mv3FnBody_61, .push (.direct 1) (ByteArray.mk #[0x51]), .opDefine,
  .push .pushData2 mv3FnBody_62, .push (.direct 1) (ByteArray.mk #[0x52]), .opDefine,
  .push .pushData1 mv3FnBody_63, .push (.direct 1) (ByteArray.mk #[0x53]), .opDefine,
  .push (.direct 13) mv3FnBody_64, .opSmallInt 8, .opDefine,
  .push (.direct 5) mv3FnBody_65, .push .op0 ByteArray.empty, .opDefine,
  .push (.direct 38) mv3FnBody_66, .opSmallInt 15, .opDefine,
  .push (.direct 36) mv3FnBody_67, .push (.direct 1) (ByteArray.mk #[0x13]), .opDefine,
  .push (.direct 12) mv3FnBody_68, .push (.direct 1) (ByteArray.mk #[0x28]), .opDefine,
  .push (.direct 9) mv3FnBody_69, .opSmallInt 5, .opDefine,
  .push (.direct 12) mv3FnBody_70, .push (.direct 1) (ByteArray.mk #[0x22]), .opDefine,
  .push (.direct 13) mv3FnBody_71, .push (.direct 1) (ByteArray.mk #[0x1a]), .opDefine,
  .push (.direct 13) mv3FnBody_72, .push (.direct 1) (ByteArray.mk #[0x14]), .opDefine,
  .push (.direct 46) mv3FnBody_73, .push (.direct 1) (ByteArray.mk #[0x45]), .opDefine,
  .push (.direct 33) mv3FnBody_74, .push (.direct 1) (ByteArray.mk #[0x54]), .opDefine,
  .push (.direct 33) mv3FnBody_75, .push (.direct 1) (ByteArray.mk #[0x46]), .opDefine,
  .push (.direct 29) mv3FnBody_76, .push (.direct 1) (ByteArray.mk #[0x32]), .opDefine,
  .push (.direct 23) mv3FnBody_77, .opSmallInt 11, .opDefine,
  .push (.direct 44) mv3FnBody_78, .push (.direct 1) (ByteArray.mk #[0x47]), .opDefine,
  .push .pushData1 mv3FnBody_79, .push (.direct 1) (ByteArray.mk #[0x48]), .opDefine,
  .push .pushData1 mv3FnBody_80, .push (.direct 1) (ByteArray.mk #[0x55]), .opDefine,
  .push (.direct 40) mv3FnBody_81, .push (.direct 1) (ByteArray.mk #[0x33]), .opDefine,
  .push .pushData1 mv3FnBody_82, .push (.direct 1) (ByteArray.mk #[0x56]), .opDefine,
  .push .pushData2 mv3FnBody_83, .push (.direct 1) (ByteArray.mk #[0x57]), .opDefine,
  .push .pushData1 mv3FnBody_84, .push (.direct 1) (ByteArray.mk #[0x49]), .opDefine,
  .push .pushData2 mv3FnBody_85, .push (.direct 1) (ByteArray.mk #[0x58]), .opDefine,
  .push .pushData1 mv3FnBody_86, .push (.direct 1) (ByteArray.mk #[0x59]), .opDefine,
  .push .pushData2 mv3FnBody_87, .push (.direct 1) (ByteArray.mk #[0x3c]), .opDefine,
  .push .pushData1 mv3FnBody_88, .push (.direct 1) (ByteArray.mk #[0x3d]), .opDefine,
  .push .pushData2 mv3FnBody_89, .push (.direct 1) (ByteArray.mk #[0x3e]), .opDefine,
  .opInputIndex, .opSmallInt 2, .opMin, .push (.direct 1) (ByteArray.mk #[0x3c]), .opAdd, .opInvoke
]

set_option maxRecDepth 80000 in
private theorem mv3_blob1_ops_toList_eq : miniVmV3_blob1_ops.toList = mv3Blob1OpsList := by
  unfold miniVmV3_blob1_ops
  rw [List.toList_toArray]
  rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 160000 in
private theorem mv3Blob1_checkDefPairs : mv3CheckDefPairs miniVmV3_blob1_ops 0 miniVmV3_defPairs = true := by
  apply mv3CheckDefPairs_of_list
  have hrev : miniVmV3_defPairs = [((ByteArray.mk #[0x34]), mv3FnBody_0), ((ByteArray.mk #[0x35]), mv3FnBody_1), ((ByteArray.mk #[0x36]), mv3FnBody_2), ((ByteArray.mk #[0x29]), mv3FnBody_3), ((ByteArray.mk #[0x2a]), mv3FnBody_4), ((ByteArray.mk #[0x37]), mv3FnBody_5), ((ByteArray.mk #[0x38]), mv3FnBody_6), ((ByteArray.mk #[0x39]), mv3FnBody_7), ((ByteArray.mk #[0x1d]), mv3FnBody_8), ((ByteArray.mk #[0x3a]), mv3FnBody_9), ((ByteArray.mk #[0x2b]), mv3FnBody_10), ((ByteArray.mk #[0x3b]), mv3FnBody_11), ((ByteArray.mk #[0x23]), mv3FnBody_12), ((ByteArray.mk #[0x24]), mv3FnBody_13), ((ByteArray.mk #[0x3f]), mv3FnBody_14), ((ByteArray.mk #[0x2c]), mv3FnBody_15), ((ByteArray.mk #[0x40]), mv3FnBody_16), ((ByteArray.mk #[0x41]), mv3FnBody_17), ((ByteArray.mk #[0x2d]), mv3FnBody_18), ((ByteArray.mk #[0x1e]), mv3FnBody_19), ((ByteArray.mk #[0x25]), mv3FnBody_20), ((ByteArray.mk #[0x1f]), mv3FnBody_21), ((ByteArray.mk #[0x42]), mv3FnBody_22), ((ByteArray.mk #[0x10]), mv3FnBody_23), ((ByteArray.mk #[0x26]), mv3FnBody_24), ((ByteArray.mk #[0x1b]), mv3FnBody_25), ((ByteArray.mk #[0x17]), mv3FnBody_26), ((ByteArray.mk #[0x18]), mv3FnBody_27), ((ByteArray.mk #[0x20]), mv3FnBody_28), ((ByteArray.mk #[0x43]), mv3FnBody_29), ((ByteArray.mk #[0x2e]), mv3FnBody_30), ((ByteArray.mk #[0x21]), mv3FnBody_31), ((ByteArray.mk #[0x1c]), mv3FnBody_32), ((ByteArray.mk #[0x27]), mv3FnBody_33), ((ByteArray.mk #[0x11]), mv3FnBody_34), ((ByteArray.mk #[0x01]), mv3FnBody_35), ((ByteArray.mk #[0x03]), mv3FnBody_36), ((ByteArray.mk #[0x2f]), mv3FnBody_37), ((ByteArray.mk #[0x02]), mv3FnBody_38), ((ByteArray.mk #[0x06]), mv3FnBody_39), ((ByteArray.mk #[0x15]), mv3FnBody_40), ((ByteArray.mk #[0x4a]), mv3FnBody_41), ((ByteArray.mk #[0x09]), mv3FnBody_42), ((ByteArray.mk #[0x04]), mv3FnBody_43), ((ByteArray.mk #[0x4b]), mv3FnBody_44), ((ByteArray.mk #[0x4c]), mv3FnBody_45), ((ByteArray.mk #[0x30]), mv3FnBody_46), ((ByteArray.mk #[0x16]), mv3FnBody_47), ((ByteArray.mk #[0x44]), mv3FnBody_48), ((ByteArray.mk #[0x4d]), mv3FnBody_49), ((ByteArray.mk #[0x12]), mv3FnBody_50), ((ByteArray.mk #[0x0d]), mv3FnBody_51), ((ByteArray.mk #[0x0c]), mv3FnBody_52), ((ByteArray.mk #[0x0a]), mv3FnBody_53), ((ByteArray.mk #[0x19]), mv3FnBody_54), ((ByteArray.mk #[0x4e]), mv3FnBody_55), ((ByteArray.mk #[0x0e]), mv3FnBody_56), ((ByteArray.mk #[0x31]), mv3FnBody_57), ((ByteArray.mk #[0x07]), mv3FnBody_58), ((ByteArray.mk #[0x4f]), mv3FnBody_59), ((ByteArray.mk #[0x50]), mv3FnBody_60), ((ByteArray.mk #[0x51]), mv3FnBody_61), ((ByteArray.mk #[0x52]), mv3FnBody_62), ((ByteArray.mk #[0x53]), mv3FnBody_63), ((ByteArray.mk #[0x08]), mv3FnBody_64), (ByteArray.empty, mv3FnBody_65), ((ByteArray.mk #[0x0f]), mv3FnBody_66), ((ByteArray.mk #[0x13]), mv3FnBody_67), ((ByteArray.mk #[0x28]), mv3FnBody_68), ((ByteArray.mk #[0x05]), mv3FnBody_69), ((ByteArray.mk #[0x22]), mv3FnBody_70), ((ByteArray.mk #[0x1a]), mv3FnBody_71), ((ByteArray.mk #[0x14]), mv3FnBody_72), ((ByteArray.mk #[0x45]), mv3FnBody_73), ((ByteArray.mk #[0x54]), mv3FnBody_74), ((ByteArray.mk #[0x46]), mv3FnBody_75), ((ByteArray.mk #[0x32]), mv3FnBody_76), ((ByteArray.mk #[0x0b]), mv3FnBody_77), ((ByteArray.mk #[0x47]), mv3FnBody_78), ((ByteArray.mk #[0x48]), mv3FnBody_79), ((ByteArray.mk #[0x55]), mv3FnBody_80), ((ByteArray.mk #[0x33]), mv3FnBody_81), ((ByteArray.mk #[0x56]), mv3FnBody_82), ((ByteArray.mk #[0x57]), mv3FnBody_83), ((ByteArray.mk #[0x49]), mv3FnBody_84), ((ByteArray.mk #[0x58]), mv3FnBody_85), ((ByteArray.mk #[0x59]), mv3FnBody_86), ((ByteArray.mk #[0x3c]), mv3FnBody_87), ((ByteArray.mk #[0x3d]), mv3FnBody_88), ((ByteArray.mk #[0x3e]), mv3FnBody_89)] := rfl
  rw [mv3_blob1_ops_toList_eq, hrev]
  unfold mv3Blob1OpsList
  simp only [List.drop_zero, mv3CheckDefPairsList, mv3CheckDefTripleOps,
             beq_self_eq_true, Bool.true_and, Bool.and_true, isMinimalPush, ByteArray.size,
             mv3FnBody_0_size, mv3FnBody_1_size, mv3FnBody_2_size, mv3FnBody_3_size, mv3FnBody_4_size, mv3FnBody_5_size, mv3FnBody_6_size, mv3FnBody_7_size, mv3FnBody_8_size, mv3FnBody_9_size, mv3FnBody_10_size, mv3FnBody_11_size, mv3FnBody_12_size, mv3FnBody_13_size, mv3FnBody_14_size, mv3FnBody_15_size, mv3FnBody_16_size, mv3FnBody_17_size, mv3FnBody_18_size, mv3FnBody_19_size, mv3FnBody_20_size, mv3FnBody_21_size, mv3FnBody_22_size, mv3FnBody_23_size, mv3FnBody_24_size, mv3FnBody_25_size, mv3FnBody_26_size, mv3FnBody_27_size, mv3FnBody_28_size, mv3FnBody_29_size, mv3FnBody_30_size, mv3FnBody_31_size, mv3FnBody_32_size, mv3FnBody_33_size, mv3FnBody_34_size, mv3FnBody_35_size, mv3FnBody_36_size, mv3FnBody_37_size, mv3FnBody_38_size, mv3FnBody_39_size, mv3FnBody_40_size, mv3FnBody_41_size, mv3FnBody_42_size, mv3FnBody_43_size, mv3FnBody_44_size, mv3FnBody_45_size, mv3FnBody_46_size, mv3FnBody_47_size, mv3FnBody_48_size, mv3FnBody_49_size, mv3FnBody_50_size, mv3FnBody_51_size, mv3FnBody_52_size, mv3FnBody_53_size, mv3FnBody_54_size, mv3FnBody_55_size, mv3FnBody_56_size, mv3FnBody_57_size, mv3FnBody_58_size, mv3FnBody_59_size, mv3FnBody_60_size, mv3FnBody_61_size, mv3FnBody_62_size, mv3FnBody_63_size, mv3FnBody_64_size, mv3FnBody_65_size, mv3FnBody_66_size, mv3FnBody_67_size, mv3FnBody_68_size, mv3FnBody_69_size, mv3FnBody_70_size, mv3FnBody_71_size, mv3FnBody_72_size, mv3FnBody_73_size, mv3FnBody_74_size, mv3FnBody_75_size, mv3FnBody_76_size, mv3FnBody_77_size, mv3FnBody_78_size, mv3FnBody_79_size, mv3FnBody_80_size, mv3FnBody_81_size, mv3FnBody_82_size, mv3FnBody_83_size, mv3FnBody_84_size, mv3FnBody_85_size, mv3FnBody_86_size, mv3FnBody_87_size, mv3FnBody_88_size, mv3FnBody_89_size]
  decide

/-- **Shipped `minivm-v3/code/blob1.hex` 90-Function Table Installation Theorem:** -/
theorem miniVmV3_blob1_install_table (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = miniVmV3_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ miniVmV3_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo 270 st { st with fnTable := miniVmV3_fnTable ++ st.fnTable, ip := 270 } := by
  have hlen : miniVmV3_defPairs.length = 90 := rfl
  have hrev : miniVmV3_defPairs.reverse = miniVmV3_fnTable := List.reverse_reverse _
  have h := mv3_runsTo_installDefPairs miniVmV3_blob1_ops miniVmV3_defPairs 0 st he hcfg hact hops hip
    mv3Blob1_checkDefPairs mv3Blob1_ids_distinct hdisj
  simpa [hlen, hrev] using h

theorem mv3FnLookup_role_head : fnLookup miniVmV3_fnTable (encodeScriptNum 60) = some mv3FnBody_87 := by
  rw [show encodeScriptNum 60 = ByteArray.mk #[0x3c] from encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact mv3FnLookup_87

theorem mv3FnLookup_role_code : fnLookup miniVmV3_fnTable (encodeScriptNum 61) = some mv3FnBody_88 := by
  rw [show encodeScriptNum 61 = ByteArray.mk #[0x3d] from encodeScriptNum_of_pos_bytes 61 [0x3d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact mv3FnLookup_88

theorem mv3FnLookup_role_t0 : fnLookup miniVmV3_fnTable (encodeScriptNum 62) = some mv3FnBody_89 := by
  rw [show encodeScriptNum 62 = ByteArray.mk #[0x3e] from encodeScriptNum_of_pos_bytes 62 [0x3e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact mv3FnLookup_89

/-- Expected role body for `inputIndex` (`0 ↦ ROLE_HEAD`, `1 ↦ ROLE_CODE`, `2, 3 ↦ ROLE_T0`). -/
def mv3ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => mv3FnBody_87
  | 1 => mv3FnBody_88
  | _ => mv3FnBody_89

set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_270 : miniVmV3_blob1_ops[270]'(by rw [miniVmV3_blob1_ops_size]; decide) = .opInputIndex := rfl
set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_271 : miniVmV3_blob1_ops[271]'(by rw [miniVmV3_blob1_ops_size]; decide) = .opSmallInt 2 := rfl
set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_272 : miniVmV3_blob1_ops[272]'(by rw [miniVmV3_blob1_ops_size]; decide) = .opMin := rfl
set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_273 : miniVmV3_blob1_ops[273]'(by rw [miniVmV3_blob1_ops_size]; decide) = .push (.direct 1) (ByteArray.mk #[0x3c]) := rfl
set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_274 : miniVmV3_blob1_ops[274]'(by rw [miniVmV3_blob1_ops_size]; decide) = .opAdd := rfl
set_option maxRecDepth 20000 in
private theorem mv3Blob1_op_275 : miniVmV3_blob1_ops[275]'(by rw [miniVmV3_blob1_ops_size]; decide) = .opInvoke := rfl

/-- **Shipped `minivm-v3/code/blob1.hex` 4-Input Role Dispatch Theorem:** -/
theorem miniVmV3_blob1_dispatch (st : VmState) (roleOps : Array Opcode)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = miniVmV3_blob1_ops) (hip : st.ip = 270)
    (htbl : HasMiniVmV3Table st.fnTable) (hidx : st.inputIndex < 4)
    (hdec : decodeBytecode (mv3ExpectedRoleBody st.inputIndex) = some roleOps) :
    RunsTo 6 st
      { st with
        ops := roleOps, ip := 0,
        controlStack := .callFrame miniVmV3_blob1_ops 276 st.codeSep :: st.controlStack } := by
  cases st with | mk ops ip cs stk alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip htbl hidx hdec ⊢
  subst hops; subst hip; subst he
  have hfitIdx : FitsNum (Int.ofNat idx) := fitsNum_small idx (by omega)
  have hfit2 : FitsNum 2 := fitsNum_small 2 (by decide)
  have hminEq : min (Int.ofNat idx) 2 = Int.ofNat (min idx 2) := by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  have hminLe2 : min idx 2 ≤ 2 := Nat.min_le_right _ _
  have hfitM : FitsNum (min (Int.ofNat idx) 2) := by rw [hminEq]; exact fitsNum_small _ (by omega)
  have hfit60 : FitsNum 60 := fitsNum_small 60 (by decide)
  have hfitId : FitsNum (min (Int.ofNat idx) 2 + 60) := by
    have hadd60 : Int.ofNat (min idx 2) + 60 = Int.ofNat (min idx 2 + 60) := rfl
    rw [hminEq, hadd60]; exact fitsNum_small _ (by omega)
  let s0 : VmState := {
    ops := miniVmV3_blob1_ops, ip := 270, codeSep := cs, stack := stk,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_inputIndex s0 rfl hact (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide) mv3Blob1_op_270
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, ip := 271 } 2
    rfl hact (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide) mv3Blob1_op_271
  have h2 := step1_min { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 272 }
    (Int.ofNat idx) 2 stk rfl hcfg hact (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide)
    mv3Blob1_op_272 hfitIdx hfit2 rfl
  rw [show (if Int.ofNat idx < 2 then Int.ofNat idx else 2) = min (Int.ofNat idx) 2 from by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide] at h2
  have h60bytes : ByteArray.mk #[0x3c] = encodeScriptNum 60 :=
    (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h3 := step1_push { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 273 }
    (.direct 1) (ByteArray.mk #[0x3c]) rfl hcfg hact (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide)
    mv3Blob1_op_273 (by decide) (by decide)
  rw [h60bytes] at h3
  have h4 := step1_add { s0 with stack := encodeScriptNum 60 :: encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 274 }
    (min (Int.ofNat idx) 2) 60 stk rfl hcfg hact (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide)
    mv3Blob1_op_274 hfitM hfit60 hfitId rfl
  have hlook : fnLookup fn (encodeScriptNum (min (Int.ofNat idx) 2 + 60)) =
      some (mv3ExpectedRoleBody idx) := by
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h]
    · exact mv3FnLookup_of_hasTable htbl mv3FnLookup_role_head
    · exact mv3FnLookup_of_hasTable htbl mv3FnLookup_role_code
    · exact mv3FnLookup_of_hasTable htbl mv3FnLookup_role_t0
    · exact mv3FnLookup_of_hasTable htbl mv3FnLookup_role_t0
  have h5 : RunsTo 1
      { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2 + 60) :: stk, ip := 275 }
      { s0 with
        ops := roleOps, ip := 0,
        controlStack := .callFrame miniVmV3_blob1_ops 276 cs :: ctrl } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [s0]; rw [miniVmV3_blob1_ops_size]; decide) mv3Blob1_op_275
    unfold stepOne stepActive
    simp only [s0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook, hdec]
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

private theorem miniVmV3_R_loop_forward (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (h4 : tx.sourceOutputs.size = 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R) :
    RunsTo 36
      { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum 0 :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := miniVmV3_R_ops, ip := 14, codeSep := 0,
        stack := encodeScriptNum 4 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none } := by
  have stepIter : ∀ (i : Nat) (hi : i < 4),
      RunsTo 9
        { ops := miniVmV3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 4 then [] else [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
    intro i hi
    have hact : executionIsActive [.loop 4 false] = true := rfl
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
    have hs5 := step1_dup
      { ops := miniVmV3_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat i)) sk rfl hact (by dsimp; decide) rfl rfl
    have hs6 : RunsTo 1
        { ops := miniVmV3_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := 7, codeSep := 0, stack := miniVmV3_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUtxoBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hU : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hnotNeg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
      have htoN : (Int.ofNat i).toNat = i := rfl
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hnotNeg, htoN, hU, hAllR i hi]
      exact pushChecked_okCfg (st := { ops := miniVmV3_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change miniVmV3_R.size ≤ 10000; rw [miniVmV3_R_size]; decide) _
    have hs7 : RunsTo 1
        { ops := miniVmV3_R_ops, ip := 7, codeSep := 0, stack := miniVmV3_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := 8, codeSep := 0, stack := miniVmV3_R :: miniVmV3_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opActiveBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hsub : miniVmV3_R_ops.extract 0 miniVmV3_R_ops.size = miniVmV3_R_ops :=
        Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, miniVmV3_encode_R]
      exact pushChecked_okCfg (st := { ops := miniVmV3_R_ops, ip := 7, codeSep := 0, stack := miniVmV3_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change miniVmV3_R.size ≤ 10000; rw [miniVmV3_R_size]; decide) _
    have hs8 := step1_equalVerify
      { ops := miniVmV3_R_ops, ip := 8, codeSep := 0, stack := miniVmV3_R :: miniVmV3_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      miniVmV3_R miniVmV3_R (encodeScriptNum (Int.ofNat i) :: sk) rfl hact (by dsimp; decide) rfl rfl rfl
    have hs9 : RunsTo 1
        { ops := miniVmV3_R_ops, ip := 9, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .op1Add rfl (by dsimp; decide) rfl
      unfold stepOne stepActive unaryNumOp
      have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
    have hs10 := step1_dup
      { ops := miniVmV3_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (i + 1))) sk rfl hact (by dsimp; decide) rfl rfl
    have hs11 := step1_smallInt
      { ops := miniVmV3_R_ops, ip := 11, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      4 rfl hact (by dsimp; decide) rfl
    have hs12 : RunsTo 1
        { ops := miniVmV3_R_ops, ip := 12, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opNumEqual rfl (by dsimp; decide) rfl
      unfold stepOne stepActive binaryCmpOp
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
    have hs13 : RunsTo 1
        { ops := miniVmV3_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV3_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 4 then [] else [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp; decide) rfl
      unfold stepOne
      by_cases h4eq : i + 1 = 4
      · simp [h4eq, executionIsActive, encodeBool, toBool, toBoolBytes]
      · have hne : (Int.ofNat (i + 1) == 4) = false := by simp; omega
        have htb : toBoolBytes ByteArray.empty.data.toList = false := rfl
        rw [hne]; simp [h4eq, executionIsActive, encodeBool, toBool, htb]
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hs5 hs6) hs7) hs8) hs9) hs10) hs11) hs12) hs13
  have r0 := stepIter 0 (by decide)
  have r1 := stepIter 1 (by decide)
  have r2 := stepIter 2 (by decide)
  have r3 := stepIter 3 (by decide)
  simp only [show (0 + 1 = 4) ↔ False by decide, show (1 + 1 = 4) ↔ False by decide,
             show (2 + 1 = 4) ↔ False by decide, show (3 + 1 = 4) ↔ True by decide, ↓reduceIte] at r0 r1 r2 r3
  exact runsTo_trans (runsTo_trans (runsTo_trans r0 r1) r2) r3

private theorem miniVmV3_R_e2e_dispatch_aux (blob : ByteArray)
    (hblobSz : blob.size = 8967) (hsha : Sha256.sha256 blob = miniVmV3_codeHash)
    (hdecBlob : decodeBytecode blob = some miniVmV3_blob1_ops)
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (u1Tail : ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x07, 0x23] ++ blob ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (mv3ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 336
      { ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame miniVmV3_blob1_ops 276 0,
          .callFrame miniVmV3_R_ops 33 0],
        fnTable := miniVmV3_fnTable ++ [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let st0 : VmState := {
    ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
  have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
  have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hfit8967 : FitsNum 8967 := fitsNum_small 8967 (by decide)
  have h0 : RunsTo 1 st0 { st0 with stack := encodeScriptNum 4 :: sk, ip := 1 } := by
    apply runsTo_step_eq _ _ .opTxInputCount rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN4]; rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum 4 :: sk, ip := 1 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_numEqualVerify { st0 with stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk, ip := 2 }
    4 4 sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit4 hfit4 rfl rfl
  have h3 := step1_push { st0 with stack := sk, ip := 3 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 : RunsTo 1 { st0 with stack := encodeScriptNum 0 :: sk, ip := 4 }
      { st0 with stack := encodeScriptNum 0 :: sk, controlStack := [.loop 4 false], ip := 5 } := by
    apply runsTo_step_eq _ _ .opBegin rfl (by dsimp [st0]; decide) rfl
    unfold stepOne; simp [st0, hact]
  have hLoop := miniVmV3_R_loop_forward tx inputIdx cfg hcfg sk hSrc4 hAllR
  have h14 := step1_drop { st0 with stack := encodeScriptNum 4 :: sk, ip := 14 } (encodeScriptNum 4) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_smallInt { st0 with stack := sk, ip := 15 } 1 rfl hact (by dsimp [st0]; decide) rfl
  let u1 := ByteArray.mk #[0x4d, 0x07, 0x23] ++ blob ++ u1Tail
  have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have h16 : RunsTo 1 { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 }
      { st0 with stack := u1 :: sk, ip := 17 } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg hfit1
    have hnn1 : ¬ ((1 : Int) < 0) := by decide
    have htn1 : (1 : Int).toNat = 1 := rfl
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, hnn1, htn1, hIn1]
    have hSzU1 : u1.data.size ≤ 10000 := by change u1.size ≤ 10000; dsimp only [u1]; rw [← hU1]; exact hU1Sz
    change pushChecked _ (tx.inputs[1]'(by omega)).unlockingBytecode sk = _
    rw [hU1]
    exact pushChecked_okCfg (st := { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 }) hcfg hSzU1 _
  have h17 := step1_smallInt { st0 with stack := u1 :: sk, ip := 17 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have hu1_ge3 : 3 ≤ u1.size := by
    change 3 ≤ u1.data.size; simp only [u1, ba_data_append, Array.size_append]; change 3 ≤ (3 + blob.data.size) + u1Tail.data.size; omega
  have h18 := step1_split { st0 with stack := encodeScriptNum 3 :: u1 :: sk, ip := 18 }
    3 u1 sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit3 rfl hu1_ge3
  have hSplit3L : u1.extract 0 3 = ByteArray.mk #[0x4d, 0x07, 0x23] := by
    apply ba_ext
    rw [ba_data_extract _ 0 3 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_drop_take, List.drop_zero, Nat.sub_zero, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.take_append_of_le_length (by decide)]; rfl
  have hSplit3R : u1.extract 3 u1.size = blob ++ u1Tail := by
    apply ba_ext
    rw [ba_data_extract _ 3 u1.size hu1_ge3]
    apply Array.toList_inj.mp
    have hu1Sz : u1.size = 3 + blob.data.size + u1Tail.data.size := by
      change u1.data.size = _; simp only [u1, ba_data_append, Array.size_append]; rfl
    rw [hu1Sz]
    simp only [Array.toList_extract, List.extract_eq_drop_take, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.drop_append_of_le_length (by decide)]
    have hd3 : List.drop 3 ([77, 7, 35] : List UInt8) = [] := rfl
    change List.take (3 + blob.data.size + u1Tail.data.size - 3)
      (List.drop 3 ([77, 7, 35] : List UInt8) ++ (blob.data.toList ++ u1Tail.data.toList)) = _
    rw [hd3, List.nil_append]
    apply List.take_of_length_le
    rw [List.length_append, Array.length_toList, Array.length_toList]; omega
  rw [hSplit3L, hSplit3R] at h18
  have h19 := step1_swap { st0 with stack := (blob ++ u1Tail) :: ByteArray.mk #[0x4d, 0x07, 0x23] :: sk, ip := 19 }
    (blob ++ u1Tail) (ByteArray.mk #[0x4d, 0x07, 0x23]) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h20 := step1_push { st0 with stack := ByteArray.mk #[0x4d, 0x07, 0x23] :: (blob ++ u1Tail) :: sk, ip := 20 }
    (.direct 3) (ByteArray.mk #[0x4d, 0x07, 0x23]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h21 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d, 0x07, 0x23] :: ByteArray.mk #[0x4d, 0x07, 0x23] :: (blob ++ u1Tail) :: sk, ip := 21 }
    (ByteArray.mk #[0x4d, 0x07, 0x23]) (ByteArray.mk #[0x4d, 0x07, 0x23]) ((blob ++ u1Tail) :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have h8967Eq : ByteArray.mk #[0x07, 0x23] = encodeScriptNum 8967 :=
    (encodeScriptNum_of_pos_bytes 8967 [0x07, 0x23] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h22 := step1_push { st0 with stack := (blob ++ u1Tail) :: sk, ip := 22 }
    (.direct 2) (ByteArray.mk #[0x07, 0x23]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h8967Eq] at h22
  have hrem_ge : 8967 ≤ (blob ++ u1Tail).size := by
    change 8967 ≤ (blob ++ u1Tail).data.size
    rw [ba_data_append, Array.size_append]
    have hb : blob.data.size = 8967 := hblobSz
    omega
  have h23 := step1_split { st0 with stack := encodeScriptNum 8967 :: (blob ++ u1Tail) :: sk, ip := 23 }
    8967 (blob ++ u1Tail) sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit8967 rfl hrem_ge
  have hSplitBL : (blob ++ u1Tail).extract 0 8967 = blob := by
    apply ba_ext
    rw [ba_data_extract _ 0 8967 (by decide)]
    apply Array.toList_inj.mp
    have hb : blob.data.toList.length = 8967 := hblobSz
    simp only [Array.toList_extract, List.extract_eq_drop_take, ba_data_append, Array.toList_append, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hSplitBL] at h23
  have h24 := step1_drop { st0 with stack := (blob ++ u1Tail).extract 8967 (blob ++ u1Tail).size :: blob :: sk, ip := 24 }
    _ (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h25 := step1_dup { st0 with stack := blob :: sk, ip := 25 } blob sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h26 := step1_sha256 { st0 with stack := blob :: blob :: sk, ip := 26 }
    blob (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  rw [hsha] at h26
  have h27 := step1_push { st0 with stack := miniVmV3_codeHash :: blob :: sk, ip := 27 }
    (.direct 32) miniVmV3_codeHash rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h28 := step1_equalVerify { st0 with stack := miniVmV3_codeHash :: miniVmV3_codeHash :: blob :: sk, ip := 28 }
    miniVmV3_codeHash miniVmV3_codeHash (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have h29 : RunsTo 1 { st0 with stack := blob :: sk, ip := 29 }
      { st0 with stack := ByteArray.mk #[0x81] :: blob :: sk, ip := 30 } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, hact, encodeScriptNum, encodeScriptNumBytes, encodeNatLE, attachSign]
  have h30 := define_spec { st0 with stack := ByteArray.mk #[0x81] :: blob :: sk, ip := 30 }
    (ByteArray.mk #[0x81]) blob sk rfl hact (by dsimp [st0]; decide) rfl rfl (Nat.le_trans (by decide) hcfg.2.2.2) rfl
  have h31 : RunsTo 1 { st0 with stack := sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 31 }
      { st0 with stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 32 } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, hact, encodeScriptNum, encodeScriptNumBytes, encodeNatLE, attachSign]
  have h32 : RunsTo 1 { st0 with stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 32 }
      { ops := miniVmV3_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame miniVmV3_R_ops 33 0],
        fnTable := [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hlu : fnLookup [(ByteArray.mk #[0x81], blob)] (ByteArray.mk #[0x81]) = some blob := by simp [fnLookup]
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlu, hdecBlob]
  have hDisj : ∀ id ∈ miniVmV3_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], blob)] id = none := by
    intro id hid
    have hne : (ByteArray.mk #[0x81] == id) = false := by
      cases hEq : (ByteArray.mk #[0x81] == id) with
      | false => rfl
      | true =>
        have hidEq : id = ByteArray.mk #[0x81] := (beq_iff_eq.mp hEq).symm
        subst hidEq
        have hany : mv3Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = true :=
          List.any_eq_true.mpr ⟨ByteArray.mk #[0x81], hid, beq_self_eq_true _⟩
        rw [mv3Blob1_no_neg1] at hany; cases hany
    simp [fnLookup, hne]
  have hInstall := miniVmV3_blob1_install_table
    { ops := miniVmV3_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame miniVmV3_R_ops 33 0],
      fnTable := [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg rfl rfl rfl hDisj
  have hDisp := miniVmV3_blob1_dispatch
    { ops := miniVmV3_blob1_ops, ip := 270, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame miniVmV3_R_ops 33 0],
      fnTable := miniVmV3_fnTable ++ [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    roleOps rfl hcfg rfl rfl rfl ⟨[(ByteArray.mk #[0x81], blob)], rfl⟩ hidx hdecRole
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hLoop h14) h15) h16) h17) h18) h19) h20) h21
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h22 h23) h24) h25) h26) h27) h28) h29) h30) h31) h32
  exact runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) (runsTo_trans hInstall hDisp)

/-- **Full End-to-End Shipped `minivm-v3/code/R.hex` + `code/blob1.hex` Dispatch Theorem:** -/
theorem miniVmV3_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV3_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x07, 0x23] ++ miniVmV3_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (mv3ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 336
      { ops := miniVmV3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame miniVmV3_blob1_ops 276 0,
          .callFrame miniVmV3_R_ops 33 0],
        fnTable := miniVmV3_fnTable ++ [(ByteArray.mk #[0x81], miniVmV3_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } :=
  miniVmV3_R_e2e_dispatch_aux miniVmV3_blob1 miniVmV3_blob1_size miniVmV3_sha256_blob1 miniVmV3_decode_blob1
    tx inputIdx cfg hcfg sk u1Tail roleOps hN4 hSrc4 hidx hAllR hU1 hU1Sz hdecRole

/-! ## Section 3: Bidirectional Security Primitives (`UNP_F`, `UNP_EF`, `CHK_POW`, Zero-Pad, `CTX`) -/

theorem mv3FnOps_23_eq_UNP_U64_RAW : mv3FnOps_23 = v2FnOps_7 := rfl
theorem mv3FnOps_25_eq_P_CONST : mv3FnOps_25 = fnOps_17 := rfl
theorem mv3FnOps_42_eq_UNP_EF : mv3FnOps_42 = v2FnOps_5 := rfl

theorem cert_mv3_fn23_UNP_U64_RAW :
    FnSpec mv3FnOps_23 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 3 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size ≤ 64 ∧ sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  rw [mv3FnOps_23_eq_UNP_U64_RAW]; exact cert_mv2_fn14_UNP_U64_RAW

theorem cert_mv3_fn25_P_CONST :
    FnSpec mv3FnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 1 ∧ sout = encodeScriptNum P :: sin ∧ altOut = alt ∧ fnOut = fn) := by
  rw [mv3FnOps_25_eq_P_CONST]; exact cert_mv2_fn15_P_CONST

private theorem mv3FnLookup_23_num : fnLookup miniVmV3_fnTable (encodeScriptNum 16) = some mv3FnBody_23 := by
  rw [show encodeScriptNum 16 = ByteArray.mk #[0x10] from encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact mv3FnLookup_23

theorem cert_mv3_fn41_UNP_F :
    FnSpec mv3FnOps_41 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 8 ∧
        FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hbsSz, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x := Int.ofNat (decodeNatLE bs.data.toList)
  have hxFit : FitsNum x := fitsNum_canon hcan
  let st0 : VmState := {
    ops := mv3FnOps_41, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt st0 16 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_mv3_fn23_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 16 :: bs :: rest, ip := 1 }
    (encodeScriptNum 16) mv3FnBody_23 (bs :: rest) (encodeScriptNum x :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_23_num) decode_mv3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_push { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    (.direct 1) (ByteArray.mk #[0x1b]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_mv3_fn25_P_CONST
    { st0 with stack := ByteArray.mk #[0x1b] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (ByteArray.mk #[0x1b]) mv3FnBody_25 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) altOut fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_25) decode_mv3FnBody_25
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit fitsNum_P rfl
  have hltTrue : (decide (x < P)) = true := decide_eq_true hcan.2
  rw [hltTrue] at h5
  have h6 := step1_verify { st0 with stack := encodeBool true :: encodeScriptNum x :: rest, ip := 6 }
    (encodeBool true) (encodeScriptNum x :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

/-- **Bidirectional `iff` certification of shipped `mv3FnBody_41` (`UNP_F`, 8 B):** -/
theorem cert_mv3_fn41_UNP_F_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 11) :
    let st0 : VmState := {
      ops := mv3FnOps_41, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
      FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) := by
  intro st0 fin
  let x := Int.ofNat (decodeNatLE bs.data.toList)
  have hlt64 : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow bs.data.toList
    have hlen : bs.data.toList.length = 8 := hbsSz
    rw [hlen] at this; exact this
  have hxFit : FitsNum x := fitsNum_small _ (by omega)
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have h0 := step1_smallInt st0 16 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_mv3_fn23_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 16 :: bs :: rest, ip := 1 }
    (encodeScriptNum 16) mv3FnBody_23 (bs :: rest) (encodeScriptNum x :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_23_num) decode_mv3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_push { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    (.direct 1) (ByteArray.mk #[0x1b]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_mv3_fn25_P_CONST
    { st0 with stack := ByteArray.mk #[0x1b] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (ByteArray.mk #[0x1b]) mv3FnBody_25 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) [] fn 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_25) decode_mv3FnBody_25
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit fitsNum_P rfl
  have hPre : RunsTo 10 st0 { st0 with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 6 } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hfin6 : fin = runLoop (fuel - 10) { st0 with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 6 } := by
    have h := hPre (fuel - 10)
    rw [show 10 + (fuel - 10) = fuel by omega] at h; exact h
  constructor
  · intro ⟨hok, _⟩
    rw [hfin6] at hok
    by_cases hlt : x < P
    · exact ⟨Int.ofNat_nonneg _, hlt⟩
    · have hfalse : decide (x < P) = false := decide_eq_false hlt
      rw [hfalse] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < mv3FnOps_41.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .opVerify =
          fail { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hcan
    have hfull := cert_mv3_fn41_UNP_F tx idx cfg fn (bs :: rest) [] 11 (encodeScriptNum x :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, bs, rest, hbsSz, hcan, rfl, rfl⟩ 0 [] hact (fuel - 11)
    rw [show 11 + (fuel - 11) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 11) { st0 with stack := encodeScriptNum x :: rest, ip := 7 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

/-- **Bidirectional `iff` certification of shipped `mv3FnBody_42` (`UNP_EF`, 36 B, byte-exact to `v2FnOps_5`):** -/
theorem cert_mv3_fn42_UNP_EF_iff
    (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (hcfg : OkCfg cfg) (hsz : bs.size = 24) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let e := decodeEF3_24 bs
    let fin := evalOps mv3FnOps_42 (bs :: rest) tx idx cfg fuel
    (fin.error = none ∧
     fin.stack = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) ↔
      e.canonical := by
  rw [mv3FnOps_42_eq_UNP_EF]
  exact cert_v2_fn5_UNP_EF_iff bs rest tx idx cfg hcfg hsz fuel hfuel

theorem cert_mv3_fn48_CHK_POW :
    FnSpec mv3FnOps_48 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 18 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (nonce state : ByteArray) (bound : Int) (rest : List ByteArray),
        state.size ≤ 64 ∧ nonce.size ≤ 64 ∧ FitsNum bound ∧
        chkPowValid state nonce bound ∧
        sin = encodeScriptNum bound :: nonce :: state :: rest ∧
        sout = chkPowNext state nonce :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let h := chkPowNext state nonce
  have hhSz : h.size = 32 := sha256_size _
  have h1Sz : (state ++ ByteArray.mk #[0x03]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change state.size + 1 ≤ 65; omega
  have h2Sz : ((state ++ ByteArray.mk #[0x03]) ++ nonce).data.size ≤ 129 := by
    rw [ba_data_append, Array.size_append]; change (state ++ ByteArray.mk #[0x03]).data.size + nonce.size ≤ 129; omega
  have h4Sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide), hhSz]; decide
  have hvalEq : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) = decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) :=
    (decodeScriptNum_append_zeroByte (h.extract 0 4)).symm
  have hvalLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := h4Sz
    rw [hl] at this; exact this
  have hvalFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) := fitsNum_small _ (by omega)
  let st0 : VmState := {
    ops := mv3FnOps_48, ip := 0, codeSep := cs, stack := encodeScriptNum bound :: nonce :: state :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_rot st0 (encodeScriptNum bound) nonce state rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_smallInt { st0 with stack := state :: encodeScriptNum bound :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3bytes : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3bytes] at s1
  have s2 := step1_cat { st0 with stack := ByteArray.mk #[0x03] :: state :: encodeScriptNum bound :: nonce :: rest, ip := 2 }
    state (ByteArray.mk #[0x03]) (encodeScriptNum bound :: nonce :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s3 := step1_rot { st0 with stack := (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: nonce :: rest, ip := 3 }
    (state ++ ByteArray.mk #[0x03]) (encodeScriptNum bound) nonce rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_cat { st0 with stack := nonce :: (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: rest, ip := 4 }
    (state ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s5 := step1_sha256 { st0 with stack := ((state ++ ByteArray.mk #[0x03]) ++ nonce) :: encodeScriptNum bound :: rest, ip := 5 }
    ((state ++ ByteArray.mk #[0x03]) ++ nonce) (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_dup { st0 with stack := h :: encodeScriptNum bound :: rest, ip := 6 }
    h (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := h :: h :: encodeScriptNum bound :: rest, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := step1_split { st0 with stack := encodeScriptNum 4 :: h :: h :: encodeScriptNum bound :: rest, ip := 8 }
    4 h (h :: encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by rw [hhSz]; decide)
  have s9 := step1_drop { st0 with stack := h.extract 4 h.size :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 9 }
    _ (h.extract 0 4 :: h :: encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_mv3_fn23_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 16 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 16) mv3FnBody_23 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_23_num) decode_mv3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hltTrue : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = true := by
    rw [hvalEq]; exact decide_eq_true hpow
  rw [hltTrue] at s13
  have s14 := step1_verify { st0 with stack := encodeBool true :: h :: rest, ip := 14 }
    (encodeBool true) (h :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s8 s9) s10) s11) s12) s13) s14
  exact runsTo_trans hA hB

/-- **Bidirectional `iff` certification of shipped `mv3FnBody_48` (`CHK_POW`, 15 B):** -/
theorem cert_mv3_fn48_CHK_POW_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 18) :
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := mv3FnOps_48, ip := 0, codeSep := 0,
      stack := encodeScriptNum bound :: nonce :: state :: rest,
      altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound := by
  intro h st0 fin
  have hhSz : h.size = 32 := sha256_size _
  have h1Sz : (state ++ ByteArray.mk #[0x03]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change state.size + 1 ≤ 65; omega
  have h2Sz : ((state ++ ByteArray.mk #[0x03]) ++ nonce).data.size ≤ 129 := by
    rw [ba_data_append, Array.size_append]; change (state ++ ByteArray.mk #[0x03]).data.size + nonce.size ≤ 129; omega
  have h4Sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide), hhSz]; decide
  have hvalEq : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) = decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) :=
    (decodeScriptNum_append_zeroByte (h.extract 0 4)).symm
  have hvalLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := h4Sz
    rw [hl] at this; exact this
  have hvalFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) := fitsNum_small _ (by omega)
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have s0 := step1_rot st0 (encodeScriptNum bound) nonce state rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_smallInt { st0 with stack := state :: encodeScriptNum bound :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3bytes : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3bytes] at s1
  have s2 := step1_cat { st0 with stack := ByteArray.mk #[0x03] :: state :: encodeScriptNum bound :: nonce :: rest, ip := 2 }
    state (ByteArray.mk #[0x03]) (encodeScriptNum bound :: nonce :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s3 := step1_rot { st0 with stack := (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: nonce :: rest, ip := 3 }
    (state ++ ByteArray.mk #[0x03]) (encodeScriptNum bound) nonce rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_cat { st0 with stack := nonce :: (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: rest, ip := 4 }
    (state ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s5 := step1_sha256 { st0 with stack := ((state ++ ByteArray.mk #[0x03]) ++ nonce) :: encodeScriptNum bound :: rest, ip := 5 }
    ((state ++ ByteArray.mk #[0x03]) ++ nonce) (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_dup { st0 with stack := h :: encodeScriptNum bound :: rest, ip := 6 }
    h (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := h :: h :: encodeScriptNum bound :: rest, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := step1_split { st0 with stack := encodeScriptNum 4 :: h :: h :: encodeScriptNum bound :: rest, ip := 8 }
    4 h (h :: encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by rw [hhSz]; decide)
  have s9 := step1_drop { st0 with stack := h.extract 4 h.size :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 9 }
    _ (h.extract 0 4 :: h :: encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 16 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_mv3_fn23_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 16 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 16) mv3FnBody_23 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv3FnLookup_of_hasTable htbl mv3FnLookup_23_num) decode_mv3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hPre : RunsTo 17 st0
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } :=
    runsTo_trans
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s7 s8) s9) s10) s11) s12) s13)
  have hfin14 : fin = runLoop (fuel - 17)
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } := by
    have hp := hPre (fuel - 17)
    rw [show 17 + (fuel - 17) = fuel by omega] at hp; exact hp
  constructor
  · intro ⟨hok, _⟩
    rw [hfin14] at hok
    by_cases hlt : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound
    · unfold chkPowValid; rw [← hvalEq]; exact hlt
    · have hfalse : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = false := decide_eq_false hlt
      rw [hfalse] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 14 < mv3FnOps_48.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .opVerify =
          fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hpow
    have hfull := cert_mv3_fn48_CHK_POW tx idx cfg fn (encodeScriptNum bound :: nonce :: state :: rest) [] 18 (h :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, rfl, rfl⟩ 0 [] hact (fuel - 18)
    rw [show 18 + (fuel - 18) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 18) { st0 with stack := h :: rest, ip := 15 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

set_option maxRecDepth 80000 in
/-- Exact byte identity of the 23-byte `ROLE_T0` (`fn89`) dual-shard zero-pad prefix
    (`4,800 B` on Input 2, `4,352 B` on Input 3) with `v2RoleT0_zeroPad_ops`. -/
theorem decode_mv3RoleT0_zeroPad :
    decodeBytecode (mv3FnBody_89.extract 0 23) = some v2RoleT0_zeroPad_ops := by
  have heq : mv3FnBody_89.extract 0 23 = v2RoleT0_zeroPad_bytes := by decide
  rw [heq]; exact decode_v2RoleT0_zeroPad

/-- **Bidirectional `iff` certification of shipped `ROLE_T0` (`fn89`) dual-shard zero-pad (`4800 B / 4352 B`):** -/
theorem cert_mv3_roleT0_checked_zero_pad_iff
    (tx : Tx) (idx : Nat) (hidx : idx ≤ 10000) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (pad sibs x : ByteArray) (hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (hfuel : fuel ≥ 19) :
    let fin := evalOps v2RoleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
    (fin.error = none ∧ fin.stack = [sibs, x]) ↔
      checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad :=
  cert_v2_roleT0_checked_zero_pad_iff tx idx hidx cfg hcfg pad sibs x hsibsSz fuel hfuel

set_option maxRecDepth 80000 in
/-- Exact byte identity of the 53-byte `ROLE_HEAD` (`fn87`) `CTX` output-commitment loop
    with `roleHead_ctx_ops`. -/
theorem decode_mv3RoleHead_ctx :
    decodeBytecode (mv3FnBody_87.extract 85 138) = some roleHead_ctx_ops := by
  have heq : mv3FnBody_87.extract 85 138 = roleHead_ctx_bytes := by decide
  rw [heq]; exact decode_roleHead_ctx

/-- **Exact `ROLE_HEAD` (`fn87`) 53-Byte `CTX` Output-Introspection Loop Certification:** -/
theorem cert_mv3_fn87_CTX_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (rest alt : List ByteArray)
    (hNpos : 1 ≤ tx.outputs.size) (hNlt : tx.outputs.size < 100000)
    (hOutOk : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (hSerLe : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    RunsTo (10 + 43 * tx.outputs.size)
      { ops := roleHead_ctx_ops, ip := 0, codeSep := 0, stack := rest, altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := roleHead_ctx_ops, ip := roleHead_ctx_ops.size, codeSep := 0,
        stack := Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest, altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
  cert_roleHead_CTX_loop tx idx cfg fn rest alt
    (10 + 43 * tx.outputs.size) (Sha256.sha256 (serializeOutputsVm tx.outputs) :: rest) alt fn
    ⟨hcfg, rfl, rfl, hNpos, hNlt, hOutOk, hSerLe, rfl, rfl⟩ 0 [] rfl

end CashVM.MiniVmV3Cert
