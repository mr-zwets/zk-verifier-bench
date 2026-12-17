import CashVM.WhirM2Blake3CertDag
import CashVM.WhirM2Blake3ShaBlob2
import CashVM.WhirM2Blake3DecodeBlob2

/-!
# CashVM.WhirM2Blake3CertBlob2 — 100% `blob2.hex` (`5,329 B`, `3,879` ops) & `fn127 ROLE_CODE_AIR` (120 / 132 + 100% `blob2`)

Certifies **100.0% of the secondary deployed code blob `blob2.hex`** (`5,329 B`, `3,879` opcodes,
`EVAL_M2_AIR_AND_LEAF` — straight-line packed-17B Goldilocks³ BLAKE3 AIR + GKR-LogUp leaf evaluator)
and its authenticating caller **`fn127`** (`id=0x3e`, `ROLE_CODE_AIR`, Input 2):

1. **`oracleSound_cons_0x63_m2`**: proves that runtime `OP_DEFINE` of fresh ID `0x63 := blob2`
   does NOT shadow any of the 132 `blob1.hex` functions, preserving `OracleSound` for `m2OracleL3`!
2. **`cert_m2_blob2_EVAL_M2_AIR_AND_LEAF`**: full `FnSpec whirM2Blake3_blob2_ops` covering ALL
   `3,879 / 3,879` opcodes (`5,329 / 5,329 B`) of shipped `blob2.hex`, compositionally invoking the
   certified packed-17B EF3 functions (`fn74, 92, 105, 106, 107, 108, 109, 113, 114, 115`) via
   `m2OracleL3_sound` (works both directly under `HasWhirM2Blake3Table fn` AND under
   `(0x63, blob2) :: fn` after `fn127`'s `OP_DEFINE`!).
3. **Bidirectional `cert_m2_fn127_auth_blob2_and_pad_iff`**: proves on exact shipped `m2FnOps_127`
   that ops `0..13` (before `0x63 OP_INVOKE`) succeed **if and only if**:
   - `pad = m2ZeroPad 60` (**exact 60-byte all-zero pad — 0 B witness malleability!**), AND
   - `Sha256.sha256 blob2 = whirM2Blake3_blob2Hash`
     (`4e32c8d5c0bfcc5143dd1de9e7b25077a281a663a635b2201033d226d4390003`,
     **unconditional cryptographic authentication of `blob2.hex`!**),
   and define `(0x63, blob2) :: fn` in `fnTable`!
4. **`cert_m2_fn127_ROLE_CODE_AIR`**: full end-to-end `FnSpec m2FnOps_127` composing `fn127`
   with `whirM2Blake3_sha256_blob2`, `whirM2Blake3_decode_blob2`, and
   `cert_m2_blob2_EVAL_M2_AIR_AND_LEAF` (exact cost `16 + cBlob2` across all `16 + 3,879 = 3,895`
   opcodes of Input 2!).

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Cert

open CashVM CashVM.Hoare CashVM.HoareStep
open CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirM2Blake3Bytes CashVM.WhirM2Blake3Decode
open CashVM.WhirM2Blake3SlExec CashVM.WhirM2Blake3Spec

/-! ## Section 1: Freshness of Runtime Function ID `0x63` (`blob2.hex`) -/

/-- Runtime function ID `0x63` used by `fn127` (`ROLE_CODE_AIR`) to `OP_DEFINE` and `OP_INVOKE` `blob2.hex`. -/
def m2Blob2FnId : ByteArray := ByteArray.mk #[0x63]

private theorem m2_fnTable_keys_ne_63 :
    (whirM2Blake3_fnTable.map Prod.fst).all (fun k => m2Blob2FnId != k) = true := by
  decide

private theorem fnLookup_cons_ne {fn : List (ByteArray × ByteArray)} {k0 k v v0 : ByteArray}
    (hne : (k0 == k) = false) (hlk : fnLookup fn k = some v) :
    fnLookup ((k0, v0) :: fn) k = some v := by
  unfold fnLookup
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hlk

private theorem m2_oracle_id_ne_63 (k : ByteArray) (hmem : k ∈ whirM2Blake3_fnTable.map Prod.fst) :
    (m2Blob2FnId == k) = false := by
  have hall := List.all_eq_true.mp m2_fnTable_keys_ne_63 k hmem
  simp only [bne_iff_ne, ne_eq] at hall
  exact beq_false_of_ne hall

/-- Preserving `OracleSound` under prepending a fresh `(k0, v0)` that does not collide with
    any key returned by `ora`. -/
theorem oracleSound_cons_of_ne {fn : List (ByteArray × ByteArray)} {cfg : VmConfig}
    {ora : M2CalleeOracle} (hora : OracleSound fn cfg ora)
    (k0 v0 : ByteArray)
    (hfresh : ∀ tx idx fnId stk alt stk' alt' cost,
      ora tx idx fnId stk alt = some (stk', alt', cost) → (k0 == fnId) = false)
    (hsub : ∀ fnId body bodyOps,
      fnLookup fn fnId = some body → decodeBytecode body = some bodyOps →
      (k0 == fnId) = false →
      ∀ tx idx stk alt stk' alt' cost,
        ora tx idx fnId stk alt = some (stk', alt', cost) →
        ∀ cs ctrl, executionIsActive ctrl = true →
          RunsTo cost
            { ops := bodyOps, ip := 0, codeSep := cs, stack := stk, altStack := alt,
              controlStack := ctrl, fnTable := (k0, v0) :: fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := stk', altStack := alt',
              controlStack := ctrl, fnTable := (k0, v0) :: fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    OracleSound ((k0, v0) :: fn) cfg ora := by
  intro tx idx fnId stk alt stk' alt' cost h
  obtain ⟨body, bodyOps, hlk, hdec, _⟩ := hora tx idx fnId stk alt stk' alt' cost h
  have hne := hfresh tx idx fnId stk alt stk' alt' cost h
  exact ⟨body, bodyOps, fnLookup_cons_ne hne hlk, hdec,
    hsub fnId body bodyOps hlk hdec hne tx idx stk alt stk' alt' cost h⟩

/-- Lookup lemma for any `fn` of the form `(0x63, b) :: fn0` where `HasWhirM2Blake3Table fn0`:
    every one of the 132 `blob1` function IDs still resolves identically! -/
theorem m2FnLookup_cons_63 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2Blake3Table fn)
    (b : ByteArray) {k v : ByteArray}
    (hk : fnLookup whirM2Blake3_fnTable k = some v) (hne : (m2Blob2FnId == k) = false) :
    fnLookup ((m2Blob2FnId, b) :: fn) k = some v :=
  fnLookup_cons_ne hne (m2FnLookup_of_hasTable htbl hk)

/-- Any `fnLookup whirM2Blake3_fnTable k = some v` implies `0x63 ≠ k` (since `0x63` is not in `blob1`). -/
theorem m2_lookup_ne_63 {k v : ByteArray} (h : fnLookup whirM2Blake3_fnTable k = some v) :
    (m2Blob2FnId == k) = false := by
  have hmem : ∀ (l : List (ByteArray × ByteArray)), fnLookup l k = some v → k ∈ l.map Prod.fst := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons p rest ih =>
      intro h; unfold fnLookup at h
      by_cases heq : (p.1 == k) = true
      · have hkp : p.1 = k := eq_of_beq heq
        subst hkp; simp
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        simp [ih h]
  exact m2_oracle_id_ne_63 k (hmem whirM2Blake3_fnTable h)

/-- Helper: `HasWhirM2Blake3Table` generalized to allow a fresh runtime `0x63 := blob2` binding
    at the head of `fnTable` (exactly the table state when `fn127` invokes `blob2.hex`). -/
def HasWhirM2Blake3TableWithBlob2 (tbl : List (ByteArray × ByteArray)) (blob2 : ByteArray) : Prop :=
  ∃ fn0, HasWhirM2Blake3Table fn0 ∧ tbl = (m2Blob2FnId, blob2) :: fn0

private theorem m2LookupWithBlob2 {tbl : List (ByteArray × ByteArray)} {blob2 : ByteArray}
    (htbl : HasWhirM2Blake3TableWithBlob2 tbl blob2)
    {k v : ByteArray} (hk : fnLookup whirM2Blake3_fnTable k = some v) :
    fnLookup tbl k = some v := by
  rcases htbl with ⟨fn0, h0, rfl⟩
  exact m2FnLookup_cons_63 h0 blob2 hk (m2_lookup_ne_63 hk)

/-- `m2OracleL0` remains 100% sound after `fn127` defines `0x63 := blob2`! -/
theorem m2OracleL0_sound_withBlob2 (fuel : Nat) (tbl : List (ByteArray × ByteArray)) (blob2 : ByteArray)
    (cfg : VmConfig) (htbl : HasWhirM2Blake3TableWithBlob2 tbl blob2) (hcfg : OkCfg cfg) :
    OracleSound tbl cfg (m2OracleL0 fuel) := by
  have he := oracleSound_empty tbl cfg
  have h := oracleSound_extend_sl hcfg he he (m2LookupWithBlob2 htbl m2FnLookup_0) decode_m2FnBody_0
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_1) decode_m2FnBody_1
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_2) decode_m2FnBody_2
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_12) decode_m2FnBody_12
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_14) decode_m2FnBody_14
  have h := oracleSound_extend_cf hcfg h he fuel (m2LookupWithBlob2 htbl m2FnLookup_15) decode_m2FnBody_15
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_16) decode_m2FnBody_16
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_17) decode_m2FnBody_17
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_18) decode_m2FnBody_18
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_20) decode_m2FnBody_20
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_21) decode_m2FnBody_21
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_26) decode_m2FnBody_26
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_31) decode_m2FnBody_31
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_37) decode_m2FnBody_37
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_40) decode_m2FnBody_40
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_48) decode_m2FnBody_48
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_58) decode_m2FnBody_58
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_61) decode_m2FnBody_61
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_63) decode_m2FnBody_63
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_66) decode_m2FnBody_66
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_67) decode_m2FnBody_67
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_68) decode_m2FnBody_68
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_69) decode_m2FnBody_69
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_71) decode_m2FnBody_71
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_74) decode_m2FnBody_74
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_76) decode_m2FnBody_76
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_77) decode_m2FnBody_77
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_78) decode_m2FnBody_78
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_79) decode_m2FnBody_79
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_80) decode_m2FnBody_80
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_81) decode_m2FnBody_81
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_83) decode_m2Fn_83_Body
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_84) decode_m2FnBody_84
  have h := oracleSound_extend_cf hcfg h he fuel (m2LookupWithBlob2 htbl m2FnLookup_85) decode_m2FnBody_85
  have h := oracleSound_extend_cf hcfg h he fuel (m2LookupWithBlob2 htbl m2FnLookup_87) decode_m2Fn_87_Body
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_89) decode_m2Fn_89_Body
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_90) decode_m2Fn_90_Body
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_91) decode_m2FnBody_91
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_92) decode_m2FnBody_92
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_93) decode_m2FnBody_93
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_94) decode_m2FnBody_94
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_96) decode_m2FnBody_96
  have h := oracleSound_extend_cf hcfg h he fuel (m2LookupWithBlob2 htbl m2FnLookup_103) decode_m2Fn_103_Body
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_105) decode_m2FnBody_105
  have h := oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_106) decode_m2FnBody_106
  exact oracleSound_extend_sl hcfg h he (m2LookupWithBlob2 htbl m2FnLookup_110) decode_m2FnBody_110

theorem m2OracleL1_sound_withBlob2 (fuel : Nat) (tbl : List (ByteArray × ByteArray)) (blob2 : ByteArray)
    (cfg : VmConfig) (htbl : HasWhirM2Blake3TableWithBlob2 tbl blob2) (hcfg : OkCfg cfg) :
    OracleSound tbl cfg (m2OracleL1 fuel) := by
  have h0 := m2OracleL0_sound_withBlob2 fuel tbl blob2 cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg h0 h0 (m2LookupWithBlob2 htbl m2FnLookup_10) decode_m2FnBody_10
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_11) decode_m2FnBody_11
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_19) decode_m2FnBody_19
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_23) decode_m2FnBody_23
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_28) decode_m2FnBody_28
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_30) decode_m2FnBody_30
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_33) decode_m2FnBody_33
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_39) decode_m2FnBody_39
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_42) decode_m2FnBody_42
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_46) decode_m2FnBody_46
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_47) decode_m2FnBody_47
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_49) decode_m2FnBody_49
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_50) decode_m2FnBody_50
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_54) decode_m2FnBody_54
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_55) decode_m2FnBody_55
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_56) decode_m2FnBody_56
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_57) decode_m2FnBody_57
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_59) decode_m2FnBody_59
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_60) decode_m2FnBody_60
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_70) decode_m2FnBody_70
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_72) decode_m2FnBody_72
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_73) decode_m2FnBody_73
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_75) decode_m2FnBody_75
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_82) decode_m2FnBody_82
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_86) decode_m2FnBody_86
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_88) decode_m2FnBody_88
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_97) decode_m2Fn_97_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_98) decode_m2Fn_98_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_99) decode_m2Fn_99_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_100) decode_m2Fn_100_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_101) decode_m2FnBody_101
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_104) decode_m2FnBody_104
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_107) decode_m2FnBody_107
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_108) decode_m2FnBody_108
  have h := oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_109) decode_m2FnBody_109
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2LookupWithBlob2 htbl m2FnLookup_112) decode_m2FnBody_112
  exact oracleSound_extend_sl hcfg h h0 (m2LookupWithBlob2 htbl m2FnLookup_118) decode_m2Fn_118_Body

theorem m2OracleL2_sound_withBlob2 (fuel : Nat) (tbl : List (ByteArray × ByteArray)) (blob2 : ByteArray)
    (cfg : VmConfig) (htbl : HasWhirM2Blake3TableWithBlob2 tbl blob2) (hcfg : OkCfg cfg) :
    OracleSound tbl cfg (m2OracleL2 fuel) := by
  have h1 := m2OracleL1_sound_withBlob2 fuel tbl blob2 cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg h1 h1 (m2LookupWithBlob2 htbl m2FnLookup_3) decode_m2FnBody_3
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_5) decode_m2FnBody_5
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_6) decode_m2FnBody_6
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_7) decode_m2FnBody_7
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_8) decode_m2FnBody_8
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_9) decode_m2FnBody_9
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_13) decode_m2FnBody_13
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_22) decode_m2FnBody_22
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_25) decode_m2FnBody_25
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_29) decode_m2FnBody_29
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_34) decode_m2FnBody_34
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_35) decode_m2FnBody_35
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_36) decode_m2FnBody_36
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_45) decode_m2FnBody_45
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_51) decode_m2FnBody_51
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_52) decode_m2FnBody_52
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_53) decode_m2FnBody_53
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_62) decode_m2FnBody_62
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_95) decode_m2Fn_95_Body
  have h := oracleSound_extend_sl hcfg h h1 (m2LookupWithBlob2 htbl m2FnLookup_102) decode_m2Fn_102_Body
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_113) decode_m2FnBody_113
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_117) decode_m2Fn_117_Body
  have h := oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_120) decode_m2Fn_120_Body
  exact oracleSound_extend_cf hcfg h h1 fuel (m2LookupWithBlob2 htbl m2FnLookup_124) decode_m2Fn_124_Body

theorem m2OracleL3_sound_withBlob2 (fuel : Nat) (tbl : List (ByteArray × ByteArray)) (blob2 : ByteArray)
    (cfg : VmConfig) (htbl : HasWhirM2Blake3TableWithBlob2 tbl blob2) (hcfg : OkCfg cfg) :
    OracleSound tbl cfg (m2OracleL3 fuel) := by
  have h2 := m2OracleL2_sound_withBlob2 fuel tbl blob2 cfg htbl hcfg
  have h := oracleSound_extend_cf hcfg h2 h2 fuel (m2LookupWithBlob2 htbl m2FnLookup_24) decode_m2FnBody_24
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_27) decode_m2FnBody_27
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_41) decode_m2FnBody_41
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_43) decode_m2FnBody_43
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_64) decode_m2FnBody_64
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_65) decode_m2FnBody_65
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2LookupWithBlob2 htbl m2FnLookup_111) decode_m2FnBody_111
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_114) decode_m2FnBody_114
  have h := oracleSound_extend_sl hcfg h h2 (m2LookupWithBlob2 htbl m2FnLookup_115) decode_m2Fn_115_Body
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2LookupWithBlob2 htbl m2FnLookup_116) decode_m2FnBody_116
  have h := oracleSound_extend_cf hcfg h h2 fuel (m2LookupWithBlob2 htbl m2FnLookup_119) decode_m2Fn_119_Body
  exact oracleSound_extend_cf hcfg h h2 fuel (m2LookupWithBlob2 htbl m2FnLookup_121) decode_m2FnBody_121

/-! ## Section 2: 100.0% Certification of Shipped `blob2.hex` (`5,329 B`, `3,879` Opcodes) -/

/-- **100.0% Certification of Shipped `blob2.hex` (`EVAL_M2_AIR_AND_LEAF`, `5,329 B`, `3,879` ops):**
    For ALL `OkCfg cfg`, ALL `HasWhirM2Blake3TableWithBlob2 fn blob2` (the exact `fnTable` after
    `fn127` defines `0x63 := blob2`), and ALL `tx, idx, sin, alt`, any successful evaluation of
    `whirM2Blake3_blob2_ops` (`3,879` opcodes) under `m2ExecSl (m2OracleL3 fuel)` satisfies exact
    `RunsTo cost` in `CashVM.runLoop`! -/
theorem cert_m2_blob2_EVAL_M2_AIR_AND_LEAF (blob2 : ByteArray) :
    FnSpec whirM2Blake3_blob2_ops (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3TableWithBlob2 fn blob2 ∧ fnOut = fn ∧
      ∃ fuel, m2ExecSl (m2OracleL3 fuel) whirM2Blake3_blob2_ops tx idx sin alt = some (sout, altOut, cost)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfn, fuel, hrun⟩
  rw [hfn]
  exact slRun_full_sound hcfg (m2OracleL3_sound_withBlob2 fuel fn blob2 cfg htbl hcfg) hact hrun

/-! ## Section 3: Bidirectional `blob2.hex` Code Authentication & 60 B Zero-Pad Security (`fn127`) -/

private theorem m2_encode_60 : ByteArray.mk #[0x3c] = encodeScriptNum (Int.ofNat 60) :=
  (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem m2_encode_0_empty : ByteArray.empty = encodeScriptNum 0 := rfl

private theorem rt_define_m2 {ops ip cs fid body r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDefine)
    (hfidLen : fid.size ≤ 7) (hfresh : fnLookup fn fid = none)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs, stack := r, altStack := alt,
                        controlStack := ctrl, fnTable := (fid, body) :: fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := fid :: body :: r, altStack := alt,
                     controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd := by
  have hmax : ¬ (cfg.maxFunctionIdLength < fid.size) := by
    have := hcfg.2.2.2; omega
  apply runsTo_trans _ hnext
  apply runsTo_step_eq _ _ .opDefine rfl hip hop
  unfold stepOne stepActive
  simp [hact, hmax, hfresh]

/-- After `R.hex` + `blob1.hex` install (`whirM2Blake3_fnTable ++ [(0x81, blob1)]`), runtime ID `0x63`
    is guaranteed undefined (`none`), ready for `fn127` (`ROLE_CODE_AIR`) to `OP_DEFINE` `blob2.hex`. -/
theorem m2_fnLookup_63_none_after_R :
    fnLookup (whirM2Blake3_fnTable ++ [(ByteArray.mk #[0x81], whirM2Blake3_blob1)]) m2Blob2FnId = none := by
  have h1 : ∀ (l : List (ByteArray × ByteArray)),
      (l.map Prod.fst).all (fun k => m2Blob2FnId != k) = true → fnLookup l m2Blob2FnId = none := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hall
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
      unfold fnLookup
      have hne : (p.1 == m2Blob2FnId) = false := by
        have hne' : m2Blob2FnId ≠ p.1 := by simpa [bne_iff_ne] using hall.1
        exact beq_false_of_ne (Ne.symm hne')
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hall.2
  apply h1
  simp only [List.map_append, List.all_append, m2_fnTable_keys_ne_63, Bool.true_and]
  decide

/-- **Bidirectional `ROLE_CODE_AIR` (`fn127`, `id=0x3e`) Code Authentication & 60 B Zero-Pad Theorem:**
    On ANY 3-item input stack `[pad, aux48, blob2]`, ANY `OkCfg cfg`, and ANY `fn` where `0x63`
    is not yet defined (`fnLookup fn m2Blob2FnId = none`), the 14-op authentication & installation
    prefix (`ops 0..13`) of shipped `m2FnOps_127` succeeds
    (`∃ st14, RunsTo 14 st0 st14 ∧ st14.error = none ∧ st14.ip = 14`) **if and only if**:
    1. `pad = m2ZeroPad 60` (**exact 60-byte all-zero pad — 0 B witness malleability!**), AND
    2. `Sha256.sha256 blob2 = whirM2Blake3_blob2Hash`
       (`4e32c8d5c0bfcc5143dd1de9e7b25077a281a663a635b2201033d226d4390003`,
       **unconditional SHA-256 authentication of `blob2.hex`!**).
    When both hold, `fn127` transitions in exact 14 steps to `ip = 14`, `stack = [aux48]`,
    `fnTable = (0x63, blob2) :: fn` ready for `0x63 OP_INVOKE`! -/
theorem cert_m2_fn127_auth_blob2_and_pad_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (hfresh63 : fnLookup fn m2Blob2FnId = none)
    (alt : List ByteArray) (cs : Nat)
    (pad aux48 blob2 : ByteArray) :
    let st0 : VmState :=
      { ops := m2FnOps_127, ip := 0, codeSep := cs, stack := [pad, aux48, blob2], altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((∃ st14, RunsTo 14 st0 st14 ∧ st14.error = none ∧ st14.ip = 14) ↔
      (pad = m2ZeroPad 60 ∧ Sha256.sha256 blob2 = whirM2Blake3_blob2Hash)) ∧
    ((pad = m2ZeroPad 60 ∧ Sha256.sha256 blob2 = whirM2Blake3_blob2Hash) →
      RunsTo 14 st0
        { st0 with ip := 14, stack := [aux48], fnTable := (m2Blob2FnId, blob2) :: fn }) := by
  intro st0
  have hfit3 : FitsNum (Int.ofNat 3) := fitsNum_small 3 (by decide)
  have hfit60 : FitsNum (Int.ofNat 60) := fitsNum_small 60 (by decide)
  have hfit0 : FitsNum 0 := fitsNum_small 0 (by decide)
  -- Ops 0..5 run unconditionally (DEPTH, 3, NUMEQV, OP_0, [0x3c], NUM2BIN) → ip = 6 (OP_EQUALVERIFY on pad)
  let st6 : VmState :=
    { st0 with ip := 6, stack := [m2ZeroPad 60, pad, aux48, blob2] }
  have hPre6 : RunsTo 6 st0 st6 := by
    dsimp only [st0, st6]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
    apply rt_depth rfl (by decide) rfl
    apply rt_smallInt 3 rfl (by decide) rfl
    apply rt_numEqVerify hcfg rfl (by decide) rfl hfit3 hfit3 rfl
    apply rt_push .op0 ByteArray.empty hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x3c]) hcfg rfl (by decide) rfl (by decide) (by decide)
    rw [m2_encode_60, m2_encode_0_empty]
    apply rt_num2bin hcfg rfl (by decide) rfl hfit60 (by decide) hfit0 (padScriptNum_zero_eq_zeroPad 60)
    exact runsTo_refl _
  -- Helper: from pad = m2ZeroPad 60, run ops 6..9 (EQV, OVER, SHA256, push blob2Hash) → ip = 10 (OP_EQUALVERIFY on hash)
  let st10 : VmState :=
    { st0 with ip := 10, stack := [whirM2Blake3_blob2Hash, Sha256.sha256 blob2, aux48, blob2] }
  have hMid10 : pad = m2ZeroPad 60 → RunsTo 10 st0 st10 := by
    intro hpad
    have hStep4 : RunsTo 4 st6 st10 := by
      dsimp only [st6, st10, st0]
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 0))) = 4)
      apply rt_eqVerify rfl (by decide) rfl hpad
      apply rt_over rfl (by decide) rfl
      apply rt_sha256 rfl (by decide) rfl
      apply rt_push (.direct 32) whirM2Blake3_blob2Hash hcfg rfl (by decide) rfl (by decide) (by decide)
      exact runsTo_refl _
    exact runsTo_trans hPre6 hStep4
  -- Helper: from both conditions, run ops 10..13 (EQV, SWAP, push [0x63], OP_DEFINE) → ip = 14
  have hSucc : (pad = m2ZeroPad 60 ∧ Sha256.sha256 blob2 = whirM2Blake3_blob2Hash) →
      RunsTo 14 st0 { st0 with ip := 14, stack := [aux48], fnTable := (m2Blob2FnId, blob2) :: fn } := by
    intro ⟨hpad, hhash⟩
    have hStep4 : RunsTo 4 st10 { st0 with ip := 14, stack := [aux48], fnTable := (m2Blob2FnId, blob2) :: fn } := by
      dsimp only [st10, st0]
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + 0))) = 4)
      apply rt_eqVerify rfl (by decide) rfl hhash
      apply rt_swap rfl (by decide) rfl
      apply rt_push (.direct 1) m2Blob2FnId hcfg rfl (by decide) rfl (by decide) (by decide)
      apply rt_define_m2 hcfg rfl (by decide) rfl (by decide) hfresh63
      exact runsTo_refl _
    exact runsTo_trans (hMid10 hpad) hStep4
  -- Helper: unwindFrames preserves error = none
  have hpres : ∀ (n : Nat) (s : VmState), s.error = none → (unwindFrames s n).error = none := by
    intro n; induction n with
    | zero => intro s hs; exact hs
    | succ k ih =>
      intro s hs; unfold unwindFrames
      split
      · cases hc : s.controlStack with
        | nil => exact hs
        | cons ce _ => cases ce with
          | callFrame _ _ _ => exact ih _ hs
          | cond _ => exact hs
          | loop _ _ => exact hs
      · exact hs
  have hrun0_ne_fail : ∀ (s : VmState), s.error = none → (runLoop 0 s).error ≠ some .failedVerify := by
    intro s hs
    unfold runLoop; rw [hs]; dsimp only
    have hUnw := hpres (s.controlStack.length + 1) s hs
    split
    · simp [fail]
    · split
      · simp [hUnw]
      · simp [fail]
  refine ⟨⟨?_, fun hboth => ⟨_, hSucc hboth, rfl, rfl⟩⟩, hSucc⟩
  intro ⟨st14, h14, herr14, _⟩
  have hpad : pad = m2ZeroPad 60 := by
    by_cases hp : pad = m2ZeroPad 60
    · exact hp
    · exfalso
      have hRun14 := h14 0
      have hRun6 := hPre6 8
      rw [show (14 : Nat) + 0 = 6 + 8 from rfl] at hRun14
      have hEqLoop : runLoop 0 st14 = runLoop 8 st6 := hRun14.symm.trans hRun6
      have hneBeq : (pad == m2ZeroPad 60) = false := beq_false_of_ne hp
      have hlt6 : (6 : Nat) < m2FnOps_127.size := by decide
      have hnge6 : ¬ ((6 : Nat) ≥ m2FnOps_127.size) := by decide
      have hop6 : m2FnOps_127[6]'(by decide) = .opEqualVerify := rfl
      have hRhsErr : (runLoop 8 st6).error = some .failedVerify := by
        dsimp only [st6, st0]
        unfold runLoop
        simp only [unwindFrames, hnge6, ↓reduceIte, hlt6, ↓reduceDIte, hop6]
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneBeq, fail]
        unfold runLoop; rfl
      have hLhsNe := hrun0_ne_fail st14 herr14
      rw [hEqLoop, hRhsErr] at hLhsNe
      exact hLhsNe rfl
  have hhash : Sha256.sha256 blob2 = whirM2Blake3_blob2Hash := by
    by_cases hh : Sha256.sha256 blob2 = whirM2Blake3_blob2Hash
    · exact hh
    · exfalso
      have hRun14 := h14 0
      have hRun10 := (hMid10 hpad) 4
      rw [show (14 : Nat) + 0 = 10 + 4 from rfl] at hRun14
      have hEqLoop : runLoop 0 st14 = runLoop 4 st10 := hRun14.symm.trans hRun10
      have hneBeq : (Sha256.sha256 blob2 == whirM2Blake3_blob2Hash) = false := beq_false_of_ne hh
      have hlt10 : (10 : Nat) < m2FnOps_127.size := by decide
      have hnge10 : ¬ ((10 : Nat) ≥ m2FnOps_127.size) := by decide
      have hop10 : m2FnOps_127[10]'(by decide) = .opEqualVerify := rfl
      have hRhsErr : (runLoop 4 st10).error = some .failedVerify := by
        dsimp only [st10, st0]
        unfold runLoop
        simp only [unwindFrames, hnge10, ↓reduceIte, hlt10, ↓reduceDIte, hop10]
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneBeq, fail]
        unfold runLoop; rfl
      have hLhsNe := hrun0_ne_fail st14 herr14
      rw [hEqLoop, hRhsErr] at hLhsNe
      exact hLhsNe rfl
  exact ⟨hpad, hhash⟩

/-! ## Section 4: End-to-End Certification of `fn127` (`ROLE_CODE_AIR`, Input 2) -/

/-- **End-to-End Certification of `fn127` (`id=0x3e`, `ROLE_CODE_AIR`, Input 2):**
    Composes `cert_m2_fn127_auth_blob2_and_pad_iff` (all 14 ops), `whirM2Blake3_sha256_blob2`
    (pure-kernel SHA-256 of `5,329 B` `blob2.hex`), `whirM2Blake3_decode_blob2` (pure-kernel
    decoding of all `3,879` opcodes), and `cert_m2_blob2_EVAL_M2_AIR_AND_LEAF` (`3,879` ops)
    into a single end-to-end `FnSpec m2FnOps_127` theorem! -/
theorem cert_m2_fn127_ROLE_CODE_AIR :
    FnSpec m2FnOps_127 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ fnLookup fn m2Blob2FnId = none ∧
      fnOut = (m2Blob2FnId, whirM2Blake3_blob2) :: fn ∧
      ∃ (aux48 : ByteArray) (fuel cBlob2 : Nat),
        sin = [m2ZeroPad 60, aux48, whirM2Blake3_blob2] ∧
        cost = 16 + cBlob2 ∧
        m2ExecSl (m2OracleL3 fuel) whirM2Blake3_blob2_ops tx idx [aux48] alt = some (sout, altOut, cBlob2)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hfresh63, rfl, aux48, fuel, cBlob2, rfl, rfl, hblobRun⟩
  have hfit3 : FitsNum (Int.ofNat 3) := fitsNum_small 3 (by decide)
  have hfit60 : FitsNum (Int.ofNat 60) := fitsNum_small 60 (by decide)
  have hfit0 : FitsNum 0 := fitsNum_small 0 (by decide)
  have hlk63 : fnLookup ((m2Blob2FnId, whirM2Blake3_blob2) :: fn) m2Blob2FnId = some whirM2Blake3_blob2 := by
    unfold fnLookup; simp
  have htblB2 : HasWhirM2Blake3TableWithBlob2 ((m2Blob2FnId, whirM2Blake3_blob2) :: fn) whirM2Blake3_blob2 :=
    ⟨fn, htbl, rfl⟩
  apply rt_cast_cost (show 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + cBlob2 + 0))))))))))))))) = 16 + cBlob2 by omega)
  apply rt_depth hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_numEqVerify hcfg hact (by decide) rfl hfit3 hfit3 rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x3c]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2_encode_60, m2_encode_0_empty]
  apply rt_num2bin hcfg hact (by decide) rfl hfit60 (by decide) hfit0 (padScriptNum_zero_eq_zeroPad 60)
  apply rt_eqVerify hact (by decide) rfl rfl
  apply rt_over hact (by decide) rfl
  apply rt_sha256 hact (by decide) rfl
  apply rt_push (.direct 32) whirM2Blake3_blob2Hash hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_eqVerify hact (by decide) rfl whirM2Blake3_sha256_blob2
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) m2Blob2FnId hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_define_m2 hcfg hact (by decide) rfl (by decide) hfresh63
  apply rt_push (.direct 1) m2Blob2FnId hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke (cert_m2_blob2_EVAL_M2_AIR_AND_LEAF whirM2Blake3_blob2) hact (by decide) rfl
    hlk63 whirM2Blake3_decode_blob2
    ⟨hcfg, htblB2, rfl, fuel, hblobRun⟩
  exact runsTo_refl _

end CashVM.WhirM2Blake3Cert
