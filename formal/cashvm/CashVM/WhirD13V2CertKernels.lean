import CashVM.WhirD13V2CertKron

/-!
# CashVM.WhirD13V2CertKernels

Direct zero-`sorry` Lean 4 bytecode certification (Part 4) of **21 high-level cryptographic,
Poseidon2 internal/external linear-layer, Horner polynomial evaluation, Fiat-Shamir squeezing,
Lagrange interpolation, and `OP_BEGIN .. OP_UNTIL` loop `OP_DEFINE` functions** extracted
directly from the exact shipped `9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

- **Exact byte-identical reuse from `whir-m1-d13` (2 functions):**
  `98` (`POW5`, 134 B), `41` (`SQZ_EF`, 52 B)
- **Fiat-Shamir & streaming packing loops (5 functions):**
  `45` (`SQZ_EF_PK_ALT`, 6 B), `79` (`SWAP_SPLIT24_OBS_SQZ`, 13 B),
  `42` (`PK24_TAIL_LOOP`, 12 B), `48` (`SPLIT192_PK24_LOOP`, 7 B), `32` (`PK24_HEAD_LOOP`, 46 B)
- **Horner polynomial evaluation, equality folding & altstack draining (7 functions):**
  `13` (`ACCUM_COL17_LOOP`, 34 B), `59` (`PICK28_3_ACCUM4`, 12 B), `68` (`ME_AND_ACCUM`, 15 B),
  `81` (`EVAL_INV105_PACK`, 17 B), `84` (`ALT2_UNP_COLSK_ACCUM`, 20 B),
  `53` (`EQ_FOLD_LOOP`, 17 B), `74` (`ALT_DRAIN_SENTINEL`, 14 B)
- **Poseidon2 internal/external matrices & Lagrange interpolation (7 functions):**
  `91` (`P2_SUM8_DIAG0`, 31 B), `88` (`P2_DIAG_PART1`, 24 B), `90` (`P2_DIAG_PART2`, 27 B),
  `109` (`P2_INT_MAT_RAW`, 42 B), `110` (`P2_INT_MAT_CANON`, 57 B),
  `94` (`LAGRANGE_BLOCK`, 56 B), `106` (`P2_M8_DIFF`, 77 B)

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

set_option maxRecDepth 2000

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes

/-! ## Helpers for ByteArray Concatenation & Loop Condition Booleans -/

private theorem encodeNotNat_eq_encodeBool (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem ba_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ba_ext
  rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.take_left]

private theorem ba_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext
  rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl
  rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

/-- Concatenate a list of byte arrays left-to-right. -/
def concatBytes : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ concatBytes bs

theorem concatBytes_append (xs ys : List ByteArray) :
    concatBytes (xs ++ ys) = concatBytes xs ++ concatBytes ys := by
  induction xs with
  | nil =>
    apply ba_ext; simp [concatBytes, ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
  | cons x xs ih =>
    apply ba_ext; simp only [List.cons_append, concatBytes, ih, ba_data_append, Array.append_assoc]

theorem concatBytes_size_24 (xs : List ByteArray) (h : ∀ b ∈ xs, b.size = 24) :
    (concatBytes xs).size = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [concatBytes, List.length_cons]
    have hsz : (x ++ concatBytes xs).size = x.size + (concatBytes xs).size := by
      change (x ++ concatBytes xs).data.size = x.data.size + (concatBytes xs).data.size
      rw [ba_data_append, Array.size_append]
    rw [hsz, h x (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]
    omega

/-! ## Section 1: Exact Byte-Identical Reuses (`98 = POW5`, `41 = SQZ_EF`) & Fiat-Shamir (`45`, `79`) -/

set_option maxRecDepth 2000 in
theorem v2FnBody_98_eq_d13 : v2FnBody_98 = fnBody_73 := by decide
theorem decode_v2FnBody_98 : decodeBytecode v2FnBody_98 = some fnOps_73 := by
  rw [v2FnBody_98_eq_d13]; exact decode_fnBody_73
theorem v2FnLookup_98 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x62]) = some v2FnBody_98 := rfl
abbrev cert_v2_fn98_POW5 := @cert_fn73_POW5

theorem v2FnBody_41_eq_d13 : v2FnBody_41 = fnBody_30 := by decide
theorem decode_v2FnBody_41 : decodeBytecode v2FnBody_41 = some fnOps_30 := by
  rw [v2FnBody_41_eq_d13]; exact decode_fnBody_30
theorem v2FnLookup_41 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x29]) = some v2FnBody_41 := rfl
abbrev cert_v2_fn41_SQZ_EF := @cert_fn30_SQZ_EF

def v2FnOps_45 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack]
theorem decode_v2FnBody_45 : decodeBytecode v2FnBody_45 = some v2FnOps_45 :=
  decode_of_list_eq v2FnBody_45 v2FnOps_45 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_45 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2d]) = some v2FnBody_45 := rfl

/-- **Certified `v2FnBody_45` (`SQZ_EF_PK_ALT`, 6 B):** compositional `SQZ_EF` (`41`) → `PK_EF` (`2`) → `OP_TOALTSTACK`! -/
theorem cert_v2_fn45_SQZ_EF_PK_ALT :
    FnSpec v2FnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ fnOut = fn ∧
      ∃ (k : Nat) (st : ByteArray) (rest : List ByteArray),
        st.size ≤ 9999 ∧ SqzAcceptsAt k st ∧ cost = 26 + 39 * (k + 1) ∧
        let (st', a) := sqzEfIter k st
        sin = st :: rest ∧
        sout = st' :: rest ∧
        altOut = encodeEF3_24 a :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hfn, k, st, rest, hsz, hacc, hcost, hsin, hsout, halt⟩ cs ctrl hact
  subst hfn; subst hcost; subst hsin; subst hsout; subst halt
  let st' := (sqzEfIter k st).1
  let a := (sqzEfIter k st).2
  have haC : a.canonical := sqzEfIter_canonical k st hacc
  let s0 : VmState := {
    ops := v2FnOps_45, ip := 0, codeSep := cs, stack := st :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x29]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn41_SQZ_EF
    { s0 with stack := ByteArray.mk #[0x29] :: st :: rest, ip := 1 }
    (ByteArray.mk #[0x29]) v2FnBody_41 (st :: rest)
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest) alt fnOut (1 + 39 * (k + 1))
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_41) decode_v2FnBody_41
    ⟨hcfg, rfl, rfl, k, st, rest, hsz, hacc, rfl, rfl, rfl⟩
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest, ip := 2 }
    2 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := invoke_spec_fn cert_v2_fn2_PK_EF
    { s0 with stack := encodeScriptNum 2 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest, ip := 3 }
    (encodeScriptNum 2) v2FnBody_2
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: st' :: rest)
    (encodeEF3_24 a :: st' :: rest) alt fnOut 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, a, st' :: rest, haC, rfl, rfl⟩
  have h4 := step1_toAltStack { s0 with stack := encodeEF3_24 a :: st' :: rest, ip := 4 }
    (encodeEF3_24 a) (st' :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [show 1 + (1 + (1 + 39 * (k + 1))) + 1 + (1 + 20) + 1 = 26 + 39 * (k + 1) by omega] at htot
  exact htot

def v2FnOps_79 : Array Opcode :=
  #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opRot, .opSmallInt 2, .opPick,
    .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke]
theorem decode_v2FnBody_79 : decodeBytecode v2FnBody_79 = some v2FnOps_79 :=
  decode_of_list_eq v2FnBody_79 v2FnOps_79 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_79 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4f]) = some v2FnBody_79 := rfl

/-- **Certified `v2FnBody_79` (`SWAP_SPLIT24_OBS_SQZ`, 13 B):** splits 24B prefix `p` from proof buffer `bs`,
    absorbs `p` into Fiat-Shamir state `st` via `66` (`OBS`), and squeezes+packs a canonical `F_{p³}`
    challenge onto altstack via `45` (`SQZ_EF_PK_ALT`)! -/
theorem cert_v2_fn79_SWAP_SPLIT24_OBS_SQZ :
    FnSpec v2FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ fnOut = fn ∧
      ∃ (k : Nat) (st bs : ByteArray) (rest : List ByteArray),
        24 ≤ bs.size ∧ st.size + 1 + 24 ≤ 10000 ∧
        let p := bs.extract 0 24
        let rem := bs.extract 24 bs.size
        let st1 := obsSpec st p
        SqzAcceptsAt k st1 ∧ cost = 42 + 39 * (k + 1) ∧
        let (st2, a) := sqzEfIter k st1
        sin = st :: bs :: rest ∧
        sout = st2 :: rem :: p :: rest ∧
        altOut = encodeEF3_24 a :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hfn, k, st, bs, rest, hbs, hstSz, hacc, hcost, hsin, hsout, halt⟩ cs ctrl hact
  subst hfn; subst hcost; subst hsin; subst hsout; subst halt
  let p := bs.extract 0 24
  let rem := bs.extract 24 bs.size
  let st1 := obsSpec st p
  let st2 := (sqzEfIter k st1).1
  let a := (sqzEfIter k st1).2
  have hpSz : p.size = 24 := by rw [ba_size_extract bs 0 24 (by omega)]; omega
  have hst1Sz : st1.size ≤ 9999 := by have : st1.size = 32 := sha256_size _; omega
  have hlk66 : fnLookup fnOut (ByteArray.mk #[0x42]) = some v2FnBody_66 :=
    v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x42]) = some v2FnBody_66 from rfl)
  let s0 : VmState := {
    ops := v2FnOps_79, ip := 0, codeSep := cs, stack := st :: bs :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_swap s0 st bs rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_push { s0 with stack := bs :: st :: rest, ip := 1 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at h1
  have h2 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 24) :: bs :: st :: rest, ip := 2 }
    24 bs (st :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 24 (by decide)) rfl hbs
  have h3 := step1_rot { s0 with stack := rem :: p :: st :: rest, ip := 3 } rem p st rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h4 := step1_smallInt { s0 with stack := st :: rem :: p :: rest, ip := 4 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 2 :: st :: rem :: p :: rest, ip := 5 } 2 p (st :: rem :: p :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h6 := step1_push { s0 with stack := p :: st :: rem :: p :: rest, ip := 6 } (.direct 1) (ByteArray.mk #[0x42]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h7 := invoke_spec_fn cert_v2_fn66_OBS
    { s0 with stack := ByteArray.mk #[0x42] :: p :: st :: rem :: p :: rest, ip := 7 }
    (ByteArray.mk #[0x42]) v2FnBody_66 (p :: st :: rem :: p :: rest)
    (st1 :: rem :: p :: rest) alt fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk66 decode_v2FnBody_66
    ⟨hcfg, rfl, rfl, rfl, p, st, rem :: p :: rest, by omega, rfl, rfl⟩
  have h8 := step1_push { s0 with stack := st1 :: rem :: p :: rest, ip := 8 } (.direct 1) (ByteArray.mk #[0x2d]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn45_SQZ_EF_PK_ALT
    { s0 with stack := ByteArray.mk #[0x2d] :: st1 :: rem :: p :: rest, ip := 9 }
    (ByteArray.mk #[0x2d]) v2FnBody_45 (st1 :: rem :: p :: rest)
    (st2 :: rem :: p :: rest) (encodeEF3_24 a :: alt) fnOut (26 + 39 * (k + 1))
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_45) decode_v2FnBody_45
    ⟨hcfg, htbl, rfl, k, st1, rem :: p :: rest, hst1Sz, hacc, rfl, rfl, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  rw [show 1 + 1 + 1 + 1 + 1 + 1 + 1 + (1 + 6) + 1 + (1 + (26 + 39 * (k + 1))) = 42 + 39 * (k + 1) by omega] at htot
  exact htot

/-! ## Section 2: Streaming 24B-to-`pack17` Loops (`42`, `48`, `32`) -/

def v2FnOps_42 : Array Opcode :=
  #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke,
    .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
theorem decode_v2FnBody_42 : decodeBytecode v2FnBody_42 = some v2FnOps_42 :=
  decode_of_list_eq v2FnBody_42 v2FnOps_42 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_42 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2a]) = some v2FnBody_42 := rfl

private theorem list_snoc_decomp {α : Type} : ∀ xs : List α, xs ≠ [] → ∃ pre last, xs = pre ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: tl, _ =>
    let ⟨pre, last, hp⟩ := list_snoc_decomp (y :: tl) (List.cons_ne_nil _ _)
    ⟨x :: pre, last, by simp [hp]⟩

/-- **Certified `v2FnBody_42` (`PK24_TAIL_LOOP`, 12 B):** `OP_BEGIN .. OP_UNTIL` loop induction!
    Pops every 24-byte `EF3` chunk from the tail of `concatBytes chunks` (`chunks ≠ []`, total `≤ 10000 B`)
    via `44` (`POP_TAIL_24`) and packs each into a 17B-stride integer via `50` (`PK24_TO_17_ALT`),
    leaving `chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest` on the stack! -/
theorem cert_v2_fn42_PK24_TAIL_LOOP :
    FnSpec v2FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (chunks : List ByteArray) (rest : List ByteArray),
        chunks ≠ [] ∧ (∀ b ∈ chunks, b.size = 24) ∧ 24 * chunks.length ≤ 10000 ∧
        cost = 2 + 35 * chunks.length ∧
        sin = concatBytes chunks :: rest ∧
        sout = chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, chunks, rest, hne, h24, hle, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk44 := v2FnLookup_of_hasTable htbl v2FnLookup_44
  have hlk50 := v2FnLookup_of_hasTable htbl v2FnLookup_50
  let mkS : Nat → List ByteArray → List ControlEntry → VmState := fun ip stk ct =>
    { ops := v2FnOps_42, ip := ip, codeSep := cs, stack := stk, altStack := altOut,
      controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hbeg := runsTo_begin (mkS 0 (concatBytes chunks :: rest) ctrl) rfl hact (by dsimp [mkS]; decide) rfl
  -- Induction on `n` where `xs.length = n + 1`
  have hloop : ∀ (n : Nat) (xs : List ByteArray) (accStk : List ByteArray),
      xs.length = n + 1 → (∀ b ∈ xs, b.size = 24) → 24 * xs.length ≤ 10000 →
      RunsTo (35 * (n + 1))
        (mkS 1 (concatBytes xs :: accStk) (.loop 0 false :: ctrl))
        (mkS 9 (ByteArray.empty :: xs.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ accStk) ctrl) := by
    intro n
    induction n with
    | zero =>
      intro xs accStk hlen hx24 hxle
      rcases xs with _ | ⟨b, xs'⟩
      · cases hlen
      · rcases xs' with _ | ⟨_, _⟩
        · have hb24 : b.size = 24 := hx24 b (List.Mem.head _)
          have hcat : concatBytes [b] = b := by
            apply ba_ext; simp [concatBytes, ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
          have hsub : b.size - 24 = 0 := by omega
          have hex0 : b.extract 0 (b.size - 24) = ByteArray.empty := by
            rw [hsub]; apply ba_ext; rw [ba_data_extract _ 0 0 (Nat.le_refl _)]
            apply Array.toList_inj.mp; simp [Array.toList_extract, List.extract_eq_take_drop, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
          have hex1 : b.extract (b.size - 24) b.size = b := by
            rw [hsub]; apply ba_ext; rw [ba_data_extract _ 0 b.size (Nat.zero_le _)]
            apply Array.toList_inj.mp; simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
            exact List.take_of_length_le (Nat.le_refl _)
          rw [hcat]
          have t0 := step1_push (mkS 1 (b :: accStk) (.loop 0 false :: ctrl)) (.direct 1) (ByteArray.mk #[0x2c]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
          have t1 := invoke_spec_fn cert_v2_fn44_POP_TAIL_24
            (mkS 2 (ByteArray.mk #[0x2c] :: b :: accStk) (.loop 0 false :: ctrl))
            (ByteArray.mk #[0x2c]) v2FnBody_44 (b :: accStk)
            (ByteArray.empty :: b :: accStk) altOut fnOut 5
            rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk44 decode_v2FnBody_44
            ⟨hcfg, rfl, rfl, rfl, b, accStk, by omega, by omega, rfl, by rw [hex0, hex1]⟩
          have t2 := step1_push (mkS 3 (ByteArray.empty :: b :: accStk) (.loop 0 false :: ctrl)) (.direct 1) (ByteArray.mk #[0x32]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
          let pk := encodeScriptNum (pack17 (decodeEF3_24 b))
          have t3 := invoke_spec_fn cert_v2_fn50_PK24_TO_17_ALT
            (mkS 4 (ByteArray.mk #[0x32] :: ByteArray.empty :: b :: accStk) (.loop 0 false :: ctrl))
            (ByteArray.mk #[0x32]) v2FnBody_50 (ByteArray.empty :: b :: accStk)
            (pk :: accStk) (ByteArray.empty :: altOut) fnOut 22
            rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk50 decode_v2FnBody_50
            ⟨hcfg, htbl, rfl, rfl, ByteArray.empty, b, accStk, hb24, rfl, rfl, rfl⟩
          have t4 := step1_fromAltStack { mkS 5 (pk :: accStk) (.loop 0 false :: ctrl) with altStack := ByteArray.empty :: altOut }
            ByteArray.empty altOut rfl hactL (by dsimp [mkS]; decide) rfl rfl
          have t5 := step1_size (mkS 6 (ByteArray.empty :: pk :: accStk) (.loop 0 false :: ctrl))
            ByteArray.empty (pk :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
          have t6 := step1_not (mkS 7 (encodeScriptNum (Int.ofNat ByteArray.empty.size) :: ByteArray.empty :: pk :: accStk) (.loop 0 false :: ctrl))
            (Int.ofNat ByteArray.empty.size) (ByteArray.empty :: pk :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 0 (by decide)) rfl
          rw [encodeNotNat_eq_encodeBool] at t6
          have t7 := runsTo_until_exit (mkS 8 (encodeBool (ByteArray.empty.size == 0) :: ByteArray.empty :: pk :: accStk) (.loop 0 false :: ctrl))
            0 ctrl (encodeBool (ByteArray.empty.size == 0)) (ByteArray.empty :: pk :: accStk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl (by decide)
          have hres := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4) t5) t6) t7
          exact hres
        · simp at hlen
    | succ m ih =>
      intro xs accStk hlen hx24 hxle
      have hxsNe : xs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      obtain ⟨pre, last, hdl⟩ := list_snoc_decomp xs hxsNe
      have hpreLen : pre.length = m + 1 := by
        rw [hdl, List.length_append] at hlen; simp at hlen; omega
      have hpre24 : ∀ b ∈ pre, b.size = 24 := fun b hb =>
        hx24 b (by rw [hdl]; exact List.mem_append_left [last] hb)
      have hlast24 : last.size = 24 := hx24 last (by rw [hdl]; exact List.mem_append_right pre (List.Mem.head _))
      have hpreSz : (concatBytes pre).size = 24 * (m + 1) := by
        rw [concatBytes_size_24 pre hpre24, hpreLen]
      have hcatEq : concatBytes xs = concatBytes pre ++ last := by
        rw [hdl, concatBytes_append]
        have hl : concatBytes [last] = last := by apply ba_ext; simp [concatBytes, ba_data_append, ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
        rw [hl]
      have htotSz : (concatBytes pre ++ last).size = 24 * (m + 1) + 24 := by
        change (concatBytes pre ++ last).data.size = 24 * (m + 1) + 24
        rw [ba_data_append, Array.size_append]; change (concatBytes pre).size + last.size = _; omega
      have hexL : (concatBytes pre ++ last).extract 0 ((concatBytes pre ++ last).size - 24) = concatBytes pre := by
        rw [show (concatBytes pre ++ last).size - 24 = (concatBytes pre).size by omega]
        exact ba_extract_append_left (concatBytes pre) last
      have hexR : (concatBytes pre ++ last).extract ((concatBytes pre ++ last).size - 24) (concatBytes pre ++ last).size = last := by
        rw [show (concatBytes pre ++ last).size - 24 = (concatBytes pre).size by omega]
        exact ba_extract_append_right (concatBytes pre) last
      let bs := concatBytes pre ++ last
      let pk := encodeScriptNum (pack17 (decodeEF3_24 last))
      have t0 := step1_push (mkS 1 (bs :: accStk) (.loop 0 false :: ctrl)) (.direct 1) (ByteArray.mk #[0x2c]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t1 := invoke_spec_fn cert_v2_fn44_POP_TAIL_24
        (mkS 2 (ByteArray.mk #[0x2c] :: bs :: accStk) (.loop 0 false :: ctrl))
        (ByteArray.mk #[0x2c]) v2FnBody_44 (bs :: accStk)
        (concatBytes pre :: last :: accStk) altOut fnOut 5
        rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk44 decode_v2FnBody_44
        ⟨hcfg, rfl, rfl, rfl, bs, accStk, by change 24 ≤ (concatBytes pre ++ last).size; omega, by change (concatBytes pre ++ last).size ≤ 10000; omega, rfl, by rw [hexL, hexR]⟩
      have t2 := step1_push (mkS 3 (concatBytes pre :: last :: accStk) (.loop 0 false :: ctrl)) (.direct 1) (ByteArray.mk #[0x32]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t3 := invoke_spec_fn cert_v2_fn50_PK24_TO_17_ALT
        (mkS 4 (ByteArray.mk #[0x32] :: concatBytes pre :: last :: accStk) (.loop 0 false :: ctrl))
        (ByteArray.mk #[0x32]) v2FnBody_50 (concatBytes pre :: last :: accStk)
        (pk :: accStk) (concatBytes pre :: altOut) fnOut 22
        rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk50 decode_v2FnBody_50
        ⟨hcfg, htbl, rfl, rfl, concatBytes pre, last, accStk, hlast24, rfl, rfl, rfl⟩
      have t4 := step1_fromAltStack { mkS 5 (pk :: accStk) (.loop 0 false :: ctrl) with altStack := concatBytes pre :: altOut }
        (concatBytes pre) altOut rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t5 := step1_size (mkS 6 (concatBytes pre :: pk :: accStk) (.loop 0 false :: ctrl))
        (concatBytes pre) (pk :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t6 := step1_not (mkS 7 (encodeScriptNum (Int.ofNat (concatBytes pre).size) :: concatBytes pre :: pk :: accStk) (.loop 0 false :: ctrl))
        (Int.ofNat (concatBytes pre).size) (concatBytes pre :: pk :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small _ (by omega)) rfl
      rw [encodeNotNat_eq_encodeBool] at t6
      have htbFalse : toBool (encodeBool ((concatBytes pre).size == 0)) = false := by
        rw [hpreSz]; have : (24 * (m + 1) == 0) = false := by simp [BEq.beq]
        rw [this]; rfl
      have t7 := runsTo_until_continue (mkS 8 (encodeBool ((concatBytes pre).size == 0) :: concatBytes pre :: pk :: accStk) (.loop 0 false :: ctrl))
        0 ctrl (encodeBool ((concatBytes pre).size == 0)) (concatBytes pre :: pk :: accStk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl htbFalse
      have hstep := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4) t5) t6) t7
      have hrec := ih pre (pk :: accStk) hpreLen hpre24 (by omega)
      have htot := runsTo_trans hstep hrec
      have hmapEq : pre.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ pk :: accStk =
          xs.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ accStk := by
        rw [hdl]
        simp [List.map_append, pk, List.append_assoc]
      dsimp only [bs] at htot
      simp only [List.cons_append] at htot ⊢
      rw [← hcatEq, hmapEq, show 1 + (1 + 5) + 1 + (1 + 22) + 1 + 1 + 1 + 1 + 35 * (m + 1) = 35 * (m + 1 + 1) by omega] at htot
      exact htot
  obtain ⟨m, hm⟩ : ∃ m, chunks.length = m + 1 := by
    cases h : chunks.length with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero h) hne
    | succ m => exact ⟨m, rfl⟩
  have hbody := hloop m chunks rest hm h24 hle
  have hdrop := step1_drop (mkS 9 (ByteArray.empty :: chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) ctrl)
    ByteArray.empty (chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans hbeg hbody) hdrop
  rw [← hm, show 1 + 35 * chunks.length + 1 = 2 + 35 * chunks.length by omega] at htot
  exact htot

def v2FnOps_48 : Array Opcode :=
  #[.opSmallInt 14, .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 8]
theorem decode_v2FnBody_48 : decodeBytecode v2FnBody_48 = some v2FnOps_48 :=
  decode_of_list_eq v2FnBody_48 v2FnOps_48 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_48 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x30]) = some v2FnBody_48 := rfl

/-- **Certified `v2FnBody_48` (`SPLIT192_PK24_LOOP`, 7 B):** extracts first 192B (= 8 × 24B `EF3`) via `14`,
    packs all 8 chunks into `pack17` lanes via `42` (`PK24_TAIL_LOOP`), and pushes `8`! -/
theorem cert_v2_fn48_SPLIT192_PK24_LOOP :
    FnSpec v2FnOps_48 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 290 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (chunks : List ByteArray) (tailB : ByteArray) (rest : List ByteArray),
        chunks.length = 8 ∧ (∀ b ∈ chunks, b.size = 24) ∧
        sin = (concatBytes chunks ++ tailB) :: rest ∧
        sout = encodeScriptNum (Int.ofNat 8) :: chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, chunks, tailB, rest, hlen, h24, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hpreSz : (concatBytes chunks).size = 192 := by rw [concatBytes_size_24 chunks h24, hlen]
  have htotSz : 192 ≤ (concatBytes chunks ++ tailB).size := by
    change 192 ≤ (concatBytes chunks ++ tailB).data.size; rw [ba_data_append, Array.size_append]; change 192 ≤ (concatBytes chunks).size + tailB.size; omega
  have hexL : (concatBytes chunks ++ tailB).extract 0 192 = concatBytes chunks := by
    rw [← hpreSz]; exact ba_extract_append_left (concatBytes chunks) tailB
  have hne : chunks ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  let s0 : VmState := { ops := v2FnOps_48, ip := 0, codeSep := cs, stack := (concatBytes chunks ++ tailB) :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 14 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn14_SPLIT_192
    { s0 with stack := encodeScriptNum 14 :: (concatBytes chunks ++ tailB) :: rest, ip := 1 }
    (encodeScriptNum 14) v2FnBody_14 ((concatBytes chunks ++ tailB) :: rest)
    ((concatBytes chunks ++ tailB).extract 192 (concatBytes chunks ++ tailB).size :: concatBytes chunks :: rest) altOut fnOut 2
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_14) decode_v2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, concatBytes chunks ++ tailB, rest, htotSz, rfl, by rw [hexL]⟩
  have h2 := step1_drop { s0 with stack := (concatBytes chunks ++ tailB).extract 192 (concatBytes chunks ++ tailB).size :: concatBytes chunks :: rest, ip := 2 }
    _ (concatBytes chunks :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_push { s0 with stack := concatBytes chunks :: rest, ip := 3 } (.direct 1) (ByteArray.mk #[0x2a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_v2_fn42_PK24_TAIL_LOOP
    { s0 with stack := ByteArray.mk #[0x2a] :: concatBytes chunks :: rest, ip := 4 }
    (ByteArray.mk #[0x2a]) v2FnBody_42 (concatBytes chunks :: rest)
    (chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) altOut fnOut (2 + 35 * chunks.length)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_42) decode_v2FnBody_42
    ⟨hcfg, htbl, rfl, rfl, chunks, rest, hne, h24, by omega, rfl, rfl, rfl⟩
  have h5 := step1_smallInt { s0 with stack := chunks.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest, ip := 5 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  rw [hlen] at htot; exact htot

def v2FnOps_32 : Array Opcode :=
  #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
    .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap,
    .push (.direct 9) v2Zeros9, .opCat, .opSwap, .opCat, .opSwap,
    .push (.direct 9) v2Zeros9, .opCat, .opSwap, .opCat, .opBin2Num,
    .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
theorem decode_v2FnBody_32 : decodeBytecode v2FnBody_32 = some v2FnOps_32 :=
  decode_of_list_eq v2FnBody_32 v2FnOps_32 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_32 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x20]) = some v2FnBody_32 := rfl

/-- **Certified `v2FnBody_32` (`PK24_HEAD_LOOP`, 46 B):** `OP_BEGIN .. OP_UNTIL` loop induction!
    Pops every 24-byte `EF3` chunk from the head of `concatBytes chunks` (`chunks ≠ []`, total `≤ 10000 B`)
    and packs each into `pack17 (decodeEF3_24 b)`, leaving
    `chunks.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest` on the stack! -/
theorem cert_v2_fn32_PK24_HEAD_LOOP :
    FnSpec v2FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (chunks : List ByteArray) (rest : List ByteArray),
        chunks ≠ [] ∧ (∀ b ∈ chunks, b.size = 24) ∧ 24 * chunks.length ≤ 10000 ∧
        cost = 2 + 24 * chunks.length ∧
        sin = concatBytes chunks :: rest ∧
        sout = chunks.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, halt, hfn, chunks, rest, hne, h24, hle, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  let mkS : Nat → List ByteArray → List ByteArray → List ControlEntry → VmState := fun ip stk aStk ct =>
    { ops := v2FnOps_32, ip := ip, codeSep := cs, stack := stk, altStack := aStk,
      controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hbeg := runsTo_begin (mkS 0 (concatBytes chunks :: rest) altOut ctrl) rfl hact (by dsimp [mkS]; decide) rfl
  -- Single-iteration body lemma (ip 1 -> ip 24 before OP_UNTIL)
  have hiter : ∀ (hd : ByteArray) (tl : List ByteArray) (accStk : List ByteArray),
      hd.size = 24 → (∀ b ∈ tl, b.size = 24) → 24 * (tl.length + 1) ≤ 10000 →
      RunsTo 23
        (mkS 1 (concatBytes (hd :: tl) :: accStk) altOut (.loop 0 false :: ctrl))
        (mkS 24 (encodeBool ((concatBytes tl).size == 0) :: concatBytes tl :: encodeScriptNum (pack17 (decodeEF3_24 hd)) :: accStk) altOut (.loop 0 false :: ctrl)) := by
    intro hd tl accStk hhd htl24 htle
    let rem := concatBytes tl
    have hremSz : rem.size = 24 * tl.length := concatBytes_size_24 tl htl24
    have hcatSz : 24 ≤ (hd ++ rem).size := by
      change 24 ≤ (hd ++ rem).data.size; rw [ba_data_append, Array.size_append]; change 24 ≤ hd.size + rem.size; omega
    have hexL : (hd ++ rem).extract 0 24 = hd := by rw [← hhd]; exact ba_extract_append_left hd rem
    have hexR : (hd ++ rem).extract 24 (hd ++ rem).size = rem := by rw [← hhd]; exact ba_extract_append_right hd rem
    let b0 := hd.extract 0 8; let b1 := hd.extract 8 16; let b2 := hd.extract 16 24
    have hrem16 : (hd.extract 8 24).size = 16 := by rw [ba_size_extract hd 8 24 (by decide), hhd]; decide
    have hb1Eq : (hd.extract 8 24).extract 0 8 = b1 := ba_extract_extract hd 8 24 0 8 (by decide) (by decide)
    have hb2Eq : (hd.extract 8 24).extract 8 16 = b2 := ba_extract_extract hd 8 24 8 8 (by decide) (by decide)
    have hb0Sz : b0.size = 8 := by rw [ba_size_extract hd 0 8 (by decide), hhd]; decide
    have hb1Sz : b1.size = 8 := by rw [ba_size_extract hd 8 16 (by decide), hhd]; decide
    have hb2Sz : b2.size = 8 := by rw [ba_size_extract hd 16 24 (by decide), hhd]; decide
    have ⟨hpkEq, hpkLen, hpkFit⟩ := v2_decode_pk24_to_17_right b0 b1 b2 hb0Sz hb1Sz hb2Sz
    let z2 := b2 ++ ByteArray.mk #[0x00]
    let b1p := b1 ++ v2Zeros9
    let z12 := b1p ++ z2
    let b0p := b0 ++ v2Zeros9
    let packedL := b0p ++ z12
    have hassoc : packedL = b0 ++ (v2Zeros9 ++ (b1 ++ (v2Zeros9 ++ (b2 ++ ByteArray.mk #[0x00])))) := by
      apply ba_ext; simp [packedL, b0p, z12, b1p, z2, ba_data_append, Array.append_assoc]
    have hs_z2 : z2.size = 9 := by change z2.data.size = 9; rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
    have hs_b1p : b1p.size = 17 := by change b1p.data.size = 17; rw [ba_data_append, Array.size_append]; change b1.size + 9 = 17; omega
    have hs_z12 : z12.size = 26 := by change z12.data.size = 26; rw [ba_data_append, Array.size_append]; change b1p.size + z2.size = 26; omega
    have hs_b0p : b0p.size = 17 := by change b0p.data.size = 17; rw [ba_data_append, Array.size_append]; change b0.size + 9 = 17; omega
    have hs_pk : packedL.size = 43 := by rw [hassoc]; exact hpkLen
    have hdecEq : decodeScriptNum packedL = pack17 (decodeEF3_24 hd) := by
      rw [hassoc]; dsimp only [decodeEF3_24]; exact hpkEq
    have hdecFit : FitsNum (decodeScriptNum packedL) := by rw [hdecEq]; exact hpkFit
    let a1 := rem :: altOut
    let ct := ControlEntry.loop 0 false :: ctrl
    have s0 := step1_push (mkS 1 ((hd ++ rem) :: accStk) altOut ct) (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_24] at s0
    have s1 := step1_split (mkS 2 (encodeScriptNum (Int.ofNat 24) :: (hd ++ rem) :: accStk) altOut ct) 24 (hd ++ rem) accStk rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 24 (by decide)) rfl hcatSz
    rw [hexL, hexR] at s1
    have s2 := step1_toAltStack (mkS 3 (rem :: hd :: accStk) altOut ct) rem (hd :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s3 := step1_smallInt (mkS 4 (hd :: accStk) a1 ct) 8 rfl hactL (by dsimp [mkS]; decide) rfl
    have s4 := step1_split (mkS 5 (encodeScriptNum 8 :: hd :: accStk) a1 ct) 8 hd accStk rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 8 (by decide)) rfl (by omega)
    rw [hhd] at s4
    have s5 := step1_smallInt (mkS 6 (hd.extract 8 24 :: b0 :: accStk) a1 ct) 8 rfl hactL (by dsimp [mkS]; decide) rfl
    have s6 := step1_split (mkS 7 (encodeScriptNum 8 :: hd.extract 8 24 :: b0 :: accStk) a1 ct) 8 (hd.extract 8 24) (b0 :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 8 (by decide)) rfl (by omega)
    rw [hrem16, hb1Eq, hb2Eq] at s6
    have s7 := step1_push (mkS 8 (b2 :: b1 :: b0 :: accStk) a1 ct) (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
    have s8 := step1_cat (mkS 9 (ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: accStk) a1 ct) b2 (ByteArray.mk #[0x00]) (b1 :: b0 :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change z2.size ≤ 10000; omega)
    have s9 := step1_swap (mkS 10 (z2 :: b1 :: b0 :: accStk) a1 ct) z2 b1 (b0 :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s10 := step1_push (mkS 11 (b1 :: z2 :: b0 :: accStk) a1 ct) (.direct 9) v2Zeros9 rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
    have s11 := step1_cat (mkS 12 (v2Zeros9 :: b1 :: z2 :: b0 :: accStk) a1 ct) b1 v2Zeros9 (z2 :: b0 :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change b1p.size ≤ 10000; omega)
    have s12 := step1_swap (mkS 13 (b1p :: z2 :: b0 :: accStk) a1 ct) b1p z2 (b0 :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s13 := step1_cat (mkS 14 (z2 :: b1p :: b0 :: accStk) a1 ct) b1p z2 (b0 :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change z12.size ≤ 10000; omega)
    have s14 := step1_swap (mkS 15 (z12 :: b0 :: accStk) a1 ct) z12 b0 accStk rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s15 := step1_push (mkS 16 (b0 :: z12 :: accStk) a1 ct) (.direct 9) v2Zeros9 rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
    have s16 := step1_cat (mkS 17 (v2Zeros9 :: b0 :: z12 :: accStk) a1 ct) b0 v2Zeros9 (z12 :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change b0p.size ≤ 10000; omega)
    have s17 := step1_swap (mkS 18 (b0p :: z12 :: accStk) a1 ct) b0p z12 accStk rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s18 := step1_cat (mkS 19 (z12 :: b0p :: accStk) a1 ct) b0p z12 accStk rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change packedL.size ≤ 10000; omega)
    have s19 := step1_bin2num (mkS 20 (packedL :: accStk) a1 ct) packedL accStk rfl hcfg hactL (by dsimp [mkS]; decide) rfl rfl (by change packedL.size ≤ 10000; omega) hdecFit
    rw [hdecEq] at s19
    let pk := encodeScriptNum (pack17 (decodeEF3_24 hd))
    have s20 := step1_fromAltStack (mkS 21 (pk :: accStk) a1 ct) rem altOut rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s21 := step1_size (mkS 22 (rem :: pk :: accStk) altOut ct) rem (pk :: accStk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
    have s22 := step1_not (mkS 23 (encodeScriptNum (Int.ofNat rem.size) :: rem :: pk :: accStk) altOut ct) (Int.ofNat rem.size) (rem :: pk :: accStk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small _ (by omega)) rfl
    rw [encodeNotNat_eq_encodeBool] at s22
    have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7
    have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s8 s9) s10) s11) s12) s13) s14) s15
    have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s16 s17) s18) s19) s20) s21) s22
    exact runsTo_trans (runsTo_trans g0 g1) g2
  have hloop : ∀ (xs : List ByteArray) (accStk : List ByteArray),
      xs ≠ [] → (∀ b ∈ xs, b.size = 24) → 24 * xs.length ≤ 10000 →
      RunsTo (24 * xs.length)
        (mkS 1 (concatBytes xs :: accStk) altOut (.loop 0 false :: ctrl))
        (mkS 25 (ByteArray.empty :: xs.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ accStk) altOut ctrl) := by
    intro xs
    induction xs with
    | nil => intro _ hne; exact absurd rfl hne
    | cons hd tl ih =>
      intro accStk _ h24' hle'
      have hhd := h24' hd (List.Mem.head _)
      have htl24 : ∀ b ∈ tl, b.size = 24 := fun b hb => h24' b (List.Mem.tail _ hb)
      have hbody := hiter hd tl accStk hhd htl24 (by simp only [List.length_cons] at hle'; omega)
      let pk := encodeScriptNum (pack17 (decodeEF3_24 hd))
      cases tl with
      | nil =>
        have huntil := runsTo_until_exit
          (mkS 24 (encodeBool ((concatBytes []).size == 0) :: concatBytes [] :: pk :: accStk) altOut (.loop 0 false :: ctrl))
          0 ctrl (encodeBool ((concatBytes []).size == 0)) (ByteArray.empty :: pk :: accStk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl (by decide)
        have hres := runsTo_trans hbody huntil
        exact hres
      | cons hd2 tl2 =>
        have hremSz : (concatBytes (hd2 :: tl2)).size = 24 * (tl2.length + 1) := concatBytes_size_24 (hd2 :: tl2) htl24
        have htbFalse : toBool (encodeBool ((concatBytes (hd2 :: tl2)).size == 0)) = false := by
          rw [hremSz]; have : (24 * (tl2.length + 1) == 0) = false := by simp [BEq.beq]
          rw [this]; rfl
        have huntil := runsTo_until_continue
          (mkS 24 (encodeBool ((concatBytes (hd2 :: tl2)).size == 0) :: concatBytes (hd2 :: tl2) :: pk :: accStk) altOut (.loop 0 false :: ctrl))
          0 ctrl (encodeBool ((concatBytes (hd2 :: tl2)).size == 0)) (concatBytes (hd2 :: tl2) :: pk :: accStk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl htbFalse
        have hrec := ih (pk :: accStk) (List.cons_ne_nil _ _) htl24 (by simp only [List.length_cons] at hle' ⊢; omega)
        have htot := runsTo_trans (runsTo_trans hbody huntil) hrec
        have hrev : (hd2 :: tl2).reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ pk :: accStk =
            (hd :: hd2 :: tl2).reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ accStk := by
          simp [List.reverse_cons, List.map_append, pk, List.append_assoc]
        simp only [List.cons_append] at htot ⊢
        rw [hrev, show 23 + 1 + 24 * (hd2 :: tl2).length = 24 * (hd :: hd2 :: tl2).length by simp only [List.length_cons]; omega] at htot
        exact htot
  have hmain := hloop chunks rest hne h24 hle
  have hdrop := step1_drop (mkS 25 (ByteArray.empty :: chunks.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) altOut ctrl)
    ByteArray.empty _ rfl hact (by dsimp [mkS]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans hbeg hmain) hdrop
  rw [show 1 + 24 * chunks.length + 1 = 2 + 24 * chunks.length by omega] at htot
  exact htot

/-! ## Section 3: Horner Polynomial Evaluation Loop (`13`) & Composed Evaluators (`59`, `68`, `81`, `84`) -/

/-- Packed 17B-stride integer predicate: non-negative 3-slot `x0 + 256^17 * (x1 + 256^17 * x2)` with each slot `< 2^135`. -/
def IsPack17 (v : Int) : Prop :=
  ∃ (x0 x1 x2 : Nat), x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
    v = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))

/-- Unpack the 3 mod-`P` coordinates of a packed 17B-stride integer. -/
noncomputable def unpack17EF3 (v : Int) : EF3 :=
  { c0 := (v % Int.ofNat (256 ^ 17)) % P
    c1 := ((v / Int.ofNat (256 ^ 17)) % Int.ofNat (256 ^ 17)) % P
    c2 := (v / Int.ofNat (256 ^ 34)) % P }

theorem unpack17EF3_of_slots (x0 x1 x2 : Nat)
    (h0 : x0 < 128 * 256 ^ 16) (h1 : x1 < 128 * 256 ^ 16) (_h2 : x2 < 128 * 256 ^ 16) :
    unpack17EF3 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
      { c0 := Int.ofNat x0 % P, c1 := Int.ofNat x1 % P, c2 := Int.ofNat x2 % P } := by
  unfold unpack17EF3
  simp only [Int.ofNat_eq_natCast]
  have hb1 : (0 : Int) < (256 ^ 17 : Nat) := by decide
  have hx0 : (x0 : Int) < (256 ^ 17 : Nat) := by
    have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    exact Int.ofNat_lt.mpr (by omega)
  have hx1 : (x1 : Int) < (256 ^ 17 : Nat) := by
    have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    exact Int.ofNat_lt.mpr (by omega)
  have hB1 : ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) : Nat) : Int) =
      (x0 : Int) + ((256 ^ 17 : Nat) : Int) * ((x1 + 256 ^ 17 * x2 : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
  have hB2 : ((x1 + 256 ^ 17 * x2 : Nat) : Int) = (x1 : Int) + ((256 ^ 17 : Nat) : Int) * (x2 : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul]
  have hmod0 : ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) : Nat) : Int) % ((256 ^ 17 : Nat) : Int) = (x0 : Int) := by
    rw [hB1, Int.mul_comm ((256 ^ 17 : Nat) : Int), Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hx0]
  have hdiv1 : ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) : Nat) : Int) / ((256 ^ 17 : Nat) : Int) = ((x1 + 256 ^ 17 * x2 : Nat) : Int) := by
    rw [hB1, Int.mul_comm ((256 ^ 17 : Nat) : Int), Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hx0, Int.zero_add]
  have hmod1 : ((x1 + 256 ^ 17 * x2 : Nat) : Int) % ((256 ^ 17 : Nat) : Int) = (x1 : Int) := by
    rw [hB2, Int.mul_comm ((256 ^ 17 : Nat) : Int), Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hx1]
  have hdiv2 : ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) : Nat) : Int) / ((256 ^ 34 : Nat) : Int) = (x2 : Int) := by
    have hpow : (256 ^ 34 : Nat) = 256 ^ 17 * 256 ^ 17 := by decide
    have hB3 : ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) : Nat) : Int) =
        ((x0 + 256 ^ 17 * x1 : Nat) : Int) + (x2 : Int) * ((256 ^ 34 : Nat) : Int) := by
      have : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) = (x0 + 256 ^ 17 * x1) + x2 * 256 ^ 34 := by
        rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (256 ^ 17 * 256 ^ 17) x2]
      rw [this]; simp only [Int.natCast_add, Int.natCast_mul]
    have hlt34 : ((x0 + 256 ^ 17 * x1 : Nat) : Int) < ((256 ^ 34 : Nat) : Int) := by
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have h34 : 256 ^ 17 * 256 ^ 17 = 256 ^ 34 := by decide
      have hle1 : 256 ^ 17 * (x1 + 1) ≤ 256 ^ 17 * 256 ^ 17 := Nat.mul_le_mul_left _ (by omega)
      have hmul1 : 256 ^ 17 * (x1 + 1) = 256 ^ 17 * x1 + 256 ^ 17 := Nat.mul_succ _ _
      exact Int.ofNat_lt.mpr (by omega)
    rw [hB3, Int.add_mul_ediv_right _ _ (by decide), Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hlt34, Int.zero_add]
  rw [hmod0, hdiv1, hmod1, hdiv2]

private theorem v2_fitsNum_mulCol17Pk (a : EF3) (x0 x1 x2 : Nat) (ha : a.canonical) :
    FitsNum (mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩) := by
  have hpk : ∀ u : EF3, u.canonical → 0 ≤ pack17 u ∧ pack17 u < Int.ofNat (256 ^ 45) := fun u hu => by
    unfold pack17
    have hB1 : B136 = Int.ofNat (256 ^ 17) := rfl
    have hB2 : B272 = Int.ofNat (256 ^ 34) := rfl
    have hP1 : P * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 45) / 3 := by decide
    have hP2 : P * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 45) / 3 := by decide
    have hP0 : P < Int.ofNat (256 ^ 45) / 3 := by decide
    have n1 : 0 ≤ u.c1 * Int.ofNat (256 ^ 17) := Int.mul_nonneg hu.2.1.1 (by decide)
    have n2 : 0 ≤ u.c2 * Int.ofNat (256 ^ 34) := Int.mul_nonneg hu.2.2.1 (by decide)
    have u1 : u.c1 * Int.ofNat (256 ^ 17) < P * Int.ofNat (256 ^ 17) := Int.mul_lt_mul_of_pos_right hu.2.1.2 (by decide)
    have u2 : u.c2 * Int.ofNat (256 ^ 34) < P * Int.ofNat (256 ^ 34) := Int.mul_lt_mul_of_pos_right hu.2.2.2 (by decide)
    have h0l := hu.1.1; have h0 := hu.1.2
    rw [hB1, hB2]; exact ⟨by omega, by omega⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hR0 := hpk a ha
  have hR1 := hpk ⟨(7 * a.c2) % P, a.c0, a.c1⟩ ⟨hw2, ha.1, ha.2.1⟩
  have hR2 := hpk ⟨(7 * a.c1) % P, (7 * a.c2) % P, a.c0⟩ ⟨hw1, hw2, ha.1⟩
  have h0 : 0 ≤ Int.ofNat x0 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have h1 : 0 ≤ Int.ofNat x1 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have h2 : 0 ≤ Int.ofNat x2 % P := Int.emod_nonneg _ pGoldilocks_ne_zero
  have u0 : Int.ofNat x0 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have u1 : Int.ofNat x1 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  have u2 : Int.ofNat x2 % P < P := Int.emod_lt_of_pos _ pGoldilocks_pos
  refine fitsNum_of_nonneg_lt (bound := 3 * P * Int.ofNat (256 ^ 45)) ?_ ?_ (by decide)
  · unfold mulCol17Pk colsk; dsimp only [pack17] at hR0 hR1 hR2 ⊢
    have := Int.mul_nonneg h0 hR0.1; have := Int.mul_nonneg h1 hR1.1; have := Int.mul_nonneg h2 hR2.1; omega
  · unfold mulCol17Pk colsk; dsimp only [pack17] at hR0 hR1 hR2 ⊢
    have m0 : (Int.ofNat x0 % P) * (a.c0 + a.c1 * B136 + a.c2 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u0) hR0.1) (Int.mul_lt_mul_of_pos_left hR0.2 pGoldilocks_pos)
    have m1 : (Int.ofNat x1 % P) * ((7 * a.c2) % P + a.c0 * B136 + a.c1 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u1) hR1.1) (Int.mul_lt_mul_of_pos_left hR1.2 pGoldilocks_pos)
    have m2 : (Int.ofNat x2 % P) * ((7 * a.c1) % P + (7 * a.c2) % P * B136 + a.c0 * B272) < P * Int.ofNat (256 ^ 45) :=
      Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u2) hR2.1) (Int.mul_lt_mul_of_pos_left hR2.2 pGoldilocks_pos)
    have hmul3 : 3 * P * Int.ofNat (256 ^ 45) = P * Int.ofNat (256 ^ 45) + P * Int.ofNat (256 ^ 45) + P * Int.ofNat (256 ^ 45) := by
      have : (3 * P : Int) = P + P + P := by omega
      rw [this, Int.add_mul, Int.add_mul]
    omega

private theorem v2_eqFactor_canonical (a b : EF3) : (EF3.eqFactor a b).canonical := by
  unfold EF3.eqFactor
  refine ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem fitsNum_of_isPack17 {v : Int} (hv : IsPack17 v) : FitsNum v := by
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, hyEq⟩
  rw [hyEq]
  refine fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 52)) (Int.natCast_nonneg _) ?_ (by decide)
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have h52 : 256 ^ 17 * (256 ^ 17 * 256 ^ 17) < 256 ^ 52 := by decide
  have hm2 : 256 ^ 17 * (y2 + 1) ≤ 256 ^ 17 * 256 ^ 17 := Nat.mul_le_mul_left _ (by omega)
  have hs2 : 256 ^ 17 * (y2 + 1) = 256 ^ 17 * y2 + 256 ^ 17 := Nat.mul_succ _ _
  have hm1 : 256 ^ 17 * (y1 + 256 ^ 17 * y2 + 1) ≤ 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := Nat.mul_le_mul_left _ (by omega)
  have hs1 : 256 ^ 17 * (y1 + 256 ^ 17 * y2 + 1) = 256 ^ 17 * (y1 + 256 ^ 17 * y2) + 256 ^ 17 := Nat.mul_succ _ _
  exact Int.ofNat_lt.mpr (by omega)

/-- Exact packed Horner recurrence: starting from accumulator `acc` and coefficients `cs`,
    each step updates `acc' := mulCol17Pk (colsk a) (unpack17EF3 acc) + c`. -/
noncomputable def hornerPack17 (a : EF3) : Int → List Int → Int
  | acc, [] => acc
  | acc, c :: cs => hornerPack17 a (mulCol17Pk (colsk a) (unpack17EF3 acc) + c) cs

/-- Predicate ensuring every intermediate Horner accumulator stays a valid 3-slot `IsPack17` integer. -/
def HornerValid (a : EF3) : Int → List Int → Prop
  | acc, [] => IsPack17 acc
  | acc, c :: cs => IsPack17 acc ∧ FitsNum c ∧ HornerValid a (mulCol17Pk (colsk a) (unpack17EF3 acc) + c) cs

def v2FnOps_13 : Array Opcode :=
  #[.opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 4, .opRoll,
    .opBegin, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick,
    .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke,
    .opSmallInt 5, .opRoll, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opRot, .opSwap,
    .opUntil, .opNip, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opSmallInt 4, .opInvoke]
theorem decode_v2FnBody_13 : decodeBytecode v2FnBody_13 = some v2FnOps_13 :=
  decode_of_list_eq v2FnBody_13 v2FnOps_13 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_13 : fnLookup whirD13v2_fnTable (encodeScriptNum 13) = some v2FnBody_13 := by
  rw [show encodeScriptNum 13 = ByteArray.mk #[0x0d] from encodeScriptNum_of_pos_bytes 13 [0x0d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- **Certified `v2FnBody_13` (`ACCUM_COL17_LOOP`, 34 B):** `OP_BEGIN .. OP_UNTIL` Horner polynomial
    evaluator in `F_{p³}` over `n = cs.length + 1 ≥ 2` packed 17B-stride coefficients (`c0 :: cs`)
    at evaluation point `a` (given as `colsk a`), reducing the final packed accumulator via `4` (`UNPK_SK`)! -/
theorem cert_v2_fn13_ACCUM_COL17_LOOP :
    FnSpec v2FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (c0 : Int) (cs : List Int) (rest : List ByteArray),
        a.canonical ∧ cs ≠ [] ∧ cs.length ≤ 1000 ∧
        HornerValid a c0 cs ∧
        let n := cs.length + 1
        let (r0, r1, r2) := colsk a
        let res := unpack17EF3 (hornerPack17 a c0 cs)
        cost = 32 + 47 * cs.length ∧
        sin = encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 ::
              encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 ::
              (cs.map encodeScriptNum ++ rest) ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, a, c0, cs, rest, ha, hne, hlen, hval, hcost, hsin, hsout⟩ cs0 ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hactL : executionIsActive (.loop 5 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk19 := v2FnLookup_of_hasTable htbl v2FnLookup_19
  have hlk4 := v2FnLookup_of_hasTable htbl v2FnLookup_4
  let r0 := (colsk a).1; let r1 := (colsk a).2.1; let r2 := (colsk a).2.2
  let mkS : Nat → List ByteArray → List ByteArray → List ControlEntry → VmState := fun ip stk aStk ct =>
    { ops := v2FnOps_13, ip := ip, codeSep := cs0, stack := stk, altStack := aStk,
      controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let n := cs.length + 1
  have hn1 : Int.ofNat n - 1 = Int.ofNat cs.length := by simp only [n, Int.ofNat_eq_natCast]; omega
  -- Prefix (ip 0..5): 3 ROLL 1SUB 4 ROLL BEGIN
  let stk0 := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 ::
              encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)
  have p0 := step1_smallInt (mkS 0 stk0 altOut ctrl) 3 rfl hact (by dsimp [mkS]; decide) rfl
  have p1 := step1_roll (mkS 1 (encodeScriptNum 3 :: stk0) altOut ctrl) 3 (encodeScriptNum (Int.ofNat n)) stk0
    (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest))
    rfl hcfg hact (by dsimp [mkS]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have p2 := step1_1sub (mkS 2 (encodeScriptNum (Int.ofNat n) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)) altOut ctrl)
    (Int.ofNat n) _ rfl hcfg hact (by dsimp [mkS]; decide) rfl (fitsNum_small n (by omega)) (by rw [hn1]; exact fitsNum_small cs.length (by omega)) rfl
  rw [hn1] at p2
  have p3 := step1_smallInt (mkS 3 (encodeScriptNum (Int.ofNat cs.length) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)) altOut ctrl) 4 rfl hact (by dsimp [mkS]; decide) rfl
  have p4 := step1_roll (mkS 4 (encodeScriptNum 4 :: encodeScriptNum (Int.ofNat cs.length) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)) altOut ctrl)
    4 (encodeScriptNum c0) _
    (encodeScriptNum (Int.ofNat cs.length) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: (cs.map encodeScriptNum ++ rest))
    rfl hcfg hact (by dsimp [mkS]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have p5 := runsTo_begin (mkS 5 (encodeScriptNum c0 :: encodeScriptNum (Int.ofNat cs.length) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: (cs.map encodeScriptNum ++ rest)) altOut ctrl) rfl hact (by dsimp [mkS]; decide) rfl
  -- Loop induction on `xs : List Int` (non-empty)
  have hloop : ∀ (xs : List Int) (acc : Int),
      xs ≠ [] → xs.length ≤ 1000 → HornerValid a acc xs →
      RunsTo (47 * xs.length)
        (mkS 6 (encodeScriptNum acc :: encodeScriptNum (Int.ofNat xs.length) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: (xs.map encodeScriptNum ++ rest)) altOut (.loop 5 false :: ctrl))
        (mkS 26 (encodeScriptNum (hornerPack17 a acc xs) :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) altOut ctrl) := by
    intro xs
    induction xs with
    | nil => intro _ hne'; exact absurd rfl hne'
    | cons c tl ih =>
      intro acc _ hxsle ⟨⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩, hfc, hvalNext⟩
      have huEq : unpack17EF3 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
        rw [haccEq]; exact unpack17EF3_of_slots x0 x1 x2 hx0 hx1 hx2
      let prod := mulCol17Pk (colsk a) (unpack17EF3 acc)
      let acc' := prod + c
      have hfProd : FitsNum prod := by
        rw [show prod = mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ by simp [prod, huEq]]
        exact v2_fitsNum_mulCol17Pk a x0 x1 x2 ha
      have hacc'Pack : IsPack17 acc' := by
        cases tl with
        | nil => exact hvalNext
        | cons _ _ => exact hvalNext.1
      have hfAcc' : FitsNum acc' := fitsNum_of_isPack17 hacc'Pack
      let tailS := tl.map encodeScriptNum ++ rest
      let cnt := tl.length + 1
      have hcntSub : Int.ofNat cnt - 1 = Int.ofNat tl.length := by simp only [cnt, Int.ofNat_eq_natCast]; omega
      let ct := ControlEntry.loop 5 false :: ctrl
      let b0 := encodeScriptNum acc :: encodeScriptNum (Int.ofNat cnt) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c :: tailS
      have t0 := step1_smallInt (mkS 6 b0 altOut ct) 4 rfl hactL (by dsimp [mkS]; decide) rfl
      have t1 := step1_pick (mkS 7 (encodeScriptNum 4 :: b0) altOut ct) 4 (encodeScriptNum r0) b0 rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
      have t2 := step1_smallInt (mkS 8 (encodeScriptNum r0 :: b0) altOut ct) 4 rfl hactL (by dsimp [mkS]; decide) rfl
      have t3 := step1_pick (mkS 9 (encodeScriptNum 4 :: encodeScriptNum r0 :: b0) altOut ct) 4 (encodeScriptNum r1) (encodeScriptNum r0 :: b0) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
      have t4 := step1_smallInt (mkS 10 (encodeScriptNum r1 :: encodeScriptNum r0 :: b0) altOut ct) 4 rfl hactL (by dsimp [mkS]; decide) rfl
      have t5 := step1_pick (mkS 11 (encodeScriptNum 4 :: encodeScriptNum r1 :: encodeScriptNum r0 :: b0) altOut ct) 4 (encodeScriptNum r2) (encodeScriptNum r1 :: encodeScriptNum r0 :: b0) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
      have t6 := step1_smallInt (mkS 12 (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: b0) altOut ct) 3 rfl hactL (by dsimp [mkS]; decide) rfl
      have t7 := step1_roll (mkS 13 (encodeScriptNum 3 :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: b0) altOut ct) 3 (encodeScriptNum acc)
        (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: b0)
        (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat cnt) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c :: tailS)
        rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
      let midS := encodeScriptNum (Int.ofNat cnt) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum c :: tailS
      have t8 := step1_push (mkS 14 (encodeScriptNum acc :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: midS) altOut ct)
        (.direct 1) (ByteArray.mk #[0x13]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t9 := invoke_spec_fn cert_v2_fn19_MUL_COL17_PK
        (mkS 15 (ByteArray.mk #[0x13] :: encodeScriptNum acc :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: midS) altOut ct)
        (ByteArray.mk #[0x13]) v2FnBody_19 (encodeScriptNum acc :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: midS)
        (encodeScriptNum prod :: midS) altOut fnOut 27
        rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk19 decode_v2FnBody_19
        ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, midS, ha, hx0, hx1, hx2, by rw [haccEq], by simp [prod, huEq]⟩
      have t10 := step1_smallInt (mkS 16 (encodeScriptNum prod :: midS) altOut ct) 5 rfl hactL (by dsimp [mkS]; decide) rfl
      have t11 := step1_roll (mkS 17 (encodeScriptNum 5 :: encodeScriptNum prod :: midS) altOut ct) 5 (encodeScriptNum c)
        (encodeScriptNum prod :: midS)
        (encodeScriptNum prod :: encodeScriptNum (Int.ofNat cnt) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: tailS)
        rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
      let tailR := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: tailS
      have t12 := step1_add (mkS 18 (encodeScriptNum c :: encodeScriptNum prod :: encodeScriptNum (Int.ofNat cnt) :: tailR) altOut ct)
        prod c (encodeScriptNum (Int.ofNat cnt) :: tailR) rfl hcfg hactL (by dsimp [mkS]; decide) rfl hfProd hfc hfAcc' rfl
      have t13 := step1_swap (mkS 19 (encodeScriptNum acc' :: encodeScriptNum (Int.ofNat cnt) :: tailR) altOut ct)
        (encodeScriptNum acc') (encodeScriptNum (Int.ofNat cnt)) tailR rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t14 := step1_1sub (mkS 20 (encodeScriptNum (Int.ofNat cnt) :: encodeScriptNum acc' :: tailR) altOut ct)
        (Int.ofNat cnt) (encodeScriptNum acc' :: tailR) rfl hcfg hactL (by dsimp [mkS]; decide) rfl
        (fitsNum_small cnt (by simp only [List.length_cons] at hxsle; omega))
        (by rw [hcntSub]; exact fitsNum_small tl.length (by simp only [List.length_cons] at hxsle; omega)) rfl
      rw [hcntSub] at t14
      have t15 := step1_dup (mkS 21 (encodeScriptNum (Int.ofNat tl.length) :: encodeScriptNum acc' :: tailR) altOut ct)
        (encodeScriptNum (Int.ofNat tl.length)) (encodeScriptNum acc' :: tailR) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t16 := step1_not (mkS 22 (encodeScriptNum (Int.ofNat tl.length) :: encodeScriptNum (Int.ofNat tl.length) :: encodeScriptNum acc' :: tailR) altOut ct)
        (Int.ofNat tl.length) (encodeScriptNum (Int.ofNat tl.length) :: encodeScriptNum acc' :: tailR) rfl hcfg hactL (by dsimp [mkS]; decide) rfl
        (fitsNum_small tl.length (by simp only [List.length_cons] at hxsle; omega)) rfl
      rw [encodeNotNat_eq_encodeBool] at t16
      have t17 := step1_rot (mkS 23 (encodeBool (tl.length == 0) :: encodeScriptNum (Int.ofNat tl.length) :: encodeScriptNum acc' :: tailR) altOut ct)
        (encodeBool (tl.length == 0)) (encodeScriptNum (Int.ofNat tl.length)) (encodeScriptNum acc') tailR rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t18 := step1_swap (mkS 24 (encodeScriptNum acc' :: encodeBool (tl.length == 0) :: encodeScriptNum (Int.ofNat tl.length) :: tailR) altOut ct)
        (encodeScriptNum acc') (encodeBool (tl.length == 0)) (encodeScriptNum (Int.ofNat tl.length) :: tailR) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4) t5) t6) t7) t8) t9
      have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t10 t11) t12) t13) t14) t15) t16) t17) t18
      have hbody := runsTo_trans g0 g1
      cases tl with
      | nil =>
        have t19 := runsTo_until_exit (mkS 25 (encodeBool (0 == 0) :: encodeScriptNum acc' :: encodeScriptNum (Int.ofNat 0) :: tailR) altOut ct)
          5 ctrl (encodeBool (0 == 0)) (encodeScriptNum acc' :: encodeScriptNum (Int.ofNat 0) :: tailR) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl (by decide)
        have hres := runsTo_trans hbody t19
        exact hres
      | cons c2 tl2 =>
        have htbF : toBool (encodeBool ((c2 :: tl2).length == 0)) = false := rfl
        have t19 := runsTo_until_continue (mkS 25 (encodeBool ((c2 :: tl2).length == 0) :: encodeScriptNum acc' :: encodeScriptNum (Int.ofNat (c2 :: tl2).length) :: tailR) altOut ct)
          5 ctrl (encodeBool ((c2 :: tl2).length == 0)) (encodeScriptNum acc' :: encodeScriptNum (Int.ofNat (c2 :: tl2).length) :: tailR) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl htbF
        have hrec := ih acc' (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hxsle ⊢; omega) hvalNext
        have htot := runsTo_trans (runsTo_trans hbody t19) hrec
        rw [show 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (1 + 27) + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 + 47 * (c2 :: tl2).length = 47 * (c :: c2 :: tl2).length by simp only [List.length_cons]; omega] at htot
        exact htot
  have hmain := hloop cs c0 hne hlen hval
  -- Epilogue (ip 26..33): NIP TOALT 2DROP DROP FROMALT 4 INVOKE
  have hfinalPack : IsPack17 (hornerPack17 a c0 cs) := by
    have haux : ∀ (xs : List Int) (acc : Int), HornerValid a acc xs → IsPack17 (hornerPack17 a acc xs) := by
      intro xs; induction xs with
      | nil => intro acc hv; exact hv
      | cons c tl ih => intro acc ⟨_, _, hv⟩; exact ih _ hv
    exact haux cs c0 hval
  rcases hfinalPack with ⟨y0, y1, y2, hy0, hy1, hy2, hyEq⟩
  have hresEq : unpack17EF3 (hornerPack17 a c0 cs) = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
    rw [hyEq]; exact unpack17EF3_of_slots y0 y1 y2 hy0 hy1 hy2
  let fAcc := encodeScriptNum (hornerPack17 a c0 cs)
  let res := unpack17EF3 (hornerPack17 a c0 cs)
  have e0 := step1_nip (mkS 26 (fAcc :: encodeScriptNum (Int.ofNat 0) :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) altOut ctrl)
    fAcc (encodeScriptNum (Int.ofNat 0)) (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e1 := step1_toAltStack (mkS 27 (fAcc :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) altOut ctrl)
    fAcc (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e2 := step1_2drop (mkS 28 (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: rest) (fAcc :: altOut) ctrl)
    (encodeScriptNum r2) (encodeScriptNum r1) (encodeScriptNum r0 :: rest) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e3 := step1_drop (mkS 29 (encodeScriptNum r0 :: rest) (fAcc :: altOut) ctrl)
    (encodeScriptNum r0) rest rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e4 := step1_fromAltStack (mkS 30 rest (fAcc :: altOut) ctrl) fAcc altOut rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e5 := step1_smallInt (mkS 31 (fAcc :: rest) altOut ctrl) 4 rfl hact (by dsimp [mkS]; decide) rfl
  have e6 := invoke_spec_fn cert_v2_fn4_UNPK_SK
    (mkS 32 (encodeScriptNum 4 :: fAcc :: rest) altOut ctrl)
    (encodeScriptNum 4) v2FnBody_4 (fAcc :: rest)
    (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) altOut fnOut 19
    rfl hact (by dsimp [mkS]; decide) rfl rfl hlk4 decode_v2FnBody_4
    ⟨hcfg, rfl, rfl, rfl, y0, y1, y2, rest, hy0, hy1, hy2, by simp [fAcc, hyEq], by simp [res, hresEq]⟩
  have hPre := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans p0 p1) p2) p3) p4) p5
  have hEpi := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans e0 e1) e2) e3) e4) e5) e6
  have htot := runsTo_trans (runsTo_trans hPre hmain) hEpi
  rw [show 1 + 1 + 1 + 1 + 1 + 1 + 47 * cs.length + (1 + 1 + 1 + 1 + 1 + 1 + (1 + 19)) = 32 + 47 * cs.length by omega] at htot
  exact htot

def v2FnOps_59 : Array Opcode :=
  #[.opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick,
    .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick,
    .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick,
    .opSmallInt 13, .opInvoke]
theorem decode_v2FnBody_59 : decodeBytecode v2FnBody_59 = some v2FnOps_59 :=
  decode_of_list_eq v2FnBody_59 v2FnOps_59 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_59 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3b]) = some v2FnBody_59 := rfl

/-- **Certified `v2FnBody_59` (`PICK28_3_ACCUM4`, 12 B):** pushes `4`, picks `colsk a` at depth 28 (3×),
    and evaluates the 4-term packed Horner polynomial via `13` (`ACCUM_COL17_LOOP`)! -/
theorem cert_v2_fn59_PICK28_3_ACCUM4 :
    FnSpec v2FnOps_59 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 182 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (c0 c1 c2 c3 : Int) (rest : List ByteArray),
        a.canonical ∧ HornerValid a c0 [c1, c2, c3] ∧
        let (r0, r1, r2) := colsk a
        let base := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 :: rest
        (encodeScriptNum (Int.ofNat 4) :: base)[28]? = some (encodeScriptNum r0) ∧
        (encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base)[28]? = some (encodeScriptNum r1) ∧
        (encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base)[28]? = some (encodeScriptNum r2) ∧
        let res := unpack17EF3 (hornerPack17 a c0 [c1, c2, c3])
        sin = base ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, c0, c1, c2, c3, rest, ha, hval, hp0, hp1, hp2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let r0 := (colsk a).1; let r1 := (colsk a).2.1; let r2 := (colsk a).2.2
  let base := encodeScriptNum c0 :: encodeScriptNum c1 :: encodeScriptNum c2 :: encodeScriptNum c3 :: rest
  let res := unpack17EF3 (hornerPack17 a c0 [c1, c2, c3])
  have h28 : encodeScriptNum (Int.ofNat 28) = ByteArray.mk #[0x1c] :=
    encodeScriptNum_of_pos_bytes 28 [0x1c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let s0 : VmState := { ops := v2FnOps_59, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt s0 4 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat 4) :: base, ip := 1 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h28] at h1
  have h2 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 28) :: encodeScriptNum (Int.ofNat 4) :: base, ip := 2 } 28 (encodeScriptNum r0) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 28 (by decide)) rfl hp0
  have h3 := step1_push { s0 with stack := encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 3 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h28] at h3
  have h4 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 28) :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 4 } 28 (encodeScriptNum r1) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 28 (by decide)) rfl hp1
  have h5 := step1_push { s0 with stack := encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 5 } (.direct 1) (ByteArray.mk #[0x1c]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h28] at h5
  have h6 := step1_pick { s0 with stack := encodeScriptNum (Int.ofNat 28) :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 6 } 28 (encodeScriptNum r2) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 28 (by decide)) rfl hp2
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 7 } 13 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := invoke_spec_fn cert_v2_fn13_ACCUM_COL17_LOOP
    { s0 with stack := encodeScriptNum 13 :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base, ip := 8 }
    (encodeScriptNum 13) v2FnBody_13
    (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 4) :: base)
    (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) altOut fnOut (32 + 47 * 3)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_13) decode_v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, a, c0, [c1, c2, c3], rest, ha, List.cons_ne_nil _ _, by simp, hval, rfl, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8

def v2FnOps_68 : Array Opcode :=
  #[.opToAltStack, .opToAltStack, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke,
    .opSmallInt 8, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opSmallInt 13, .opInvoke]
theorem decode_v2FnBody_68 : decodeBytecode v2FnBody_68 = some v2FnOps_68 :=
  decode_of_list_eq v2FnBody_68 v2FnOps_68 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_68 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x44]) = some v2FnBody_68 := rfl

/-- **Certified `v2FnBody_68` (`ME_AND_ACCUM`, 15 B):** composes `32` (`PK24_HEAD_LOOP`) on 8 × 24B `EF3`
    chunks → `67` (`ME_PK`, Poseidon2 external MDS `M_E`) → `13` (`ACCUM_COL17_LOOP`, 8-term Horner eval)! -/
theorem cert_v2_fn68_ME_AND_ACCUM :
    FnSpec v2FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 794 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (b0 b1 b2 b3 b4 b5 b6 b7 : ByteArray) (rest : List ByteArray),
        a.canonical ∧
        b0.size = 24 ∧ b1.size = 24 ∧ b2.size = 24 ∧ b3.size = 24 ∧
        b4.size = 24 ∧ b5.size = 24 ∧ b6.size = 24 ∧ b7.size = 24 ∧
        let p0 := pack17 (decodeEF3_24 b0); let p1 := pack17 (decodeEF3_24 b1)
        let p2 := pack17 (decodeEF3_24 b2); let p3 := pack17 (decodeEF3_24 b3)
        let p4 := pack17 (decodeEF3_24 b4); let p5 := pack17 (decodeEF3_24 b5)
        let p6 := pack17 (decodeEF3_24 b6); let p7 := pack17 (decodeEF3_24 b7)
        let (y0, y1, y2, y3, y4, y5, y6, y7) := mePacked p0 p1 p2 p3 p4 p5 p6 p7
        HornerValid a y0 [y1, y2, y3, y4, y5, y6, y7] ∧
        let (r0, r1, r2) := colsk a
        let res := unpack17EF3 (hornerPack17 a y0 [y1, y2, y3, y4, y5, y6, y7])
        sin = encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 ::
              concatBytes [b0, b1, b2, b3, b4, b5, b6, b7] :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a, b0, b1, b2, b3, b4, b5, b6, b7, rest,
     ha, h0s, h1s, h2s, h3s, h4s, h5s, h6s, h7s, hval, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let r0 := (colsk a).1; let r1 := (colsk a).2.1; let r2 := (colsk a).2.2
  let chunks := [b0, b1, b2, b3, b4, b5, b6, b7]
  have h24 : ∀ b ∈ chunks, b.size = 24 := by intro b hb; simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hpkBd : ∀ b : ByteArray, b.size = 24 → PackedLaneBound (Int.ofNat (256 ^ 80)) (pack17 (decodeEF3_24 b)) := fun b hb => by
    dsimp only [PackedLaneBound, pack17, decodeEF3_24]
    have hb0 : (b.extract 0 8).size = 8 := by rw [ba_size_extract b 0 8 (by decide), hb]; decide
    have hb1 : (b.extract 8 16).size = 8 := by rw [ba_size_extract b 8 16 (by decide), hb]; decide
    have hb2 : (b.extract 16 24).size = 8 := by rw [ba_size_extract b 16 24 (by decide), hb]; decide
    have h0 := decode8_props (b.extract 0 8) hb0
    have h1 := decode8_props (b.extract 8 16) hb1
    have h2 := decode8_props (b.extract 16 24) hb2
    have hB1 : B136 = Int.ofNat (256 ^ 17) := rfl
    have hB2 : B272 = Int.ofNat (256 ^ 34) := rfl
    have h1b : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 45) := by decide
    have h2b : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 45) := by decide
    have h45 : 3 * Int.ofNat (256 ^ 45) < Int.ofNat (256 ^ 80) := by decide
    have h0b : Int.ofNat (256 ^ 8) < Int.ofNat (256 ^ 45) := by decide
    have m1 := Int.mul_lt_mul_of_pos_right h1.2.1 (by decide : (0 : Int) < Int.ofNat (256 ^ 17))
    have m2 := Int.mul_lt_mul_of_pos_right h2.2.1 (by decide : (0 : Int) < Int.ofNat (256 ^ 34))
    have n1 : 0 ≤ decodeScriptNum (b.extract 8 16 ++ ByteArray.mk #[0x00]) * Int.ofNat (256 ^ 17) := Int.mul_nonneg h1.1 (by decide)
    have n2 : 0 ≤ decodeScriptNum (b.extract 16 24 ++ ByteArray.mk #[0x00]) * Int.ofNat (256 ^ 34) := Int.mul_nonneg h2.1 (by decide)
    have h0u := h0.2.1
    rw [hB1, hB2]; exact ⟨by omega, by omega⟩
  let p0 := pack17 (decodeEF3_24 b0); let p1 := pack17 (decodeEF3_24 b1)
  let p2 := pack17 (decodeEF3_24 b2); let p3 := pack17 (decodeEF3_24 b3)
  let p4 := pack17 (decodeEF3_24 b4); let p5 := pack17 (decodeEF3_24 b5)
  let p6 := pack17 (decodeEF3_24 b6); let p7 := pack17 (decodeEF3_24 b7)
  let y := mePacked p0 p1 p2 p3 p4 p5 p6 p7
  let y0 := y.1; let y1 := y.2.1; let y2 := y.2.2.1; let y3 := y.2.2.2.1
  let y4 := y.2.2.2.2.1; let y5 := y.2.2.2.2.2.1; let y6 := y.2.2.2.2.2.2.1; let y7 := y.2.2.2.2.2.2.2
  let res := unpack17EF3 (hornerPack17 a y0 [y1, y2, y3, y4, y5, y6, y7])
  let a1 := encodeScriptNum r2 :: altOut
  let a2 := encodeScriptNum r1 :: a1
  let a3 := encodeScriptNum r0 :: a2
  let s0 : VmState := { ops := v2FnOps_68, ip := 0, codeSep := cs, stack := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: concatBytes chunks :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_toAltStack s0 (encodeScriptNum r2) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_toAltStack { s0 with stack := encodeScriptNum r1 :: encodeScriptNum r0 :: concatBytes chunks :: rest, altStack := a1, ip := 1 } (encodeScriptNum r1) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_toAltStack { s0 with stack := encodeScriptNum r0 :: concatBytes chunks :: rest, altStack := a2, ip := 2 } (encodeScriptNum r0) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_push { s0 with stack := concatBytes chunks :: rest, altStack := a3, ip := 3 } (.direct 1) (ByteArray.mk #[0x20]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let pkStk := encodeScriptNum p7 :: encodeScriptNum p6 :: encodeScriptNum p5 :: encodeScriptNum p4 :: encodeScriptNum p3 :: encodeScriptNum p2 :: encodeScriptNum p1 :: encodeScriptNum p0 :: rest
  have h4 := invoke_spec_fn cert_v2_fn32_PK24_HEAD_LOOP
    { s0 with stack := ByteArray.mk #[0x20] :: concatBytes chunks :: rest, altStack := a3, ip := 4 }
    (ByteArray.mk #[0x20]) v2FnBody_32 (concatBytes chunks :: rest) pkStk a3 fnOut (2 + 24 * 8)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_32) decode_v2FnBody_32
    ⟨hcfg, rfl, rfl, chunks, rest, List.cons_ne_nil _ _, h24, by simp [chunks], rfl, rfl, rfl⟩
  have h5 := step1_push { s0 with stack := pkStk, altStack := a3, ip := 5 } (.direct 1) (ByteArray.mk #[0x43]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  let meStk := encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 :: encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest
  have h6 := invoke_spec_fn cert_v2_fn67_ME_PK
    { s0 with stack := ByteArray.mk #[0x43] :: pkStk, altStack := a3, ip := 6 }
    (ByteArray.mk #[0x43]) v2FnBody_67 pkStk meStk a3 fnOut 226
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_67) decode_v2FnBody_67
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, p1, p2, p3, p4, p5, p6, p7, rest,
     hpkBd b0 h0s, hpkBd b1 h1s, hpkBd b2 h2s, hpkBd b3 h3s, hpkBd b4 h4s, hpkBd b5 h5s, hpkBd b6 h6s, hpkBd b7 h7s, rfl, rfl⟩
  have h7 := step1_smallInt { s0 with stack := meStk, altStack := a3, ip := 7 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := step1_fromAltStack { s0 with stack := encodeScriptNum (Int.ofNat 8) :: meStk, altStack := a3, ip := 8 } (encodeScriptNum r0) a2 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h9 := step1_fromAltStack { s0 with stack := encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 8) :: meStk, altStack := a2, ip := 9 } (encodeScriptNum r1) a1 rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_fromAltStack { s0 with stack := encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 8) :: meStk, altStack := a1, ip := 10 } (encodeScriptNum r2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_smallInt { s0 with stack := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 8) :: meStk, ip := 11 } 13 rfl hact (by dsimp [s0]; decide) rfl
  have h12 := invoke_spec_fn cert_v2_fn13_ACCUM_COL17_LOOP
    { s0 with stack := encodeScriptNum 13 :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 8) :: meStk, ip := 12 }
    (encodeScriptNum 13) v2FnBody_13
    (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat 8) :: meStk)
    (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) altOut fnOut (32 + 47 * 7)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_13) decode_v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, a, y0, [y1, y2, y3, y4, y5, y6, y7], rest, ha, List.cons_ne_nil _ _, by simp, hval, rfl, rfl, rfl⟩
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12
  exact runsTo_trans g0 g1

/-- Goldilocks modular inverse `105⁻¹ mod P = 5094815028695456622` (`0x46b46b466db6db6e`). -/
def inv105 : Int := 5094815028695456622
def inv105Bytes : ByteArray := ByteArray.mk #[0x6e, 0xdb, 0xb6, 0x6d, 0x46, 0x6b, 0xb4, 0x46]
theorem inv105_spec : (105 * inv105) % P = 1 := by decide
theorem encodeScriptNum_inv105 : encodeScriptNum inv105 = inv105Bytes :=
  encodeScriptNum_of_pos_bytes 5094815028695456622 [0x6e, 0xdb, 0xb6, 0x6d, 0x46, 0x6b, 0xb4, 0x46] inv105Bytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

def v2FnOps_81 : Array Opcode :=
  #[.opPick, .opSmallInt 13, .opInvoke,
    .push (.direct 8) inv105Bytes, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke,
    .opSmallInt 2, .opInvoke]
theorem decode_v2FnBody_81 : decodeBytecode v2FnBody_81 = some v2FnOps_81 :=
  decode_of_list_eq v2FnBody_81 v2FnOps_81 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_81 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x51]) = some v2FnBody_81 := rfl

/-- **Certified `v2FnBody_81` (`EVAL_INV105_PACK`, 17 B):** picks `r2`, runs `13` (`ACCUM_COL17_LOOP`),
    scales the resulting `F_{p³}` element by `105⁻¹ mod P` via `31` (`MULF`), and packs to 24B via `2` (`PK_EF`)! -/
theorem cert_v2_fn81_EVAL_INV105_PACK :
    FnSpec v2FnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (a : EF3) (c0 : Int) (cs : List Int) (rest : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧ cs ≠ [] ∧ cs.length ≤ 1000 ∧
        HornerValid a c0 cs ∧
        let n := cs.length + 1
        let (r0, r1, r2) := colsk a
        let base := encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat n) ::
                    encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)
        base[k]? = some (encodeScriptNum r2) ∧
        let res := EF3.scale (unpack17EF3 (hornerPack17 a c0 cs)) inv105
        cost = 75 + 47 * cs.length ∧
        sin = encodeScriptNum (Int.ofNat k) :: base ∧
        sout = encodeEF3_24 res :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, k, a, c0, cs, rest, hfk, ha, hne, hlen, hval, hpk, hcost, hsin, hsout⟩ cs0 ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  let r0 := (colsk a).1; let r1 := (colsk a).2.1; let r2 := (colsk a).2.2
  let n := cs.length + 1
  let base := encodeScriptNum r1 :: encodeScriptNum r0 :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ rest)
  let ev := unpack17EF3 (hornerPack17 a c0 cs)
  let res := EF3.scale ev inv105
  have hevCan : ev.canonical := by
    have hfp : ∀ z : Int, FpCanon (z % P) := fun z => ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    exact ⟨hfp _, hfp _, hfp _⟩
  have hresCan : res.canonical := by
    have hfp : ∀ z : Int, FpCanon (z % P) := fun z => ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    exact ⟨hfp _, hfp _, hfp _⟩
  let s0 : VmState := { ops := v2FnOps_81, ip := 0, codeSep := cs0, stack := encodeScriptNum (Int.ofNat k) :: base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_pick s0 k (encodeScriptNum r2) base rfl hcfg hact (by dsimp [s0]; decide) rfl hfk rfl hpk
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum r2 :: base, ip := 1 } 13 rfl hact (by dsimp [s0]; decide) rfl
  have h2 := invoke_spec_fn cert_v2_fn13_ACCUM_COL17_LOOP
    { s0 with stack := encodeScriptNum 13 :: encodeScriptNum r2 :: base, ip := 2 }
    (encodeScriptNum 13) v2FnBody_13 (encodeScriptNum r2 :: base)
    (encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: rest) altOut fnOut (32 + 47 * cs.length)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_13) decode_v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, a, c0, cs, rest, ha, hne, hlen, hval, rfl, rfl, rfl⟩
  have h3 := step1_push { s0 with stack := encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: rest, ip := 3 } (.direct 8) inv105Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_inv105] at h3
  have h4 := step1_push { s0 with stack := encodeScriptNum inv105 :: encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: rest, ip := 4 } (.direct 1) (ByteArray.mk #[0x1f]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_v2_fn31_MULF
    { s0 with stack := ByteArray.mk #[0x1f] :: encodeScriptNum inv105 :: encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: rest, ip := 5 }
    (ByteArray.mk #[0x1f]) v2FnBody_31
    (encodeScriptNum inv105 :: encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: rest)
    (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) altOut fnOut 15
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_31) decode_v2FnBody_31
    ⟨hcfg, rfl, rfl, rfl, ev, inv105, rest, hevCan, ⟨by decide, by decide⟩, rfl, rfl⟩
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest, ip := 6 } 2 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := invoke_spec_fn cert_v2_fn2_PK_EF
    { s0 with stack := encodeScriptNum 2 :: encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest, ip := 7 }
    (encodeScriptNum 2) v2FnBody_2
    (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest)
    (encodeEF3_24 res :: rest) altOut fnOut 20
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_2) decode_v2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, res, rest, hresCan, rfl, rfl⟩
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  rw [show 1 + 1 + (1 + (32 + 47 * cs.length)) + 1 + 1 + (1 + 15) + 1 + (1 + 20) = 75 + 47 * cs.length by omega] at htot
  exact htot

def v2FnOps_84 : Array Opcode :=
  #[.opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .opSwap, .opToAltStack,
    .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke,
    .opSmallInt 13, .opInvoke,
    .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 12, .opInvoke, .opSmallInt 8, .opPick]
theorem decode_v2FnBody_84 : decodeBytecode v2FnBody_84 = some v2FnOps_84 :=
  decode_of_list_eq v2FnBody_84 v2FnOps_84 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_84 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x54]) = some v2FnBody_84 := rfl

/-- **Certified `v2FnBody_84` (`ALT2_UNP_COLSK_ACCUM`, 20 B):** peeks top two 24B `EF3` challenges `(z0, z1)`
    from altstack without disturbing altstack, evaluates the packed Horner polynomial at `z1` via
    `12` (`UNPF_FAST`) → `23` (`COLSK`) → `13` (`ACCUM_COL17_LOOP`), unpacks `z0`, and picks item at depth 8! -/
theorem cert_v2_fn84_ALT2_UNP_COLSK_ACCUM :
    FnSpec v2FnOps_84 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs0 bs1 t0 t1 t2 : ByteArray) (c0 : Int) (cs : List Int) (rest : List ByteArray) (altRest : List ByteArray),
        bs0.size = 24 ∧ bs1.size = 24 ∧
        let a0 := decodeEF3_24 bs0; let a1 := decodeEF3_24 bs1
        a0.canonical ∧ a1.canonical ∧ cs ≠ [] ∧ cs.length ≤ 1000 ∧
        HornerValid a1 c0 cs ∧
        let n := cs.length + 1
        let ev := unpack17EF3 (hornerPack17 a1 c0 cs)
        cost = 160 + 47 * cs.length ∧
        alt = bs0 :: bs1 :: altRest ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ t0 :: t1 :: t2 :: rest) ∧
        sout = t2 :: encodeScriptNum a0.c2 :: encodeScriptNum a0.c1 :: encodeScriptNum a0.c0 ::
               encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: t0 :: t1 :: t2 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, bs0, bs1, t0, t1, t2, c0, cs, rest, altRest, h0s, h1s, ha0, ha1, hne, hlen, hval, hcost, haltIn, hsin, hsout⟩ cs0 ctrl hact
  subst halt; subst hfn; subst hcost; subst haltIn; subst hsin; subst hsout
  let a0 := decodeEF3_24 bs0; let a1 := decodeEF3_24 bs1
  let r0 := (colsk a1).1; let r1 := (colsk a1).2.1; let r2 := (colsk a1).2.2
  let n := cs.length + 1
  let tail3 := t0 :: t1 :: t2 :: rest
  let base := encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 :: (cs.map encodeScriptNum ++ tail3)
  let ev := unpack17EF3 (hornerPack17 a1 c0 cs)
  let altFull := bs0 :: bs1 :: altRest
  let s0 : VmState := { ops := v2FnOps_84, ip := 0, codeSep := cs0, stack := base, altStack := altFull, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_fromAltStack s0 bs0 (bs1 :: altRest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_fromAltStack { s0 with stack := bs0 :: base, altStack := bs1 :: altRest, ip := 1 } bs1 altRest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_dup { s0 with stack := bs1 :: bs0 :: base, altStack := altRest, ip := 2 } bs1 (bs0 :: base) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_toAltStack { s0 with stack := bs1 :: bs1 :: bs0 :: base, altStack := altRest, ip := 3 } bs1 (bs1 :: bs0 :: base) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h4 := step1_swap { s0 with stack := bs1 :: bs0 :: base, altStack := bs1 :: altRest, ip := 4 } bs1 bs0 base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_toAltStack { s0 with stack := bs0 :: bs1 :: base, altStack := bs1 :: altRest, ip := 5 } bs0 (bs1 :: base) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h6 := step1_smallInt { s0 with stack := bs1 :: base, altStack := altFull, ip := 6 } 12 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := invoke_spec_fn cert_v2_fn12_UNPF_FAST
    { s0 with stack := encodeScriptNum 12 :: bs1 :: base, altStack := altFull, ip := 7 }
    (encodeScriptNum 12) v2FnBody_12 (bs1 :: base)
    (encodeScriptNum a1.c2 :: encodeScriptNum a1.c1 :: encodeScriptNum a1.c0 :: base) altFull fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, bs1, base, h1s, rfl, rfl⟩
  have h8 := step1_push { s0 with stack := encodeScriptNum a1.c2 :: encodeScriptNum a1.c1 :: encodeScriptNum a1.c0 :: base, altStack := altFull, ip := 8 } (.direct 1) (ByteArray.mk #[0x17]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_v2_fn23_COLSK
    { s0 with stack := ByteArray.mk #[0x17] :: encodeScriptNum a1.c2 :: encodeScriptNum a1.c1 :: encodeScriptNum a1.c0 :: base, altStack := altFull, ip := 9 }
    (ByteArray.mk #[0x17]) v2FnBody_23
    (encodeScriptNum a1.c2 :: encodeScriptNum a1.c1 :: encodeScriptNum a1.c0 :: base)
    (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: base) altFull fnOut 65
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_23) decode_v2FnBody_23
    ⟨hcfg, htbl, rfl, rfl, rfl, a1, base, ha1, rfl, rfl⟩
  have h10 := step1_smallInt { s0 with stack := encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: base, altStack := altFull, ip := 10 } 13 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := invoke_spec_fn cert_v2_fn13_ACCUM_COL17_LOOP
    { s0 with stack := encodeScriptNum 13 :: encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: base, altStack := altFull, ip := 11 }
    (encodeScriptNum 13) v2FnBody_13 (encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 :: base)
    (encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: tail3) altFull fnOut (32 + 47 * cs.length)
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_13) decode_v2FnBody_13
    ⟨hcfg, htbl, rfl, rfl, a1, c0, cs, tail3, ha1, hne, hlen, hval, rfl, rfl, rfl⟩
  let evStk := encodeScriptNum ev.c2 :: encodeScriptNum ev.c1 :: encodeScriptNum ev.c0 :: tail3
  have h12 := step1_fromAltStack { s0 with stack := evStk, altStack := altFull, ip := 12 } bs0 (bs1 :: altRest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h13 := step1_dup { s0 with stack := bs0 :: evStk, altStack := bs1 :: altRest, ip := 13 } bs0 evStk rfl hact (by dsimp [s0]; decide) rfl rfl
  have h14 := step1_toAltStack { s0 with stack := bs0 :: bs0 :: evStk, altStack := bs1 :: altRest, ip := 14 } bs0 (bs0 :: evStk) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_smallInt { s0 with stack := bs0 :: evStk, altStack := altFull, ip := 15 } 12 rfl hact (by dsimp [s0]; decide) rfl
  have h16 := invoke_spec_fn cert_v2_fn12_UNPF_FAST
    { s0 with stack := encodeScriptNum 12 :: bs0 :: evStk, altStack := altFull, ip := 16 }
    (encodeScriptNum 12) v2FnBody_12 (bs0 :: evStk)
    (encodeScriptNum a0.c2 :: encodeScriptNum a0.c1 :: encodeScriptNum a0.c0 :: evStk) altFull fnOut 22
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_12) decode_v2FnBody_12
    ⟨hcfg, htbl, rfl, rfl, rfl, bs0, evStk, h0s, rfl, rfl⟩
  let finStk := encodeScriptNum a0.c2 :: encodeScriptNum a0.c1 :: encodeScriptNum a0.c0 :: evStk
  have h17 := step1_smallInt { s0 with stack := finStk, altStack := altFull, ip := 17 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h18 := step1_pick { s0 with stack := encodeScriptNum 8 :: finStk, altStack := altFull, ip := 18 } 8 t2 finStk rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14) h15) h16) h17) h18
  have htot := runsTo_trans g0 g1
  rw [show 1 + 1 + 1 + 1 + 1 + 1 + 1 + (1 + 22) + 1 + (1 + 65) + (1 + (1 + (32 + 47 * cs.length)) + 1 + 1 + 1 + 1 + (1 + 22) + 1 + 1) = 160 + 47 * cs.length by omega] at htot
  exact htot

/-! ## Section 4: Multilinear Equality Product Loop (`53`) & Sentinel Altstack Drain (`74`) -/

/-- Exact multilinear equality polynomial product `∏_{i} eq(aᵢ, bᵢ)` over paired 24B `EF3` chunks. -/
def eqFoldSpec : EF3 → List (ByteArray × ByteArray) → EF3
  | acc, [] => acc
  | acc, (a, b) :: ps => eqFoldSpec (EF3.mul acc (EF3.eqFactor (decodeEF3_24 a) (decodeEF3_24 b))) ps

def v2FnOps_53 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .opFromAltStack, .opFromAltStack,
    .opBegin, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke,
    .push .op0 ByteArray.empty, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop]
theorem decode_v2FnBody_53 : decodeBytecode v2FnBody_53 = some v2FnOps_53 :=
  decode_of_list_eq v2FnBody_53 v2FnOps_53 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_53 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x35]) = some v2FnBody_53 := rfl

/-- **Certified `v2FnBody_53` (`EQ_FOLD_LOOP`, 17 B):** `OP_BEGIN .. OP_UNTIL` loop induction computing the
    exact multilinear equality product `∏_{i=0}^{k} eq(aᵢ, bᵢ) ∈ F_{p³}` over paired 24B `EF3` vectors
    via `83` (`SPLIT_PAIR_EQ_STEP`) and `0` (`MULE`)! -/
theorem cert_v2_fn53_EQ_FOLD_LOOP :
    FnSpec v2FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 : ByteArray × ByteArray) (ps : List (ByteArray × ByteArray)) (rest : List ByteArray),
        ps ≠ [] ∧ 24 * (ps.length + 1) ≤ 10000 ∧
        p0.1.size = 24 ∧ p0.2.size = 24 ∧
        (decodeEF3_24 p0.1).canonical ∧ (decodeEF3_24 p0.2).canonical ∧
        (∀ p ∈ ps, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical) ∧
        let res := eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps
        cost = 163 + 212 * ps.length ∧
        sin = concatBytes (p0.2 :: ps.map Prod.snd) :: concatBytes (p0.1 :: ps.map Prod.fst) :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, p0, ps, rest, hne, hle, hp01, hp02, hc01, hc02, hps, hcost, hsin, hsout⟩ cs0 ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hactL : executionIsActive (.loop 4 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk83 := v2FnLookup_of_hasTable htbl v2FnLookup_83
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  let mkS : Nat → List ByteArray → List ByteArray → List ControlEntry → VmState := fun ip stk aStk ct =>
    { ops := v2FnOps_53, ip := ip, codeSep := cs0, stack := stk, altStack := aStk,
      controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let eq0 := EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)
  have heq0Can : eq0.canonical := v2_eqFactor_canonical _ _
  have hsz2 : ∀ (x : ByteArray) (xs : List ByteArray), x.size = 24 → 24 ≤ (x ++ concatBytes xs).size := fun x xs hx => by
    change 24 ≤ (x ++ concatBytes xs).data.size; rw [ba_data_append, Array.size_append]; change 24 ≤ x.size + (concatBytes xs).size; omega
  have hexL24 : ∀ (x y : ByteArray), x.size = 24 → (x ++ y).extract 0 24 = x := fun x y hx => by rw [← hx]; exact ba_extract_append_left x y
  have hexR24 : ∀ (x y : ByteArray), x.size = 24 → (x ++ y).extract 24 (x ++ y).size = y := fun x y hx => by rw [← hx]; exact ba_extract_append_right x y
  let bsB0 := concatBytes (p0.2 :: ps.map Prod.snd)
  let bsA0 := concatBytes (p0.1 :: ps.map Prod.fst)
  let bsB1 := concatBytes (ps.map Prod.snd)
  let bsA1 := concatBytes (ps.map Prod.fst)
  have s0 := step1_push (mkS 0 (bsB0 :: bsA0 :: rest) altOut ctrl) (.direct 1) (ByteArray.mk #[0x53]) rfl hcfg hact (by dsimp [mkS]; decide) rfl (by decide) (by decide)
  have s1 := invoke_spec_fn cert_v2_fn83_SPLIT_PAIR_EQ_STEP
    (mkS 1 (ByteArray.mk #[0x53] :: bsB0 :: bsA0 :: rest) altOut ctrl)
    (ByteArray.mk #[0x53]) v2FnBody_83 (bsB0 :: bsA0 :: rest)
    (encodeScriptNum eq0.c2 :: encodeScriptNum eq0.c1 :: encodeScriptNum eq0.c0 :: rest) (bsA1 :: bsB1 :: altOut) fnOut 157
    rfl hact (by dsimp [mkS]; decide) rfl rfl hlk83 decode_v2FnBody_83
    ⟨hcfg, htbl, rfl, rfl, bsB0, bsA0, rest, hsz2 _ _ hp02, hsz2 _ _ hp01,
     by dsimp only [bsA0, concatBytes]; rw [hexL24 _ _ hp01]; exact hc01,
     by dsimp only [bsB0, concatBytes]; rw [hexL24 _ _ hp02]; exact hc02,
     rfl, by dsimp only [eq0, bsA0, bsB0, concatBytes]; rw [hexL24 _ _ hp01, hexL24 _ _ hp02],
     by dsimp only [bsA0, bsB0, bsA1, bsB1, concatBytes]; rw [hexR24 _ _ hp01, hexR24 _ _ hp02]⟩
  let acc0Stk := encodeScriptNum eq0.c2 :: encodeScriptNum eq0.c1 :: encodeScriptNum eq0.c0 :: rest
  have s2 := step1_fromAltStack (mkS 2 acc0Stk (bsA1 :: bsB1 :: altOut) ctrl) bsA1 (bsB1 :: altOut) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have s3 := step1_fromAltStack (mkS 3 (bsA1 :: acc0Stk) (bsB1 :: altOut) ctrl) bsB1 altOut rfl hact (by dsimp [mkS]; decide) rfl rfl
  have s4 := runsTo_begin (mkS 4 (bsB1 :: bsA1 :: acc0Stk) altOut ctrl) rfl hact (by dsimp [mkS]; decide) rfl
  have hloop : ∀ (xs : List (ByteArray × ByteArray)) (acc : EF3),
      xs ≠ [] → acc.canonical → 24 * xs.length ≤ 10000 →
      (∀ p ∈ xs, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical) →
      let res := eqFoldSpec acc xs
      RunsTo (212 * xs.length)
        (mkS 5 (concatBytes (xs.map Prod.snd) :: concatBytes (xs.map Prod.fst) :: encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest) altOut (.loop 4 false :: ctrl))
        (mkS 14 (ByteArray.empty :: ByteArray.empty :: encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) altOut ctrl) := by
    intro xs
    induction xs with
    | nil => intro _ hne'; exact absurd rfl hne'
    | cons p tl ih =>
      intro acc _ haccC hxsle hxs
      have ⟨hp1, hp2, hc1, hc2⟩ := hxs p (List.Mem.head _)
      have htl : ∀ q ∈ tl, q.1.size = 24 ∧ q.2.size = 24 ∧ (decodeEF3_24 q.1).canonical ∧ (decodeEF3_24 q.2).canonical :=
        fun q hq => hxs q (List.Mem.tail _ hq)
      let ct := ControlEntry.loop 4 false :: ctrl
      let bCur := concatBytes (p.2 :: tl.map Prod.snd)
      let aCur := concatBytes (p.1 :: tl.map Prod.fst)
      let bRem := concatBytes (tl.map Prod.snd)
      let aRem := concatBytes (tl.map Prod.fst)
      let accStk := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest
      let eqP := EF3.eqFactor (decodeEF3_24 p.1) (decodeEF3_24 p.2)
      let acc' := EF3.mul acc eqP
      have heqPC : eqP.canonical := v2_eqFactor_canonical _ _
      have hacc'C : acc'.canonical := v2_ef3_mul_canonical _ _
      have hbRemSz : bRem.size = 24 * tl.length := by
        rw [concatBytes_size_24 (tl.map Prod.snd) (by intro b hb; rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩; exact (htl q hq).2.1), List.length_map]
      have t0 := step1_push (mkS 5 (bCur :: aCur :: accStk) altOut ct) (.direct 1) (ByteArray.mk #[0x53]) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t1 := invoke_spec_fn cert_v2_fn83_SPLIT_PAIR_EQ_STEP
        (mkS 6 (ByteArray.mk #[0x53] :: bCur :: aCur :: accStk) altOut ct)
        (ByteArray.mk #[0x53]) v2FnBody_83 (bCur :: aCur :: accStk)
        (encodeScriptNum eqP.c2 :: encodeScriptNum eqP.c1 :: encodeScriptNum eqP.c0 :: accStk) (aRem :: bRem :: altOut) fnOut 157
        rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk83 decode_v2FnBody_83
        ⟨hcfg, htbl, rfl, rfl, bCur, aCur, accStk, hsz2 _ _ hp2, hsz2 _ _ hp1,
         by dsimp only [aCur, concatBytes]; rw [hexL24 _ _ hp1]; exact hc1,
         by dsimp only [bCur, concatBytes]; rw [hexL24 _ _ hp2]; exact hc2,
         rfl, by dsimp only [eqP, aCur, bCur, concatBytes]; rw [hexL24 _ _ hp1, hexL24 _ _ hp2],
         by dsimp only [aCur, bCur, aRem, bRem, concatBytes]; rw [hexR24 _ _ hp1, hexR24 _ _ hp2]⟩
      have t2 := step1_push (mkS 7 (encodeScriptNum eqP.c2 :: encodeScriptNum eqP.c1 :: encodeScriptNum eqP.c0 :: accStk) (aRem :: bRem :: altOut) ct)
        .op0 ByteArray.empty rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      let acc'Stk := encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest
      have t3 := invoke_spec_fn cert_v2_fn0_MULE
        (mkS 8 (ByteArray.empty :: encodeScriptNum eqP.c2 :: encodeScriptNum eqP.c1 :: encodeScriptNum eqP.c0 :: accStk) (aRem :: bRem :: altOut) ct)
        ByteArray.empty v2FnBody_0 (encodeScriptNum eqP.c2 :: encodeScriptNum eqP.c1 :: encodeScriptNum eqP.c0 :: accStk)
        acc'Stk (aRem :: bRem :: altOut) fnOut 46
        rfl hactL (by dsimp [mkS]; decide) rfl rfl hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, acc, eqP, rest, haccC, heqPC, rfl, rfl⟩
      have t4 := step1_fromAltStack (mkS 9 acc'Stk (aRem :: bRem :: altOut) ct) aRem (bRem :: altOut) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t5 := step1_fromAltStack (mkS 10 (aRem :: acc'Stk) (bRem :: altOut) ct) bRem altOut rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t6 := step1_size (mkS 11 (bRem :: aRem :: acc'Stk) altOut ct) bRem (aRem :: acc'Stk) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t7 := step1_not (mkS 12 (encodeScriptNum (Int.ofNat bRem.size) :: bRem :: aRem :: acc'Stk) altOut ct)
        (Int.ofNat bRem.size) (bRem :: aRem :: acc'Stk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl (fitsNum_small _ (by simp only [List.length_cons] at hxsle; omega)) rfl
      rw [encodeNotNat_eq_encodeBool] at t7
      have hbody := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4) t5) t6) t7
      cases tl with
      | nil =>
        have t8 := runsTo_until_exit (mkS 13 (encodeBool (bRem.size == 0) :: bRem :: aRem :: acc'Stk) altOut ct)
          4 ctrl (encodeBool (bRem.size == 0)) (ByteArray.empty :: ByteArray.empty :: acc'Stk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl (by decide)
        have hres := runsTo_trans hbody t8
        exact hres
      | cons q tl2 =>
        have htbF : toBool (encodeBool (bRem.size == 0)) = false := by
          rw [hbRemSz]; have : (24 * (q :: tl2).length == 0) = false := by simp [BEq.beq]
          rw [this]; rfl
        have t8 := runsTo_until_continue (mkS 13 (encodeBool (bRem.size == 0) :: bRem :: aRem :: acc'Stk) altOut ct)
          4 ctrl (encodeBool (bRem.size == 0)) (bRem :: aRem :: acc'Stk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl htbF
        have hrec := ih acc' (List.cons_ne_nil _ _) hacc'C (by simp only [List.length_cons] at hxsle ⊢; omega) htl
        have htot := runsTo_trans (runsTo_trans hbody t8) hrec
        rw [show 1 + (1 + 157) + 1 + (1 + 46) + 1 + 1 + 1 + 1 + 1 + 212 * (q :: tl2).length = 212 * (p :: q :: tl2).length by simp only [List.length_cons]; omega] at htot
        exact htot
  have hmain := hloop ps eq0 hne heq0Can (by omega) hps
  have hdrop := step1_2drop (mkS 14 (ByteArray.empty :: ByteArray.empty :: encodeScriptNum (eqFoldSpec eq0 ps).c2 :: encodeScriptNum (eqFoldSpec eq0 ps).c1 :: encodeScriptNum (eqFoldSpec eq0 ps).c0 :: rest) altOut ctrl)
    ByteArray.empty ByteArray.empty _ rfl hact (by dsimp [mkS]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) hmain) hdrop
  rw [show 1 + (1 + 157) + 1 + 1 + 1 + 212 * ps.length + 1 = 163 + 212 * ps.length by omega] at htot
  exact htot

def v2FnOps_74 : Array Opcode :=
  #[.op2Drop, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil,
    .opDrop, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack]
theorem decode_v2FnBody_74 : decodeBytecode v2FnBody_74 = some v2FnOps_74 :=
  decode_of_list_eq v2FnBody_74 v2FnOps_74 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_74 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4a]) = some v2FnBody_74 := rfl

/-- **Certified `v2FnBody_74` (`ALT_DRAIN_SENTINEL`, 14 B):** drops top 3 stack items, then loops via
    `OP_BEGIN .. OP_UNTIL` moving non-negative integer items from altstack onto main stack until a
    negative sentinel (`< 0`), drops the sentinel, checks if the next altstack buffer `remBuf` is empty,
    and restores `remBuf` to altstack! -/
theorem cert_v2_fn74_ALT_DRAIN_SENTINEL :
    FnSpec v2FnOps_74 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ fnOut = fn ∧
      ∃ (d0 d1 d2 remBuf : ByteArray) (nonNegs : List Int) (sent : Int) (rest altRest : List ByteArray),
        (∀ x ∈ nonNegs, 0 ≤ x ∧ FitsNum x) ∧ sent < 0 ∧ FitsNum sent ∧ remBuf.size ≤ 10000 ∧
        cost = 9 + 5 * (nonNegs.length + 1) ∧
        sin = d0 :: d1 :: d2 :: rest ∧
        alt = nonNegs.map encodeScriptNum ++ encodeScriptNum sent :: remBuf :: altRest ∧
        sout = encodeBool (remBuf.size == 0) :: (nonNegs.reverse.map encodeScriptNum ++ rest) ∧
        altOut = remBuf :: altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hfn, d0, d1, d2, remBuf, nonNegs, sent, rest, altRest, hnn, hsent, hfsent, hremSz, hcost, hsin, haltIn, hsout, haltOut⟩ cs ctrl hact
  subst hfn; subst hcost; subst hsin; subst haltIn; subst hsout; subst haltOut
  have hactL : executionIsActive (.loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
  let mkS : Nat → List ByteArray → List ByteArray → List ControlEntry → VmState := fun ip stk aStk ct =>
    { ops := v2FnOps_74, ip := ip, codeSep := cs, stack := stk, altStack := aStk,
      controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let a0 := nonNegs.map encodeScriptNum ++ encodeScriptNum sent :: remBuf :: altRest
  have p0 := step1_2drop (mkS 0 (d0 :: d1 :: d2 :: rest) a0 ctrl) d0 d1 (d2 :: rest) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have p1 := step1_drop (mkS 1 (d2 :: rest) a0 ctrl) d2 rest rfl hact (by dsimp [mkS]; decide) rfl rfl
  have p2 := runsTo_begin (mkS 2 rest a0 ctrl) rfl hact (by dsimp [mkS]; decide) rfl
  have hloop : ∀ (xs : List Int) (stk : List ByteArray),
      (∀ x ∈ xs, 0 ≤ x ∧ FitsNum x) →
      RunsTo (5 * (xs.length + 1))
        (mkS 3 stk (xs.map encodeScriptNum ++ encodeScriptNum sent :: remBuf :: altRest) (.loop 2 false :: ctrl))
        (mkS 8 (encodeScriptNum sent :: (xs.reverse.map encodeScriptNum ++ stk)) (remBuf :: altRest) ctrl) := by
    intro xs
    induction xs with
    | nil =>
      intro stk _
      let ct := ControlEntry.loop 2 false :: ctrl
      have t0 := step1_fromAltStack (mkS 3 stk (encodeScriptNum sent :: remBuf :: altRest) ct) (encodeScriptNum sent) (remBuf :: altRest) rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t1 := step1_dup (mkS 4 (encodeScriptNum sent :: stk) (remBuf :: altRest) ct) (encodeScriptNum sent) stk rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t2 := step1_push (mkS 5 (encodeScriptNum sent :: encodeScriptNum sent :: stk) (remBuf :: altRest) ct) .op0 ByteArray.empty rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t3 := step1_lt (mkS 6 (ByteArray.empty :: encodeScriptNum sent :: encodeScriptNum sent :: stk) (remBuf :: altRest) ct) sent 0 (encodeScriptNum sent :: stk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl hfsent (fitsNum_small 0 (by decide)) rfl
      have hltTrue : decide (sent < 0) = true := decide_eq_true hsent
      rw [hltTrue] at t3
      have t4 := runsTo_until_exit (mkS 7 (encodeBool true :: encodeScriptNum sent :: stk) (remBuf :: altRest) ct) 2 ctrl (encodeBool true) (encodeScriptNum sent :: stk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl rfl
      have hres := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4
      exact hres
    | cons x tl ih =>
      intro stk hxs
      have ⟨hx0, hfx⟩ := hxs x (List.Mem.head _)
      let ct := ControlEntry.loop 2 false :: ctrl
      let aTail := tl.map encodeScriptNum ++ encodeScriptNum sent :: remBuf :: altRest
      have t0 := step1_fromAltStack (mkS 3 stk (encodeScriptNum x :: aTail) ct) (encodeScriptNum x) aTail rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t1 := step1_dup (mkS 4 (encodeScriptNum x :: stk) aTail ct) (encodeScriptNum x) stk rfl hactL (by dsimp [mkS]; decide) rfl rfl
      have t2 := step1_push (mkS 5 (encodeScriptNum x :: encodeScriptNum x :: stk) aTail ct) .op0 ByteArray.empty rfl hcfg hactL (by dsimp [mkS]; decide) rfl (by decide) (by decide)
      have t3 := step1_lt (mkS 6 (ByteArray.empty :: encodeScriptNum x :: encodeScriptNum x :: stk) aTail ct) x 0 (encodeScriptNum x :: stk) rfl hcfg hactL (by dsimp [mkS]; decide) rfl hfx (fitsNum_small 0 (by decide)) rfl
      have hltFalse : decide (x < 0) = false := decide_eq_false (by omega)
      rw [hltFalse] at t3
      have t4 := runsTo_until_continue (mkS 7 (encodeBool false :: encodeScriptNum x :: stk) aTail ct) 2 ctrl (encodeBool false) (encodeScriptNum x :: stk) rfl hact (by dsimp [mkS]; decide) rfl rfl rfl rfl
      have hrec := ih (encodeScriptNum x :: stk) (fun y hy => hxs y (List.Mem.tail _ hy))
      have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans t0 t1) t2) t3) t4) hrec
      have hrev : tl.reverse.map encodeScriptNum ++ encodeScriptNum x :: stk = (x :: tl).reverse.map encodeScriptNum ++ stk := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      rw [hrev, show 1 + 1 + 1 + 1 + 1 + 5 * (tl.length + 1) = 5 * ((x :: tl).length + 1) by simp only [List.length_cons]; omega] at htot
      exact htot
  let drained := nonNegs.reverse.map encodeScriptNum ++ rest
  have hmain := hloop nonNegs rest hnn
  have e0 := step1_drop (mkS 8 (encodeScriptNum sent :: drained) (remBuf :: altRest) ctrl) (encodeScriptNum sent) drained rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e1 := step1_fromAltStack (mkS 9 drained (remBuf :: altRest) ctrl) remBuf altRest rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e2 := step1_size (mkS 10 (remBuf :: drained) altRest ctrl) remBuf drained rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e3 := step1_not (mkS 11 (encodeScriptNum (Int.ofNat remBuf.size) :: remBuf :: drained) altRest ctrl) (Int.ofNat remBuf.size) (remBuf :: drained) rfl hcfg hact (by dsimp [mkS]; decide) rfl (fitsNum_small _ (by omega)) rfl
  rw [encodeNotNat_eq_encodeBool] at e3
  have e4 := step1_swap (mkS 12 (encodeBool (remBuf.size == 0) :: remBuf :: drained) altRest ctrl) (encodeBool (remBuf.size == 0)) remBuf drained rfl hact (by dsimp [mkS]; decide) rfl rfl
  have e5 := step1_toAltStack (mkS 13 (remBuf :: encodeBool (remBuf.size == 0) :: drained) altRest ctrl) remBuf (encodeBool (remBuf.size == 0) :: drained) rfl hact (by dsimp [mkS]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans p0 p1) p2) hmain) e0) e1) e2) e3) e4) e5
  rw [show 1 + 1 + 1 + 5 * (nonNegs.length + 1) + 1 + 1 + 1 + 1 + 1 + 1 = 9 + 5 * (nonNegs.length + 1) by omega] at htot
  exact htot

/-! ## Section 5: Poseidon2 Internal Linear Layer (`91`, `88`, `90`, `109`, `110`), Lagrange (`94`) & `M8` (`106`) -/

/-- Goldilocks modular inverse `2⁻¹ = (P + 1) / 2` and `-2⁻¹ = (P - 1) / 2`. -/
def inv2 : Int := 9223372034707292161
def negInv2 : Int := 9223372034707292160
def inv2Bytes : ByteArray := ByteArray.mk #[0x01, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f]
def negInv2Bytes : ByteArray := ByteArray.mk #[0x00, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f]
theorem inv2_spec : (2 * inv2) % P = 1 := by decide
theorem negInv2_spec : (2 * negInv2) % P = P - 1 := by decide
theorem encodeScriptNum_inv2 : encodeScriptNum inv2 = inv2Bytes :=
  encodeScriptNum_of_pos_bytes 9223372034707292161 [0x01, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f] inv2Bytes
    (by decide) (by decide) (by decide) (by decide) (by decide)
theorem encodeScriptNum_negInv2 : encodeScriptNum negInv2 = negInv2Bytes :=
  encodeScriptNum_of_pos_bytes 9223372034707292160 [0x00, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f] negInv2Bytes
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Canonicalized packed 17B-stride reduction: applies `unpack17EF3` then `pack17`. -/
noncomputable def canon17Int (v : Int) : Int := pack17 (unpack17EF3 v)

private theorem fitsNum_signed_85 (z : Int) (h1 : -Int.ofNat (256 ^ 85) < z) (h2 : z < Int.ofNat (256 ^ 85)) :
    FitsNum z := by
  refine fitsNum_of_natAbs_lt z 85 (by decide) ?_
  cases z with
  | ofNat n =>
    have hlt : (n : Int) < (256 ^ 85 : Nat) := by simp only [Int.ofNat_eq_natCast] at h2; omega
    exact Int.ofNat_lt.mp hlt
  | negSucc n =>
    have hlt : ((n + 1 : Nat) : Int) < (256 ^ 85 : Nat) := by simp only [Int.ofNat_eq_natCast] at h1; omega
    exact Int.ofNat_lt.mp hlt

def v2FnOps_91 : Array Opcode :=
  #[.opDup, .opSmallInt 2, .opPick, .opAdd, .opSmallInt 3, .opPick, .opAdd,
    .opSmallInt 4, .opPick, .opAdd, .opSmallInt 5, .opPick, .opAdd,
    .opSmallInt 6, .opPick, .opAdd, .opSmallInt 7, .opPick, .opAdd,
    .opSmallInt 8, .opPick, .opAdd, .opDup, .opSmallInt 2, .opPick,
    .opDup, .opAdd, .opSub, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
theorem decode_v2FnBody_91 : decodeBytecode v2FnBody_91 = some v2FnOps_91 :=
  decode_of_list_eq v2FnBody_91 v2FnOps_91 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_91 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5b]) = some v2FnBody_91 := rfl

/-- **Certified `v2FnBody_91` (`P2_SUM8_DIAG0`, 31 B):** sums 8 packed Poseidon2 state lanes
    `s = x0+x1+x2+x3+x4+x5+x6+x7`, computes `s - 2*x0`, and pushes `P_PACKED` via `17`! -/
theorem cert_v2_fn91_P2_SUM8_DIAG0 :
    FnSpec v2FnOps_91 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 70);
        0 ≤ x0 ∧ x0 < B ∧ 0 ≤ x1 ∧ x1 < B ∧ 0 ≤ x2 ∧ x2 < B ∧ 0 ≤ x3 ∧ x3 < B ∧
        0 ≤ x4 ∧ x4 < B ∧ 0 ≤ x5 ∧ x5 < B ∧ 0 ≤ x6 ∧ x6 < B ∧ 0 ≤ x7 ∧ x7 < B ∧
        let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
        sin = encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest ∧
        sout = encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: encodeScriptNum s :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h, h7l, h7h, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 70)
  have hB85 : 16 * B < Int.ofNat (256 ^ 85) := by decide
  have hfit : ∀ z : Int, -16 * B < z → z < 16 * B → FitsNum z := fun z h1 h2 =>
    fitsNum_signed_85 z (by omega) (by omega)
  let base := encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest
  let s1 := x0 + x1; let s2 := s1 + x2; let s3 := s2 + x3; let s4 := s3 + x4
  let s5 := s4 + x5; let s6 := s5 + x6; let s7 := s6 + x7
  have hlk17 : fnLookup fnOut (ByteArray.mk #[0x11]) = some v2FnBody_17 :=
    v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  let st0 : VmState := { ops := v2FnOps_91, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_dup st0 (encodeScriptNum x0) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum x0 :: base, ip := 1 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_pick { st0 with stack := encodeScriptNum 2 :: encodeScriptNum x0 :: base, ip := 2 } 2 (encodeScriptNum x1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h3 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum x0 :: base, ip := 3 } x0 x1 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h4 := step1_smallInt { st0 with stack := encodeScriptNum s1 :: base, ip := 4 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h5 := step1_pick { st0 with stack := encodeScriptNum 3 :: encodeScriptNum s1 :: base, ip := 5 } 3 (encodeScriptNum x2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h6 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum s1 :: base, ip := 6 } s1 x2 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h7 := step1_smallInt { st0 with stack := encodeScriptNum s2 :: base, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h8 := step1_pick { st0 with stack := encodeScriptNum 4 :: encodeScriptNum s2 :: base, ip := 8 } 4 (encodeScriptNum x3) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h9 := step1_add { st0 with stack := encodeScriptNum x3 :: encodeScriptNum s2 :: base, ip := 9 } s2 x3 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h10 := step1_smallInt { st0 with stack := encodeScriptNum s3 :: base, ip := 10 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h11 := step1_pick { st0 with stack := encodeScriptNum 5 :: encodeScriptNum s3 :: base, ip := 11 } 5 (encodeScriptNum x4) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h12 := step1_add { st0 with stack := encodeScriptNum x4 :: encodeScriptNum s3 :: base, ip := 12 } s3 x4 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h13 := step1_smallInt { st0 with stack := encodeScriptNum s4 :: base, ip := 13 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h14 := step1_pick { st0 with stack := encodeScriptNum 6 :: encodeScriptNum s4 :: base, ip := 14 } 6 (encodeScriptNum x5) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h15 := step1_add { st0 with stack := encodeScriptNum x5 :: encodeScriptNum s4 :: base, ip := 15 } s4 x5 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h16 := step1_smallInt { st0 with stack := encodeScriptNum s5 :: base, ip := 16 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have h17 := step1_pick { st0 with stack := encodeScriptNum 7 :: encodeScriptNum s5 :: base, ip := 17 } 7 (encodeScriptNum x6) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h18 := step1_add { st0 with stack := encodeScriptNum x6 :: encodeScriptNum s5 :: base, ip := 18 } s5 x6 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h19 := step1_smallInt { st0 with stack := encodeScriptNum s6 :: base, ip := 19 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h20 := step1_pick { st0 with stack := encodeScriptNum 8 :: encodeScriptNum s6 :: base, ip := 20 } 8 (encodeScriptNum x7) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h21 := step1_add { st0 with stack := encodeScriptNum x7 :: encodeScriptNum s6 :: base, ip := 21 } s6 x7 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h22 := step1_dup { st0 with stack := encodeScriptNum s7 :: base, ip := 22 } (encodeScriptNum s7) base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h23 := step1_smallInt { st0 with stack := encodeScriptNum s7 :: encodeScriptNum s7 :: base, ip := 23 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h24 := step1_pick { st0 with stack := encodeScriptNum 2 :: encodeScriptNum s7 :: encodeScriptNum s7 :: base, ip := 24 } 2 (encodeScriptNum x0) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h25 := step1_dup { st0 with stack := encodeScriptNum x0 :: encodeScriptNum s7 :: encodeScriptNum s7 :: base, ip := 25 } (encodeScriptNum x0) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h26 := step1_add { st0 with stack := encodeScriptNum x0 :: encodeScriptNum x0 :: encodeScriptNum s7 :: encodeScriptNum s7 :: base, ip := 26 } x0 x0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h27 := step1_sub { st0 with stack := encodeScriptNum (x0 + x0) :: encodeScriptNum s7 :: encodeScriptNum s7 :: base, ip := 27 } s7 (x0 + x0) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show s7 - (x0 + x0) = s7 - 2 * x0 by omega] at h27
  have h28 := step1_push { st0 with stack := encodeScriptNum (s7 - 2 * x0) :: encodeScriptNum s7 :: base, ip := 28 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h29 := invoke_spec_fn cert_v2_fn17_P_PK
    { st0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (s7 - 2 * x0) :: encodeScriptNum s7 :: base, ip := 29 }
    (ByteArray.mk #[0x11]) v2FnBody_17 (encodeScriptNum (s7 - 2 * x0) :: encodeScriptNum s7 :: base)
    (encodeScriptNum P_PACKED :: encodeScriptNum (s7 - 2 * x0) :: encodeScriptNum s7 :: base) altOut fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14) h15) h16) h17) h18) h19
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h20 h21) h22) h23) h24) h25) h26) h27) h28) h29
  exact runsTo_trans (runsTo_trans g0 g1) g2

def v2FnOps_88 : Array Opcode :=
  #[.opToAltStack, .opDup, .opSmallInt 5, .opPick, .push (.direct 8) inv2Bytes, .opMul, .opAdd,
    .opSmallInt 6, .opInvoke, .opToAltStack, .opDup, .opSmallInt 6, .opPick, .opSmallInt 3, .opMul, .opAdd]
theorem decode_v2FnBody_88 : decodeBytecode v2FnBody_88 = some v2FnOps_88 :=
  decode_of_list_eq v2FnBody_88 v2FnOps_88 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_88 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x58]) = some v2FnBody_88 := rfl

/-- **Certified `v2FnBody_88` (`P2_DIAG_PART1`, 24 B):** saves `y2` to altstack, computes
    `y3 = canon17Int (s + inv2 * x3)` via `6` (`CANON17`), saves `y3` to altstack, and computes `y4 = s + 3 * x4`! -/
theorem cert_v2_fn88_P2_DIAG_PART1 :
    FnSpec v2FnOps_88 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 39 ∧ fnOut = fn ∧
      ∃ (y2 : ByteArray) (s x3 x4 : Int) (x0 x1 x2 : ByteArray) (rest : List ByteArray),
        0 ≤ s ∧ s < Int.ofNat (256 ^ 70) ∧ 0 ≤ x3 ∧ x3 < Int.ofNat (256 ^ 70) ∧ 0 ≤ x4 ∧ x4 < Int.ofNat (256 ^ 70) ∧
        IsPack17 (s + x3 * inv2) ∧
        sin = y2 :: encodeScriptNum s :: x0 :: x1 :: x2 :: encodeScriptNum x3 :: encodeScriptNum x4 :: rest ∧
        sout = encodeScriptNum (s + x4 * 3) :: encodeScriptNum s :: x0 :: x1 :: x2 :: encodeScriptNum x3 :: encodeScriptNum x4 :: rest ∧
        altOut = encodeScriptNum (canon17Int (s + x3 * inv2)) :: y2 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, y2, s, x3, x4, x0, x1, x2, rest, hs0, hsh, h30, h3h, h40, h4h, hpk3, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  rcases hpk3 with ⟨a0, a1, a2, ha0, ha1, ha2, haEq⟩
  have hcan3 : canon17Int (s + x3 * inv2) = pack17 ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
    unfold canon17Int; rw [haEq, unpack17EF3_of_slots a0 a1 a2 ha0 ha1 ha2]
  have hfS : FitsNum s := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) hs0 hsh (by decide)
  have hfX3 : FitsNum x3 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) h30 h3h (by decide)
  have hfX4 : FitsNum x4 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) h40 h4h (by decide)
  have hfInv2 : FitsNum inv2 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 9)) (by decide) (by decide) (by decide)
  have hfX3Inv2 : FitsNum (x3 * inv2) := by
    refine fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70) * Int.ofNat (256 ^ 9)) (Int.mul_nonneg h30 (by decide)) ?_ (by decide)
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h3h) (by decide)) (Int.mul_lt_mul_of_pos_left (by decide) (by decide))
  have hfSum3 : FitsNum (s + x3 * inv2) := fitsNum_of_isPack17 ⟨a0, a1, a2, ha0, ha1, ha2, haEq⟩
  have hfX43 : FitsNum (x4 * 3) := by
    refine fitsNum_of_nonneg_lt (bound := 4 * Int.ofNat (256 ^ 70)) (by omega) (by omega) (by decide)
  have hfSum4 : FitsNum (s + x4 * 3) := by
    refine fitsNum_of_nonneg_lt (bound := 8 * Int.ofNat (256 ^ 70)) (by omega) (by omega) (by decide)
  let base := encodeScriptNum s :: x0 :: x1 :: x2 :: encodeScriptNum x3 :: encodeScriptNum x4 :: rest
  let a1s := y2 :: alt
  let y3 := encodeScriptNum (canon17Int (s + x3 * inv2))
  let a2s := y3 :: a1s
  let s0 : VmState := { ops := v2FnOps_88, ip := 0, codeSep := cs, stack := y2 :: base, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_toAltStack s0 y2 base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_dup { s0 with stack := base, altStack := a1s, ip := 1 } (encodeScriptNum s) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum s :: base, altStack := a1s, ip := 2 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 5 :: encodeScriptNum s :: base, altStack := a1s, ip := 3 } 5 (encodeScriptNum x3) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum x3 :: encodeScriptNum s :: base, altStack := a1s, ip := 4 } (.direct 8) inv2Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_inv2] at h4
  have h5 := step1_mul { s0 with stack := encodeScriptNum inv2 :: encodeScriptNum x3 :: encodeScriptNum s :: base, altStack := a1s, ip := 5 } x3 inv2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfX3 hfInv2 hfX3Inv2 rfl
  have h6 := step1_add { s0 with stack := encodeScriptNum (x3 * inv2) :: encodeScriptNum s :: base, altStack := a1s, ip := 6 } s (x3 * inv2) base rfl hcfg hact (by dsimp [s0]; decide) rfl hfS hfX3Inv2 hfSum3 rfl
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum (s + x3 * inv2) :: base, altStack := a1s, ip := 7 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := invoke_spec_fn cert_v2_fn6_CANON17
    { s0 with stack := encodeScriptNum 6 :: encodeScriptNum (s + x3 * inv2) :: base, altStack := a1s, ip := 8 }
    (encodeScriptNum 6) v2FnBody_6 (encodeScriptNum (s + x3 * inv2) :: base) (y3 :: base) a1s fnOut 23
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_6) decode_v2FnBody_6
    ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, base, ha0, ha1, ha2, by rw [haEq], by simp [y3, hcan3]⟩
  have h9 := step1_toAltStack { s0 with stack := y3 :: base, altStack := a1s, ip := 9 } y3 base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_dup { s0 with stack := base, altStack := a2s, ip := 10 } (encodeScriptNum s) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_smallInt { s0 with stack := encodeScriptNum s :: base, altStack := a2s, ip := 11 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h12 := step1_pick { s0 with stack := encodeScriptNum 6 :: encodeScriptNum s :: base, altStack := a2s, ip := 12 } 6 (encodeScriptNum x4) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h13 := step1_smallInt { s0 with stack := encodeScriptNum x4 :: encodeScriptNum s :: base, altStack := a2s, ip := 13 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h14 := step1_mul { s0 with stack := encodeScriptNum 3 :: encodeScriptNum x4 :: encodeScriptNum s :: base, altStack := a2s, ip := 14 } x4 3 _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfX4 (fitsNum_small 3 (by decide)) hfX43 rfl
  have h15 := step1_add { s0 with stack := encodeScriptNum (x4 * 3) :: encodeScriptNum s :: base, altStack := a2s, ip := 15 } s (x4 * 3) base rfl hcfg hact (by dsimp [s0]; decide) rfl hfS hfX43 hfSum4 rfl
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14) h15
  exact runsTo_trans g0 g1

def v2FnOps_90 : Array Opcode :=
  #[.opToAltStack, .opDup, .opSmallInt 7, .opPick, .push (.direct 8) negInv2Bytes, .opMul, .opAdd,
    .opSmallInt 6, .opInvoke, .opToAltStack, .opDup, .opSmallInt 8, .opPick, .opSmallInt 3, .opMul, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
theorem decode_v2FnBody_90 : decodeBytecode v2FnBody_90 = some v2FnOps_90 :=
  decode_of_list_eq v2FnBody_90 v2FnOps_90 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_90 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5a]) = some v2FnBody_90 := rfl

/-- **Certified `v2FnBody_90` (`P2_DIAG_PART2`, 27 B):** saves `y4` to altstack, computes
    `y5 = canon17Int (s + (-2⁻¹) * x5)` via `6` (`CANON17`), saves `y5` to altstack, computes `s - 3 * x6`,
    and pushes `P_PACKED` via `17`! -/
theorem cert_v2_fn90_P2_DIAG_PART2 :
    FnSpec v2FnOps_90 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 42 ∧ fnOut = fn ∧
      ∃ (y4 : ByteArray) (s x5 x6 : Int) (x0 x1 x2 x3 x4 : ByteArray) (rest : List ByteArray),
        0 ≤ s ∧ s < Int.ofNat (256 ^ 70) ∧ 0 ≤ x5 ∧ x5 < Int.ofNat (256 ^ 70) ∧ 0 ≤ x6 ∧ x6 < Int.ofNat (256 ^ 70) ∧
        IsPack17 (s + x5 * negInv2) ∧
        sin = y4 :: encodeScriptNum s :: x0 :: x1 :: x2 :: x3 :: x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: rest ∧
        sout = encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: encodeScriptNum s ::
               x0 :: x1 :: x2 :: x3 :: x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: rest ∧
        altOut = encodeScriptNum (canon17Int (s + x5 * negInv2)) :: y4 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, y4, s, x5, x6, x0, x1, x2, x3, x4, rest, hs0, hsh, h50, h5h, h60, h6h, hpk5, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  rcases hpk5 with ⟨a0, a1, a2, ha0, ha1, ha2, haEq⟩
  have hcan5 : canon17Int (s + x5 * negInv2) = pack17 ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
    unfold canon17Int; rw [haEq, unpack17EF3_of_slots a0 a1 a2 ha0 ha1 ha2]
  have hfS : FitsNum s := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) hs0 hsh (by decide)
  have hfX5 : FitsNum x5 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) h50 h5h (by decide)
  have hfX6 : FitsNum x6 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70)) h60 h6h (by decide)
  have hfNInv2 : FitsNum negInv2 := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 9)) (by decide) (by decide) (by decide)
  have hfX5N : FitsNum (x5 * negInv2) := by
    refine fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 70) * Int.ofNat (256 ^ 9)) (Int.mul_nonneg h50 (by decide)) ?_ (by decide)
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h5h) (by decide)) (Int.mul_lt_mul_of_pos_left (by decide) (by decide))
  have hfSum5 : FitsNum (s + x5 * negInv2) := fitsNum_of_isPack17 ⟨a0, a1, a2, ha0, ha1, ha2, haEq⟩
  have hfX63 : FitsNum (x6 * 3) := fitsNum_of_nonneg_lt (bound := 4 * Int.ofNat (256 ^ 70)) (by omega) (by omega) (by decide)
  have hfSub6 : FitsNum (s - x6 * 3) := by
    have h70 : 8 * Int.ofNat (256 ^ 70) < Int.ofNat (256 ^ 85) := by decide
    exact fitsNum_signed_85 _ (by omega) (by omega)
  have hlk17 : fnLookup fnOut (ByteArray.mk #[0x11]) = some v2FnBody_17 :=
    v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  let base := encodeScriptNum s :: x0 :: x1 :: x2 :: x3 :: x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: rest
  let a1s := y4 :: alt
  let y5 := encodeScriptNum (canon17Int (s + x5 * negInv2))
  let a2s := y5 :: a1s
  let s0 : VmState := { ops := v2FnOps_90, ip := 0, codeSep := cs, stack := y4 :: base, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_toAltStack s0 y4 base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_dup { s0 with stack := base, altStack := a1s, ip := 1 } (encodeScriptNum s) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h2 := step1_smallInt { s0 with stack := encodeScriptNum s :: base, altStack := a1s, ip := 2 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 7 :: encodeScriptNum s :: base, altStack := a1s, ip := 3 } 7 (encodeScriptNum x5) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum x5 :: encodeScriptNum s :: base, altStack := a1s, ip := 4 } (.direct 8) negInv2Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_negInv2] at h4
  have h5 := step1_mul { s0 with stack := encodeScriptNum negInv2 :: encodeScriptNum x5 :: encodeScriptNum s :: base, altStack := a1s, ip := 5 } x5 negInv2 _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfX5 hfNInv2 hfX5N rfl
  have h6 := step1_add { s0 with stack := encodeScriptNum (x5 * negInv2) :: encodeScriptNum s :: base, altStack := a1s, ip := 6 } s (x5 * negInv2) base rfl hcfg hact (by dsimp [s0]; decide) rfl hfS hfX5N hfSum5 rfl
  have h7 := step1_smallInt { s0 with stack := encodeScriptNum (s + x5 * negInv2) :: base, altStack := a1s, ip := 7 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h8 := invoke_spec_fn cert_v2_fn6_CANON17
    { s0 with stack := encodeScriptNum 6 :: encodeScriptNum (s + x5 * negInv2) :: base, altStack := a1s, ip := 8 }
    (encodeScriptNum 6) v2FnBody_6 (encodeScriptNum (s + x5 * negInv2) :: base) (y5 :: base) a1s fnOut 23
    rfl hact (by dsimp [s0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_6) decode_v2FnBody_6
    ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, base, ha0, ha1, ha2, by rw [haEq], by simp [y5, hcan5]⟩
  have h9 := step1_toAltStack { s0 with stack := y5 :: base, altStack := a1s, ip := 9 } y5 base rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_dup { s0 with stack := base, altStack := a2s, ip := 10 } (encodeScriptNum s) _ rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_smallInt { s0 with stack := encodeScriptNum s :: base, altStack := a2s, ip := 11 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h12 := step1_pick { s0 with stack := encodeScriptNum 8 :: encodeScriptNum s :: base, altStack := a2s, ip := 12 } 8 (encodeScriptNum x6) _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h13 := step1_smallInt { s0 with stack := encodeScriptNum x6 :: encodeScriptNum s :: base, altStack := a2s, ip := 13 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h14 := step1_mul { s0 with stack := encodeScriptNum 3 :: encodeScriptNum x6 :: encodeScriptNum s :: base, altStack := a2s, ip := 14 } x6 3 _ rfl hcfg hact (by dsimp [s0]; decide) rfl hfX6 (fitsNum_small 3 (by decide)) hfX63 rfl
  have h15 := step1_sub { s0 with stack := encodeScriptNum (x6 * 3) :: encodeScriptNum s :: base, altStack := a2s, ip := 15 } s (x6 * 3) base rfl hcfg hact (by dsimp [s0]; decide) rfl hfS hfX63 hfSub6 rfl
  have h16 := step1_push { s0 with stack := encodeScriptNum (s - x6 * 3) :: base, altStack := a2s, ip := 16 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h17 := invoke_spec_fn cert_v2_fn17_P_PK
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (s - x6 * 3) :: base, altStack := a2s, ip := 17 }
    (ByteArray.mk #[0x11]) v2FnBody_17 (encodeScriptNum (s - x6 * 3) :: base)
    (encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: base) a2s fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h9 h10) h11) h12) h13) h14) h15) h16) h17
  exact runsTo_trans g0 g1

/-- Exact Poseidon2 width-8 internal matrix `M_I` (raw unreduced packed lanes, diag `[-2,1,2,2⁻¹,3,-2⁻¹,-3,-4]`). -/
noncomputable def p2IntMatRaw (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    Int × Int × Int × Int × Int × Int × Int × Int :=
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  (s - 2 * x0 + 2 * P_PACKED, s + x1, s + 2 * x2, canon17Int (s + x3 * inv2),
   s + x4 * 3, canon17Int (s + x5 * negInv2), s - x6 * 3 + P_PACKED * 3, s - x7 * 4 + P_PACKED * 4)

/-- Exact Poseidon2 width-8 internal matrix `M_I` (all 8 packed lanes canonicalized mod `P` via `CANON17`). -/
noncomputable def p2IntMatCanon (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    Int × Int × Int × Int × Int × Int × Int × Int :=
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  (canon17Int (s - 2 * x0 + P_PACKED * 24), canon17Int (s + x1), canon17Int (s + 2 * x2),
   canon17Int (s + x3 * inv2), canon17Int (s + x4 * 3), canon17Int (s + x5 * negInv2),
   canon17Int (s - x6 * 3 + P_PACKED * 36), canon17Int (s - x7 * 4 + P_PACKED * 48))

def v2FnOps_109 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opDup, .opAdd, .opAdd, .opToAltStack,
    .opDup, .opSmallInt 3, .opPick, .opAdd, .opToAltStack,
    .opDup, .opSmallInt 4, .opPick, .opDup, .opAdd, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke,
    .opSmallInt 3, .opMul, .opAdd, .opToAltStack,
    .opSmallInt 8, .opPick, .opSmallInt 4, .opMul, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .opSmallInt 4, .opMul, .opAdd,
    .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke]
theorem decode_v2FnBody_109 : decodeBytecode v2FnBody_109 = some v2FnOps_109 :=
  decode_of_list_eq v2FnBody_109 v2FnOps_109 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_109 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6d]) = some v2FnBody_109 := rfl

/-- **Certified `v2FnBody_109` (`P2_INT_MAT_RAW`, 42 B):** full width-8 Poseidon2 internal matrix `M_I`
    composing `91`, `88`, `90`, `17`, and `72`! -/
theorem cert_v2_fn109_P2_INT_MAT_RAW :
    FnSpec v2FnOps_109 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 163 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 65);
        0 ≤ x0 ∧ x0 < B ∧ 0 ≤ x1 ∧ x1 < B ∧ 0 ≤ x2 ∧ x2 < B ∧ 0 ≤ x3 ∧ x3 < B ∧
        0 ≤ x4 ∧ x4 < B ∧ 0 ≤ x5 ∧ x5 < B ∧ 0 ≤ x6 ∧ x6 < B ∧ 0 ≤ x7 ∧ x7 < B ∧
        let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
        IsPack17 (s + x3 * inv2) ∧ IsPack17 (s + x5 * negInv2) ∧
        let (y0, y1, y2, y3, y4, y5, y6, y7) := p2IntMatRaw x0 x1 x2 x3 x4 x5 x6 x7
        sin = encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest ∧
        sout = encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 ::
               encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h, h7l, h7h, hpk3, hpk5, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 65)
  have hB70 : 16 * B < Int.ofNat (256 ^ 70) := by decide
  have hPP : 0 ≤ P_PACKED ∧ P_PACKED < B := ⟨by decide, by decide⟩
  have hB85 : 64 * B < Int.ofNat (256 ^ 85) := by decide
  have hfit : ∀ z : Int, -64 * B < z → z < 64 * B → FitsNum z := fun z h1 h2 => fitsNum_signed_85 z (by omega) (by omega)
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  let y0 := s - 2 * x0 + 2 * P_PACKED
  let y1 := s + x1
  let y2 := s + 2 * x2
  let y3 := canon17Int (s + x3 * inv2)
  let y4 := s + x4 * 3
  let y5 := canon17Int (s + x5 * negInv2)
  let y6 := s - x6 * 3 + P_PACKED * 3
  let y7 := s - x7 * 4 + P_PACKED * 4
  let base := encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest
  let sBase := encodeScriptNum s :: base
  have hlk17 : fnLookup fnOut (ByteArray.mk #[0x11]) = some v2FnBody_17 :=
    v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  let st0 : VmState := { ops := v2FnOps_109, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x5b]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn91_P2_SUM8_DIAG0
    { st0 with stack := ByteArray.mk #[0x5b] :: base, ip := 1 }
    (ByteArray.mk #[0x5b]) v2FnBody_91 base (encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase) altOut fnOut 31
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_91) decode_v2FnBody_91
    ⟨hcfg, htbl, rfl, rfl, rfl, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     h0l, by omega, h1l, by omega, h2l, by omega, h3l, by omega, h4l, by omega, h5l, by omega, h6l, by omega, h7l, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 2 } (encodeScriptNum P_PACKED) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_add { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 3 } P_PACKED P_PACKED _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h4 := step1_add { st0 with stack := encodeScriptNum (P_PACKED + P_PACKED) :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 4 } (s - 2 * x0) (P_PACKED + P_PACKED) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show s - 2 * x0 + (P_PACKED + P_PACKED) = y0 by omega] at h4
  have h5 := step1_toAltStack { st0 with stack := encodeScriptNum y0 :: sBase, ip := 5 } (encodeScriptNum y0) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a1 := encodeScriptNum y0 :: altOut
  have h6 := step1_dup { st0 with stack := sBase, altStack := a1, ip := 6 } (encodeScriptNum s) base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h7 := step1_smallInt { st0 with stack := encodeScriptNum s :: sBase, altStack := a1, ip := 7 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h8 := step1_pick { st0 with stack := encodeScriptNum 3 :: encodeScriptNum s :: sBase, altStack := a1, ip := 8 } 3 (encodeScriptNum x1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h9 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum s :: sBase, altStack := a1, ip := 9 } s x1 sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h10 := step1_toAltStack { st0 with stack := encodeScriptNum y1 :: sBase, altStack := a1, ip := 10 } (encodeScriptNum y1) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a2 := encodeScriptNum y1 :: a1
  have h11 := step1_dup { st0 with stack := sBase, altStack := a2, ip := 11 } (encodeScriptNum s) base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h12 := step1_smallInt { st0 with stack := encodeScriptNum s :: sBase, altStack := a2, ip := 12 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h13 := step1_pick { st0 with stack := encodeScriptNum 4 :: encodeScriptNum s :: sBase, altStack := a2, ip := 13 } 4 (encodeScriptNum x2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h14 := step1_dup { st0 with stack := encodeScriptNum x2 :: encodeScriptNum s :: sBase, altStack := a2, ip := 14 } (encodeScriptNum x2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum x2 :: encodeScriptNum s :: sBase, altStack := a2, ip := 15 } x2 x2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h16 := step1_add { st0 with stack := encodeScriptNum (x2 + x2) :: encodeScriptNum s :: sBase, altStack := a2, ip := 16 } s (x2 + x2) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show s + (x2 + x2) = y2 by omega] at h16
  have h17 := step1_push { st0 with stack := encodeScriptNum y2 :: sBase, altStack := a2, ip := 17 } (.direct 1) (ByteArray.mk #[0x58]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  let a4 := encodeScriptNum y3 :: encodeScriptNum y2 :: a2
  have h18 := invoke_spec_fn cert_v2_fn88_P2_DIAG_PART1
    { st0 with stack := ByteArray.mk #[0x58] :: encodeScriptNum y2 :: sBase, altStack := a2, ip := 18 }
    (ByteArray.mk #[0x58]) v2FnBody_88 (encodeScriptNum y2 :: sBase) (encodeScriptNum y4 :: sBase) a4 fnOut 39
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_88) decode_v2FnBody_88
    ⟨hcfg, htbl, rfl, rfl, encodeScriptNum y2, s, x3, x4, encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2,
     encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest, by omega, by omega, h3l, by omega, h4l, by omega, hpk3, rfl, rfl, rfl⟩
  have h19 := step1_push { st0 with stack := encodeScriptNum y4 :: sBase, altStack := a4, ip := 19 } (.direct 1) (ByteArray.mk #[0x5a]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  let a6 := encodeScriptNum y5 :: encodeScriptNum y4 :: a4
  have h20 := invoke_spec_fn cert_v2_fn90_P2_DIAG_PART2
    { st0 with stack := ByteArray.mk #[0x5a] :: encodeScriptNum y4 :: sBase, altStack := a4, ip := 20 }
    (ByteArray.mk #[0x5a]) v2FnBody_90 (encodeScriptNum y4 :: sBase) (encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase) a6 fnOut 42
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_90) decode_v2FnBody_90
    ⟨hcfg, htbl, rfl, rfl, encodeScriptNum y4, s, x5, x6, encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2, encodeScriptNum x3, encodeScriptNum x4,
     encodeScriptNum x7 :: rest, by omega, by omega, h5l, by omega, h6l, by omega, hpk5, rfl, rfl, rfl⟩
  have h21 := step1_smallInt { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 21 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h22 := step1_mul { st0 with stack := encodeScriptNum 3 :: encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 22 } P_PACKED 3 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 3 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h23 := step1_add { st0 with stack := encodeScriptNum (P_PACKED * 3) :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 23 } (s - x6 * 3) (P_PACKED * 3) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h24 := step1_toAltStack { st0 with stack := encodeScriptNum y6 :: sBase, altStack := a6, ip := 24 } (encodeScriptNum y6) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a7 := encodeScriptNum y6 :: a6
  have h25 := step1_smallInt { st0 with stack := sBase, altStack := a7, ip := 25 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := step1_pick { st0 with stack := encodeScriptNum 8 :: sBase, altStack := a7, ip := 26 } 8 (encodeScriptNum x7) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h27 := step1_smallInt { st0 with stack := encodeScriptNum x7 :: sBase, altStack := a7, ip := 27 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h28 := step1_mul { st0 with stack := encodeScriptNum 4 :: encodeScriptNum x7 :: sBase, altStack := a7, ip := 28 } x7 4 sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 4 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h29 := step1_sub { st0 with stack := encodeScriptNum (x7 * 4) :: sBase, altStack := a7, ip := 29 } s (x7 * 4) base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h30 := step1_push { st0 with stack := encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 30 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h31 := invoke_spec_fn cert_v2_fn17_P_PK
    { st0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 31 }
    (ByteArray.mk #[0x11]) v2FnBody_17 (encodeScriptNum (s - x7 * 4) :: base)
    (encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base) a7 fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h32 := step1_smallInt { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 32 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h33 := step1_mul { st0 with stack := encodeScriptNum 4 :: encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 33 } P_PACKED 4 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 4 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h34 := step1_add { st0 with stack := encodeScriptNum (P_PACKED * 4) :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 34 } (s - x7 * 4) (P_PACKED * 4) base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h35 := step1_push { st0 with stack := encodeScriptNum y7 :: base, altStack := a7, ip := 35 } (.direct 1) (ByteArray.mk #[0x48]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h36 := invoke_spec_fn cert_v2_fn72_ALT_SWAP_DROP8
    { st0 with stack := ByteArray.mk #[0x48] :: encodeScriptNum y7 :: base, altStack := a7, ip := 36 }
    (ByteArray.mk #[0x48]) v2FnBody_72 (encodeScriptNum y7 :: base)
    (encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 ::
     encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest) altOut fnOut 13
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_72) decode_v2FnBody_72
    ⟨rfl, rfl, encodeScriptNum y7, encodeScriptNum y6, encodeScriptNum y5, encodeScriptNum y4, encodeScriptNum y3, encodeScriptNum y2, encodeScriptNum y1, encodeScriptNum y0,
     encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2, encodeScriptNum x3, encodeScriptNum x4, encodeScriptNum x5, encodeScriptNum x6, encodeScriptNum x7, rest, rfl, rfl, rfl⟩
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14) h15) h16) h17) h18) h19
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h20 h21) h22) h23) h24) h25) h26) h27) h28) h29
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h30 h31) h32) h33) h34) h35) h36
  exact runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3

def v2FnOps_110 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opToAltStack,
    .opDup, .opSmallInt 3, .opPick, .opAdd, .opSmallInt 6, .opInvoke, .opToAltStack,
    .opDup, .opSmallInt 4, .opPick, .opDup, .opAdd, .opAdd, .opSmallInt 6, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .opSmallInt 6, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x24]), .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opToAltStack,
    .opSmallInt 8, .opPick, .opSmallInt 4, .opMul, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x30]), .opMul, .opAdd, .opSmallInt 6, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke]
theorem decode_v2FnBody_110 : decodeBytecode v2FnBody_110 = some v2FnOps_110 :=
  decode_of_list_eq v2FnBody_110 v2FnOps_110 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_110 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6e]) = some v2FnBody_110 := rfl

/-- **Certified `v2FnBody_110` (`P2_INT_MAT_CANON`, 57 B):** full width-8 Poseidon2 internal matrix `M_I`
    with canonical `CANON17` reduction on every lane, composing `91`, `88`, `90`, `17`, `6` (6×), and `72`! -/
theorem cert_v2_fn110_P2_INT_MAT_CANON :
    FnSpec v2FnOps_110 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 313 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 65);
        0 ≤ x0 ∧ x0 < B ∧ 0 ≤ x1 ∧ x1 < B ∧ 0 ≤ x2 ∧ x2 < B ∧ 0 ≤ x3 ∧ x3 < B ∧
        0 ≤ x4 ∧ x4 < B ∧ 0 ≤ x5 ∧ x5 < B ∧ 0 ≤ x6 ∧ x6 < B ∧ 0 ≤ x7 ∧ x7 < B ∧
        let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
        IsPack17 (s - 2 * x0 + P_PACKED * 24) ∧ IsPack17 (s + x1) ∧ IsPack17 (s + 2 * x2) ∧
        IsPack17 (s + x3 * inv2) ∧ IsPack17 (s + x4 * 3) ∧ IsPack17 (s + x5 * negInv2) ∧
        IsPack17 (s - x6 * 3 + P_PACKED * 36) ∧ IsPack17 (s - x7 * 4 + P_PACKED * 48) ∧
        let (y0, y1, y2, y3, y4, y5, y6, y7) := p2IntMatCanon x0 x1 x2 x3 x4 x5 x6 x7
        sin = encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest ∧
        sout = encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 ::
               encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h, h7l, h7h,
     hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 65)
  have hB70 : 16 * B < Int.ofNat (256 ^ 70) := by decide
  have hPP : 0 ≤ P_PACKED ∧ P_PACKED < B := ⟨by decide, by decide⟩
  have hB85 : 128 * B < Int.ofNat (256 ^ 85) := by decide
  have hfit : ∀ z : Int, -128 * B < z → z < 128 * B → FitsNum z := fun z h1 h2 => fitsNum_signed_85 z (by omega) (by omega)
  have h36 : encodeScriptNum (Int.ofNat 36) = ByteArray.mk #[0x24] := encodeScriptNum_of_pos_bytes 36 [0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] := encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlk6 := v2FnLookup_of_hasTable htbl v2FnLookup_6
  have hlk17 : fnLookup fnOut (ByteArray.mk #[0x11]) = some v2FnBody_17 :=
    v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  -- Helper to invoke `6` (`CANON17`) given `IsPack17 v`
  have invokeCanon : ∀ (v : Int) (ip : Nat) (stk aStk : List ByteArray),
      IsPack17 v → (hip : ip < v2FnOps_110.size) → v2FnOps_110[ip]'hip = .opInvoke →
      RunsTo (1 + 23)
        { ops := v2FnOps_110, ip := ip, codeSep := cs, stack := encodeScriptNum 6 :: encodeScriptNum v :: stk, altStack := aStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_110, ip := ip + 1, codeSep := cs, stack := encodeScriptNum (canon17Int v) :: stk, altStack := aStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    fun v ip stk aStk ⟨a0, a1, a2, ha0, ha1, ha2, haEq⟩ hip hop => by
      have hce : canon17Int v = pack17 ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
        unfold canon17Int; rw [haEq, unpack17EF3_of_slots a0 a1 a2 ha0 ha1 ha2]
      exact invoke_spec_fn cert_v2_fn6_CANON17
        { ops := v2FnOps_110, ip := ip, codeSep := cs, stack := encodeScriptNum 6 :: encodeScriptNum v :: stk, altStack := aStk, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        (encodeScriptNum 6) v2FnBody_6 (encodeScriptNum v :: stk) (encodeScriptNum (canon17Int v) :: stk) aStk fnOut 23
        rfl hact hip hop rfl hlk6 decode_v2FnBody_6 ⟨hcfg, rfl, rfl, rfl, a0, a1, a2, stk, ha0, ha1, ha2, by rw [haEq], by rw [hce]⟩
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  let y0 := canon17Int (s - 2 * x0 + P_PACKED * 24)
  let y1 := canon17Int (s + x1)
  let y2 := canon17Int (s + 2 * x2)
  let y3 := canon17Int (s + x3 * inv2)
  let y4 := canon17Int (s + x4 * 3)
  let y5 := canon17Int (s + x5 * negInv2)
  let y6 := canon17Int (s - x6 * 3 + P_PACKED * 36)
  let y7 := canon17Int (s - x7 * 4 + P_PACKED * 48)
  let base := encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 :: encodeScriptNum x3 ::
              encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest
  let sBase := encodeScriptNum s :: base
  let st0 : VmState := { ops := v2FnOps_110, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x5b]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_v2_fn91_P2_SUM8_DIAG0
    { st0 with stack := ByteArray.mk #[0x5b] :: base, ip := 1 }
    (ByteArray.mk #[0x5b]) v2FnBody_91 base (encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase) altOut fnOut 31
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_91) decode_v2FnBody_91
    ⟨hcfg, htbl, rfl, rfl, rfl, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     h0l, by omega, h1l, by omega, h2l, by omega, h3l, by omega, h4l, by omega, h5l, by omega, h6l, by omega, h7l, by omega, rfl, rfl⟩
  have h2 := step1_push { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 2 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide); rw [← encodeScriptNum_24] at h2
  have h3 := step1_mul { st0 with stack := encodeScriptNum (Int.ofNat 24) :: encodeScriptNum P_PACKED :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 3 } P_PACKED 24 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 24 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h4 := step1_add { st0 with stack := encodeScriptNum (P_PACKED * 24) :: encodeScriptNum (s - 2 * x0) :: sBase, ip := 4 } (s - 2 * x0) (P_PACKED * 24) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum (s - 2 * x0 + P_PACKED * 24) :: sBase, ip := 5 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := invokeCanon (s - 2 * x0 + P_PACKED * 24) 6 sBase altOut hp0 (by decide) rfl
  have h7 := step1_toAltStack { st0 with stack := encodeScriptNum y0 :: sBase, ip := 7 } (encodeScriptNum y0) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a1 := encodeScriptNum y0 :: altOut
  have h8 := step1_dup { st0 with stack := sBase, altStack := a1, ip := 8 } (encodeScriptNum s) base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h9 := step1_smallInt { st0 with stack := encodeScriptNum s :: sBase, altStack := a1, ip := 9 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h10 := step1_pick { st0 with stack := encodeScriptNum 3 :: encodeScriptNum s :: sBase, altStack := a1, ip := 10 } 3 (encodeScriptNum x1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h11 := step1_add { st0 with stack := encodeScriptNum x1 :: encodeScriptNum s :: sBase, altStack := a1, ip := 11 } s x1 sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h12 := step1_smallInt { st0 with stack := encodeScriptNum (s + x1) :: sBase, altStack := a1, ip := 12 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h13 := invokeCanon (s + x1) 13 sBase a1 hp1 (by decide) rfl
  have h14 := step1_toAltStack { st0 with stack := encodeScriptNum y1 :: sBase, altStack := a1, ip := 14 } (encodeScriptNum y1) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a2 := encodeScriptNum y1 :: a1
  have h15 := step1_dup { st0 with stack := sBase, altStack := a2, ip := 15 } (encodeScriptNum s) base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h16 := step1_smallInt { st0 with stack := encodeScriptNum s :: sBase, altStack := a2, ip := 16 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h17 := step1_pick { st0 with stack := encodeScriptNum 4 :: encodeScriptNum s :: sBase, altStack := a2, ip := 17 } 4 (encodeScriptNum x2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h18 := step1_dup { st0 with stack := encodeScriptNum x2 :: encodeScriptNum s :: sBase, altStack := a2, ip := 18 } (encodeScriptNum x2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h19 := step1_add { st0 with stack := encodeScriptNum x2 :: encodeScriptNum x2 :: encodeScriptNum s :: sBase, altStack := a2, ip := 19 } x2 x2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h20 := step1_add { st0 with stack := encodeScriptNum (x2 + x2) :: encodeScriptNum s :: sBase, altStack := a2, ip := 20 } s (x2 + x2) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show s + (x2 + x2) = s + 2 * x2 by omega] at h20
  have h21 := step1_smallInt { st0 with stack := encodeScriptNum (s + 2 * x2) :: sBase, altStack := a2, ip := 21 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h22 := invokeCanon (s + 2 * x2) 22 sBase a2 hp2 (by decide) rfl
  have h23 := step1_push { st0 with stack := encodeScriptNum y2 :: sBase, altStack := a2, ip := 23 } (.direct 1) (ByteArray.mk #[0x58]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  let a4 := encodeScriptNum y3 :: encodeScriptNum y2 :: a2
  have h24 := invoke_spec_fn cert_v2_fn88_P2_DIAG_PART1
    { st0 with stack := ByteArray.mk #[0x58] :: encodeScriptNum y2 :: sBase, altStack := a2, ip := 24 }
    (ByteArray.mk #[0x58]) v2FnBody_88 (encodeScriptNum y2 :: sBase) (encodeScriptNum (s + x4 * 3) :: sBase) a4 fnOut 39
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_88) decode_v2FnBody_88
    ⟨hcfg, htbl, rfl, rfl, encodeScriptNum y2, s, x3, x4, encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2,
     encodeScriptNum x5 :: encodeScriptNum x6 :: encodeScriptNum x7 :: rest, by omega, by omega, h3l, by omega, h4l, by omega, hp3, rfl, rfl, rfl⟩
  have h25 := step1_smallInt { st0 with stack := encodeScriptNum (s + x4 * 3) :: sBase, altStack := a4, ip := 25 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := invokeCanon (s + x4 * 3) 26 sBase a4 hp4 (by decide) rfl
  have h27 := step1_push { st0 with stack := encodeScriptNum y4 :: sBase, altStack := a4, ip := 27 } (.direct 1) (ByteArray.mk #[0x5a]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  let a6 := encodeScriptNum y5 :: encodeScriptNum y4 :: a4
  have h28 := invoke_spec_fn cert_v2_fn90_P2_DIAG_PART2
    { st0 with stack := ByteArray.mk #[0x5a] :: encodeScriptNum y4 :: sBase, altStack := a4, ip := 28 }
    (ByteArray.mk #[0x5a]) v2FnBody_90 (encodeScriptNum y4 :: sBase) (encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase) a6 fnOut 42
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_90) decode_v2FnBody_90
    ⟨hcfg, htbl, rfl, rfl, encodeScriptNum y4, s, x5, x6, encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2, encodeScriptNum x3, encodeScriptNum x4,
     encodeScriptNum x7 :: rest, by omega, by omega, h5l, by omega, h6l, by omega, hp5, rfl, rfl, rfl⟩
  have h29 := step1_push { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 29 } (.direct 1) (ByteArray.mk #[0x24]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide); rw [← h36] at h29
  have h30 := step1_mul { st0 with stack := encodeScriptNum (Int.ofNat 36) :: encodeScriptNum P_PACKED :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 30 } P_PACKED 36 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 36 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h31 := step1_add { st0 with stack := encodeScriptNum (P_PACKED * 36) :: encodeScriptNum (s - x6 * 3) :: sBase, altStack := a6, ip := 31 } (s - x6 * 3) (P_PACKED * 36) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h32 := step1_smallInt { st0 with stack := encodeScriptNum (s - x6 * 3 + P_PACKED * 36) :: sBase, altStack := a6, ip := 32 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h33 := invokeCanon (s - x6 * 3 + P_PACKED * 36) 33 sBase a6 hp6 (by decide) rfl
  have h34 := step1_toAltStack { st0 with stack := encodeScriptNum y6 :: sBase, altStack := a6, ip := 34 } (encodeScriptNum y6) sBase rfl hact (by dsimp [st0]; decide) rfl rfl
  let a7 := encodeScriptNum y6 :: a6
  have h35 := step1_smallInt { st0 with stack := sBase, altStack := a7, ip := 35 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h36 := step1_pick { st0 with stack := encodeScriptNum 8 :: sBase, altStack := a7, ip := 36 } 8 (encodeScriptNum x7) sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h37 := step1_smallInt { st0 with stack := encodeScriptNum x7 :: sBase, altStack := a7, ip := 37 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h38 := step1_mul { st0 with stack := encodeScriptNum 4 :: encodeScriptNum x7 :: sBase, altStack := a7, ip := 38 } x7 4 sBase rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 4 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h39 := step1_sub { st0 with stack := encodeScriptNum (x7 * 4) :: sBase, altStack := a7, ip := 39 } s (x7 * 4) base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h40 := step1_push { st0 with stack := encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 40 } (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h41 := invoke_spec_fn cert_v2_fn17_P_PK
    { st0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 41 }
    (ByteArray.mk #[0x11]) v2FnBody_17 (encodeScriptNum (s - x7 * 4) :: base)
    (encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base) a7 fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h42 := step1_push { st0 with stack := encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 42 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide); rw [← h48] at h42
  have h43 := step1_mul { st0 with stack := encodeScriptNum (Int.ofNat 48) :: encodeScriptNum P_PACKED :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 43 } P_PACKED 48 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (fitsNum_small 48 (by decide)) (hfit _ (by omega) (by omega)) rfl
  have h44 := step1_add { st0 with stack := encodeScriptNum (P_PACKED * 48) :: encodeScriptNum (s - x7 * 4) :: base, altStack := a7, ip := 44 } (s - x7 * 4) (P_PACKED * 48) base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h45 := step1_smallInt { st0 with stack := encodeScriptNum (s - x7 * 4 + P_PACKED * 48) :: base, altStack := a7, ip := 45 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h46 := invokeCanon (s - x7 * 4 + P_PACKED * 48) 46 base a7 hp7 (by decide) rfl
  have h47 := step1_push { st0 with stack := encodeScriptNum y7 :: base, altStack := a7, ip := 47 } (.direct 1) (ByteArray.mk #[0x48]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h48' := invoke_spec_fn cert_v2_fn72_ALT_SWAP_DROP8
    { st0 with stack := ByteArray.mk #[0x48] :: encodeScriptNum y7 :: base, altStack := a7, ip := 48 }
    (ByteArray.mk #[0x48]) v2FnBody_72 (encodeScriptNum y7 :: base)
    (encodeScriptNum y0 :: encodeScriptNum y1 :: encodeScriptNum y2 :: encodeScriptNum y3 ::
     encodeScriptNum y4 :: encodeScriptNum y5 :: encodeScriptNum y6 :: encodeScriptNum y7 :: rest) altOut fnOut 13
    rfl hact (by dsimp [st0]; decide) rfl rfl (v2FnLookup_of_hasTable htbl v2FnLookup_72) decode_v2FnBody_72
    ⟨rfl, rfl, encodeScriptNum y7, encodeScriptNum y6, encodeScriptNum y5, encodeScriptNum y4, encodeScriptNum y3, encodeScriptNum y2, encodeScriptNum y1, encodeScriptNum y0,
     encodeScriptNum x0, encodeScriptNum x1, encodeScriptNum x2, encodeScriptNum x3, encodeScriptNum x4, encodeScriptNum x5, encodeScriptNum x6, encodeScriptNum x7, rest, rfl, rfl, rfl⟩
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14) h15) h16) h17) h18) h19
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h20 h21) h22) h23) h24) h25) h26) h27) h28) h29
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h30 h31) h32) h33) h34) h35) h36) h37) h38) h39
  have g4 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h40 h41) h42) h43) h44) h45) h46) h47) h48'
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3) g4

def v2FnOps_94 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x2d]), .opMul,
    .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke,
    .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 8, .opPick, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke,
    .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke,
    .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke,
    .opSwap, .opRot, .opSmallInt 3, .opRoll]
theorem decode_v2FnBody_94 : decodeBytecode v2FnBody_94 = some v2FnOps_94 :=
  decode_of_list_eq v2FnBody_94 v2FnOps_94 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_94 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5e]) = some v2FnBody_94 := rfl

/-- **Certified `v2FnBody_94` (`LAGRANGE_BLOCK`, 56 B):** 4-point cyclic degree-4 Lagrange interpolation
    composing `52` (`LAGRANGE_LIN`) 4× and `26` (`ROLL7_3`)! -/
theorem cert_v2_fn94_LAGRANGE_BLOCK :
    FnSpec v2FnOps_94 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 132 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 75);
        -B < x0 ∧ x0 < B ∧ -B < x1 ∧ x1 < B ∧ -B < x2 ∧ x2 < B ∧ -B < x3 ∧ x3 < B ∧ -B < x4 ∧ x4 < B ∧
        let z := x4 * 45
        sin = encodeScriptNum x4 :: encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x0 :: rest ∧
        sout = encodeScriptNum (lagrangeLin x0 x1 x2 x3 z) ::
               encodeScriptNum (lagrangeLin x1 x2 x3 x0 z) ::
               encodeScriptNum (lagrangeLin x2 x3 x0 x1 z) ::
               encodeScriptNum (lagrangeLin x3 x0 x1 x2 z) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x0, x1, x2, x3, x4, rest, h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 75)
  have hB80 : 64 * B < Int.ofNat (256 ^ 80) := by decide
  have hB85 : Int.ofNat (256 ^ 80) < Int.ofNat (256 ^ 85) := by decide
  have h45 : encodeScriptNum (Int.ofNat 45) = ByteArray.mk #[0x2d] := encodeScriptNum_of_pos_bytes 45 [0x2d] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  let z := x4 * 45
  let L0 := encodeScriptNum (lagrangeLin x0 x1 x2 x3 z)
  let L1 := encodeScriptNum (lagrangeLin x1 x2 x3 x0 z)
  let L2 := encodeScriptNum (lagrangeLin x2 x3 x0 x1 z)
  let L3 := encodeScriptNum (lagrangeLin x3 x0 x1 x2 z)
  let e0 := encodeScriptNum x0; let e1 := encodeScriptNum x1; let e2 := encodeScriptNum x2; let e3 := encodeScriptNum x3; let ez := encodeScriptNum z
  have hlk52 := v2FnLookup_of_hasTable htbl v2FnLookup_52
  have hlk26 := v2FnLookup_of_hasTable htbl v2FnLookup_26
  let s0 : VmState := { ops := v2FnOps_94, ip := 0, codeSep := cs, stack := encodeScriptNum x4 :: e3 :: e2 :: e1 :: e0 :: rest, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x2d]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide); rw [← h45] at h0
  have h1 := step1_mul { s0 with stack := encodeScriptNum (Int.ofNat 45) :: encodeScriptNum x4 :: e3 :: e2 :: e1 :: e0 :: rest, ip := 1 } x4 45 _ rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_signed_85 _ (by omega) (by omega)) (fitsNum_small 45 (by decide)) (fitsNum_signed_85 _ (by omega) (by omega)) rfl
  let base := ez :: e3 :: e2 :: e1 :: e0 :: rest
  -- Round 1: pick e0, e1, e2, e3, ez -> L0
  have h2 := step1_smallInt { s0 with stack := base, ip := 2 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_pick { s0 with stack := encodeScriptNum 4 :: base, ip := 3 } 4 e0 base rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h4 := step1_smallInt { s0 with stack := e0 :: base, ip := 4 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h5 := step1_pick { s0 with stack := encodeScriptNum 4 :: e0 :: base, ip := 5 } 4 e1 (e0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h6 := step1_smallInt { s0 with stack := e1 :: e0 :: base, ip := 6 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := step1_pick { s0 with stack := encodeScriptNum 4 :: e1 :: e0 :: base, ip := 7 } 4 e2 (e1 :: e0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h8 := step1_smallInt { s0 with stack := e2 :: e1 :: e0 :: base, ip := 8 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_pick { s0 with stack := encodeScriptNum 4 :: e2 :: e1 :: e0 :: base, ip := 9 } 4 e3 (e2 :: e1 :: e0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h10 := step1_smallInt { s0 with stack := e3 :: e2 :: e1 :: e0 :: base, ip := 10 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h11 := step1_pick { s0 with stack := encodeScriptNum 4 :: e3 :: e2 :: e1 :: e0 :: base, ip := 11 } 4 ez (e3 :: e2 :: e1 :: e0 :: base) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h12 := step1_push { s0 with stack := ez :: e3 :: e2 :: e1 :: e0 :: base, ip := 12 } (.direct 1) (ByteArray.mk #[0x34]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_v2_fn52_LAGRANGE_LIN
    { s0 with stack := ByteArray.mk #[0x34] :: ez :: e3 :: e2 :: e1 :: e0 :: base, ip := 13 }
    (ByteArray.mk #[0x34]) v2FnBody_52 (ez :: e3 :: e2 :: e1 :: e0 :: base) (L0 :: base) altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk52 decode_v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, x3, z, base, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
  -- Round 2: pick e1, e2, e3, e0, ez -> L1
  let b1 := L0 :: base
  have h14 := step1_smallInt { s0 with stack := b1, ip := 14 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h15 := step1_pick { s0 with stack := encodeScriptNum 4 :: b1, ip := 15 } 4 e1 b1 rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h16 := step1_smallInt { s0 with stack := e1 :: b1, ip := 16 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h17 := step1_pick { s0 with stack := encodeScriptNum 4 :: e1 :: b1, ip := 17 } 4 e2 (e1 :: b1) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h18 := step1_smallInt { s0 with stack := e2 :: e1 :: b1, ip := 18 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h19 := step1_pick { s0 with stack := encodeScriptNum 4 :: e2 :: e1 :: b1, ip := 19 } 4 e3 (e2 :: e1 :: b1) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h20 := step1_smallInt { s0 with stack := e3 :: e2 :: e1 :: b1, ip := 20 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h21 := step1_pick { s0 with stack := encodeScriptNum 8 :: e3 :: e2 :: e1 :: b1, ip := 21 } 8 e0 (e3 :: e2 :: e1 :: b1) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h22 := step1_smallInt { s0 with stack := e0 :: e3 :: e2 :: e1 :: b1, ip := 22 } 5 rfl hact (by dsimp [s0]; decide) rfl
  have h23 := step1_pick { s0 with stack := encodeScriptNum 5 :: e0 :: e3 :: e2 :: e1 :: b1, ip := 23 } 5 ez (e0 :: e3 :: e2 :: e1 :: b1) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h24 := step1_push { s0 with stack := ez :: e0 :: e3 :: e2 :: e1 :: b1, ip := 24 } (.direct 1) (ByteArray.mk #[0x34]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h25 := invoke_spec_fn cert_v2_fn52_LAGRANGE_LIN
    { s0 with stack := ByteArray.mk #[0x34] :: ez :: e0 :: e3 :: e2 :: e1 :: b1, ip := 25 }
    (ByteArray.mk #[0x34]) v2FnBody_52 (ez :: e0 :: e3 :: e2 :: e1 :: b1) (L1 :: b1) altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk52 decode_v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x1, x2, x3, x0, z, b1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
  -- Round 3: pick e2, e3, e0, e1, ez -> L2
  let b2 := L1 :: b1
  have h26 := step1_smallInt { s0 with stack := b2, ip := 26 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h27 := step1_pick { s0 with stack := encodeScriptNum 4 :: b2, ip := 27 } 4 e2 b2 rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h28 := step1_smallInt { s0 with stack := e2 :: b2, ip := 28 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h29 := step1_pick { s0 with stack := encodeScriptNum 4 :: e2 :: b2, ip := 29 } 4 e3 (e2 :: b2) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h30 := step1_smallInt { s0 with stack := e3 :: e2 :: b2, ip := 30 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h31 := step1_pick { s0 with stack := encodeScriptNum 8 :: e3 :: e2 :: b2, ip := 31 } 8 e0 (e3 :: e2 :: b2) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h32 := step1_smallInt { s0 with stack := e0 :: e3 :: e2 :: b2, ip := 32 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h33 := step1_pick { s0 with stack := encodeScriptNum 8 :: e0 :: e3 :: e2 :: b2, ip := 33 } 8 e1 (e0 :: e3 :: e2 :: b2) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h34 := step1_smallInt { s0 with stack := e1 :: e0 :: e3 :: e2 :: b2, ip := 34 } 6 rfl hact (by dsimp [s0]; decide) rfl
  have h35 := step1_pick { s0 with stack := encodeScriptNum 6 :: e1 :: e0 :: e3 :: e2 :: b2, ip := 35 } 6 ez (e1 :: e0 :: e3 :: e2 :: b2) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h36 := step1_push { s0 with stack := ez :: e1 :: e0 :: e3 :: e2 :: b2, ip := 36 } (.direct 1) (ByteArray.mk #[0x34]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h37 := invoke_spec_fn cert_v2_fn52_LAGRANGE_LIN
    { s0 with stack := ByteArray.mk #[0x34] :: ez :: e1 :: e0 :: e3 :: e2 :: b2, ip := 37 }
    (ByteArray.mk #[0x34]) v2FnBody_52 (ez :: e1 :: e0 :: e3 :: e2 :: b2) (L2 :: b2) altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk52 decode_v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x2, x3, x0, x1, z, b2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
  -- Round 4: consume e3, e0, e1, e2, ez -> L3, reorder L0..L3
  let b3 := L2 :: b2
  have h38 := step1_smallInt { s0 with stack := b3, ip := 38 } 4 rfl hact (by dsimp [s0]; decide) rfl
  have h39 := step1_roll { s0 with stack := encodeScriptNum 4 :: b3, ip := 39 } 4 e3 b3 (L2 :: L1 :: L0 :: ez :: e2 :: e1 :: e0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h40 := step1_push { s0 with stack := e3 :: L2 :: L1 :: L0 :: ez :: e2 :: e1 :: e0 :: rest, ip := 40 } (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h41 := invoke_spec_fn cert_v2_fn26_ROLL7_3
    { s0 with stack := ByteArray.mk #[0x1a] :: e3 :: L2 :: L1 :: L0 :: ez :: e2 :: e1 :: e0 :: rest, ip := 41 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 (e3 :: L2 :: L1 :: L0 :: ez :: e2 :: e1 :: e0 :: rest)
    (e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: ez :: rest) altOut fnOut 6
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk26 decode_v2FnBody_26
    ⟨hcfg, rfl, rfl, rfl, e3, L2, L1, L0, ez, e2, e1, e0, rest, rfl, rfl⟩
  have h42 := step1_smallInt { s0 with stack := e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: ez :: rest, ip := 42 } 7 rfl hact (by dsimp [s0]; decide) rfl
  have h43 := step1_roll { s0 with stack := encodeScriptNum 7 :: e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: ez :: rest, ip := 43 } 7 ez _ (e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h44 := step1_push { s0 with stack := ez :: e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: rest, ip := 44 } (.direct 1) (ByteArray.mk #[0x34]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h45 := invoke_spec_fn cert_v2_fn52_LAGRANGE_LIN
    { s0 with stack := ByteArray.mk #[0x34] :: ez :: e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: rest, ip := 45 }
    (ByteArray.mk #[0x34]) v2FnBody_52 (ez :: e2 :: e1 :: e0 :: e3 :: L2 :: L1 :: L0 :: rest) (L3 :: L2 :: L1 :: L0 :: rest) altOut fnOut 19
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk52 decode_v2FnBody_52
    ⟨hcfg, rfl, rfl, rfl, x3, x0, x1, x2, z, L2 :: L1 :: L0 :: rest, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩
  have h46 := step1_swap { s0 with stack := L3 :: L2 :: L1 :: L0 :: rest, ip := 46 } L3 L2 (L1 :: L0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h47 := step1_rot { s0 with stack := L2 :: L3 :: L1 :: L0 :: rest, ip := 47 } L2 L3 L1 (L0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h48 := step1_smallInt { s0 with stack := L1 :: L2 :: L3 :: L0 :: rest, ip := 48 } 3 rfl hact (by dsimp [s0]; decide) rfl
  have h49 := step1_roll { s0 with stack := encodeScriptNum 3 :: L1 :: L2 :: L3 :: L0 :: rest, ip := 49 } 3 L0 (L1 :: L2 :: L3 :: L0 :: rest) (L1 :: L2 :: L3 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h26 h27) h28) h29) h30) h31) h32) h33) h34) h35) h36) h37
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h38 h39) h40) h41) h42) h43) h44) h45) h46) h47) h48) h49
  exact runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3

def v2FnOps_106 : Array Opcode :=
  #[.opSmallInt 8, .opPick, .opDup, .opAdd, .opOver, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke,
    .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke,
    .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke,
    .opSmallInt 4, .opPick, .opAdd, .opSmallInt 5, .opPick, .opSub,
    .opSmallInt 8, .opRoll, .opDup, .opAdd, .opSmallInt 5, .opPick, .opAdd, .opSmallInt 12, .opRoll, .opSub,
    .opSmallInt 8, .opRoll, .opDup, .opAdd, .opSmallInt 6, .opPick, .opAdd, .opSmallInt 11, .opRoll, .opSub,
    .opSmallInt 8, .opRoll, .opDup, .opAdd, .opSmallInt 7, .opPick, .opAdd, .opSmallInt 10, .opRoll, .opSub,
    .opSmallInt 8, .opRoll, .opDup, .opAdd, .opSmallInt 8, .opRoll, .opAdd, .opSmallInt 8, .opRoll, .opSub,
    .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll,
    .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opRoll]
theorem decode_v2FnBody_106 : decodeBytecode v2FnBody_106 = some v2FnOps_106 :=
  decode_of_list_eq v2FnBody_106 v2FnOps_106 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_106 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x6a]) = some v2FnBody_106 := rfl

/-- **Certified `v2FnBody_106` (`P2_M8_DIFF`, 77 B):** width-8 Poseidon2 external M8 difference layer
    mapping `[s, x0..x7]` to `[2*x4+s-x0, 2*x5+s-x1, 2*x6+s-x2, 2*x7+s-x3, 2*x0+s-x4, 2*x1+s-x5, 2*x2+s-x6, 2*x3+s-x7]`
    via `56` (`LIN_SUB_2X`, 3×) and `26` (`ROLL7_3`)! -/
theorem cert_v2_fn106_P2_M8_DIFF :
    FnSpec v2FnOps_106 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 103 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s x0 x1 x2 x3 x4 x5 x6 x7 : Int) (rest : List ByteArray),
        let B := Int.ofNat (256 ^ 80);
        -B < s ∧ s < B ∧ -B < x0 ∧ x0 < B ∧ -B < x1 ∧ x1 < B ∧ -B < x2 ∧ x2 < B ∧ -B < x3 ∧ x3 < B ∧
        -B < x4 ∧ x4 < B ∧ -B < x5 ∧ x5 < B ∧ -B < x6 ∧ x6 < B ∧ -B < x7 ∧ x7 < B ∧
        sin = encodeScriptNum s :: encodeScriptNum x0 :: encodeScriptNum x1 :: encodeScriptNum x2 ::
              encodeScriptNum x3 :: encodeScriptNum x4 :: encodeScriptNum x5 :: encodeScriptNum x6 ::
              encodeScriptNum x7 :: rest ∧
        sout = encodeScriptNum (2 * x4 + s - x0) :: encodeScriptNum (2 * x5 + s - x1) ::
               encodeScriptNum (2 * x6 + s - x2) :: encodeScriptNum (2 * x7 + s - x3) ::
               encodeScriptNum (2 * x0 + s - x4) :: encodeScriptNum (2 * x1 + s - x5) ::
               encodeScriptNum (2 * x2 + s - x6) :: encodeScriptNum (2 * x3 + s - x7) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s, x0, x1, x2, x3, x4, x5, x6, x7, rest,
     hsl, hsh, h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h, h7l, h7h, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let B : Int := Int.ofNat (256 ^ 80)
  have hB85 : 16 * B < Int.ofNat (256 ^ 85) := by decide
  have hfit : ∀ z : Int, -16 * B < z → z < 16 * B → FitsNum z := fun z h1 h2 => fitsNum_signed_85 z (by omega) (by omega)
  let es := encodeScriptNum s
  let e0 := encodeScriptNum x0; let e1 := encodeScriptNum x1; let e2 := encodeScriptNum x2; let e3 := encodeScriptNum x3
  let e4 := encodeScriptNum x4; let e5 := encodeScriptNum x5; let e6 := encodeScriptNum x6; let e7 := encodeScriptNum x7
  let y0 := encodeScriptNum (2 * x4 + s - x0); let y1 := encodeScriptNum (2 * x5 + s - x1)
  let y2 := encodeScriptNum (2 * x6 + s - x2); let y3 := encodeScriptNum (2 * x7 + s - x3)
  let y4 := encodeScriptNum (2 * x0 + s - x4); let y5 := encodeScriptNum (2 * x1 + s - x5)
  let y6 := encodeScriptNum (2 * x2 + s - x6); let y7 := encodeScriptNum (2 * x3 + s - x7)
  have hlk56 := v2FnLookup_of_hasTable htbl v2FnLookup_56
  have hlk26 := v2FnLookup_of_hasTable htbl v2FnLookup_26
  let base := es :: e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: rest
  let st0 : VmState := { ops := v2FnOps_106, ip := 0, codeSep := cs, stack := base, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- Compute y7 = 2*x7+s-x3? Wait: 8 PICK picks x7! DUP ADD = 2*x7. OVER = s. 56 INVOKE -> 2*x7+s-x3 = y3, and 2*x6!
  -- Wait: trace 8 PICK on base = [es, e0, e1, e2, e3, e4, e5, e6, e7]: idx 8 is e7!
  -- After 8 PICK DUP ADD OVER: [es, 2*x7, es, e0, e1, e2, e3, e4, e5, e6, e7]
  -- 56 INVOKE: ADD -> (2*x7+s), 5 PICK -> idx 5 is e3! SUB -> (2*x7+s-x3 = y3), 8 PICK DUP ADD -> idx 8 is e6! -> 2*x6!
  have h0 := step1_smallInt st0 8 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_pick { st0 with stack := encodeScriptNum 8 :: base, ip := 1 } 8 e7 base rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h2 := step1_dup { st0 with stack := e7 :: base, ip := 2 } e7 base rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_add { st0 with stack := e7 :: e7 :: base, ip := 3 } x7 x7 base rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show x7 + x7 = 2 * x7 by omega] at h3
  have h4 := step1_over { st0 with stack := encodeScriptNum (2 * x7) :: base, ip := 4 } (encodeScriptNum (2 * x7)) es (e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h5 := step1_push { st0 with stack := es :: encodeScriptNum (2 * x7) :: base, ip := 5 } (.direct 1) (ByteArray.mk #[0x38]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h6 := invoke_spec_fn cert_v2_fn56_LIN_SUB_2X
    { st0 with stack := ByteArray.mk #[0x38] :: es :: encodeScriptNum (2 * x7) :: base, ip := 6 }
    (ByteArray.mk #[0x38]) v2FnBody_56 (es :: encodeScriptNum (2 * x7) :: base)
    (encodeScriptNum (2 * x6) :: y3 :: base) altOut fnOut 8
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk56 decode_v2FnBody_56
    ⟨hcfg, rfl, rfl, rfl, s, 2 * x7, x3, x6, es, e0, e1, e2, e4, e5, e7 :: rest,
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega),
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h7 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x6) :: y3 :: base, ip := 7 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h8 := step1_pick { st0 with stack := encodeScriptNum 2 :: encodeScriptNum (2 * x6) :: y3 :: base, ip := 8 } 2 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have h9 := step1_push { st0 with stack := es :: encodeScriptNum (2 * x6) :: y3 :: base, ip := 9 } (.direct 1) (ByteArray.mk #[0x38]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h10 := invoke_spec_fn cert_v2_fn56_LIN_SUB_2X
    { st0 with stack := ByteArray.mk #[0x38] :: es :: encodeScriptNum (2 * x6) :: y3 :: base, ip := 10 }
    (ByteArray.mk #[0x38]) v2FnBody_56 (es :: encodeScriptNum (2 * x6) :: y3 :: base)
    (encodeScriptNum (2 * x5) :: y2 :: y3 :: base) altOut fnOut 8
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk56 decode_v2FnBody_56
    ⟨hcfg, rfl, rfl, rfl, s, 2 * x6, x2, x5, y3, es, e0, e1, e3, e4, e6 :: e7 :: rest,
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega),
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h11 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x5) :: y2 :: y3 :: base, ip := 11 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h12 := step1_pick { st0 with stack := encodeScriptNum 3 :: encodeScriptNum (2 * x5) :: y2 :: y3 :: base, ip := 12 } 3 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h13 := step1_push { st0 with stack := es :: encodeScriptNum (2 * x5) :: y2 :: y3 :: base, ip := 13 } (.direct 1) (ByteArray.mk #[0x38]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h14 := invoke_spec_fn cert_v2_fn56_LIN_SUB_2X
    { st0 with stack := ByteArray.mk #[0x38] :: es :: encodeScriptNum (2 * x5) :: y2 :: y3 :: base, ip := 14 }
    (ByteArray.mk #[0x38]) v2FnBody_56 (es :: encodeScriptNum (2 * x5) :: y2 :: y3 :: base)
    (encodeScriptNum (2 * x4) :: y1 :: y2 :: y3 :: base) altOut fnOut 8
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk56 decode_v2FnBody_56
    ⟨hcfg, rfl, rfl, rfl, s, 2 * x5, x1, x4, y2, y3, es, e0, e2, e3, e5 :: e6 :: e7 :: rest,
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega),
     hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), hfit _ (by omega) (by omega), rfl, rfl⟩
  have h15 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x4) :: y1 :: y2 :: y3 :: base, ip := 15 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h16 := step1_pick { st0 with stack := encodeScriptNum 4 :: encodeScriptNum (2 * x4) :: y1 :: y2 :: y3 :: base, ip := 16 } 4 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl rfl
  have h17 := step1_add { st0 with stack := es :: encodeScriptNum (2 * x4) :: y1 :: y2 :: y3 :: base, ip := 17 } (2 * x4) s _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h18 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x4 + s) :: y1 :: y2 :: y3 :: base, ip := 18 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h19 := step1_pick { st0 with stack := encodeScriptNum 5 :: encodeScriptNum (2 * x4 + s) :: y1 :: y2 :: y3 :: base, ip := 19 } 5 e0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h20 := step1_sub { st0 with stack := e0 :: encodeScriptNum (2 * x4 + s) :: y1 :: y2 :: y3 :: base, ip := 20 } (2 * x4 + s) x0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  -- Now stack: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: rest
  -- y7 = 2*x3 + s - x7
  let w0 := y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: rest
  have h21 := step1_smallInt { st0 with stack := w0, ip := 21 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h22 := step1_roll { st0 with stack := encodeScriptNum 8 :: w0, ip := 22 } 8 e3 w0 (y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h23 := step1_dup { st0 with stack := e3 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 23 } e3 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h24 := step1_add { st0 with stack := e3 :: e3 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 24 } x3 x3 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show x3 + x3 = 2 * x3 by omega] at h24
  have h25 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x3) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 25 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := step1_pick { st0 with stack := encodeScriptNum 5 :: encodeScriptNum (2 * x3) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 26 } 5 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 5 (by decide)) rfl rfl
  have h27 := step1_add { st0 with stack := es :: encodeScriptNum (2 * x3) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 27 } (2 * x3) s _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h28 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x3 + s) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 28 } 12 rfl hact (by dsimp [st0]; decide) rfl
  have h29 := step1_roll { st0 with stack := encodeScriptNum 12 :: encodeScriptNum (2 * x3 + s) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: e7 :: rest, ip := 29 } 12 e7 _ (encodeScriptNum (2 * x3 + s) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 12 (by decide)) rfl rfl
  have h30 := step1_sub { st0 with stack := e7 :: encodeScriptNum (2 * x3 + s) :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: rest, ip := 30 } (2 * x3 + s) x7 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  -- y6 = 2*x2 + s - x6
  let w1 := y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e2 :: e4 :: e5 :: e6 :: rest
  have h31 := step1_smallInt { st0 with stack := w1, ip := 31 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h32 := step1_roll { st0 with stack := encodeScriptNum 8 :: w1, ip := 32 } 8 e2 w1 (y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h33 := step1_dup { st0 with stack := e2 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 33 } e2 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h34 := step1_add { st0 with stack := e2 :: e2 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 34 } x2 x2 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show x2 + x2 = 2 * x2 by omega] at h34
  have h35 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x2) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 35 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have h36 := step1_pick { st0 with stack := encodeScriptNum 6 :: encodeScriptNum (2 * x2) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 36 } 6 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have h37 := step1_add { st0 with stack := es :: encodeScriptNum (2 * x2) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 37 } (2 * x2) s _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h38 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x2 + s) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 38 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h39 := step1_roll { st0 with stack := encodeScriptNum 11 :: encodeScriptNum (2 * x2 + s) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: e6 :: rest, ip := 39 } 11 e6 _ (encodeScriptNum (2 * x2 + s) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 11 (by decide)) rfl rfl
  have h40 := step1_sub { st0 with stack := e6 :: encodeScriptNum (2 * x2 + s) :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: rest, ip := 40 } (2 * x2 + s) x6 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  -- y5 = 2*x1 + s - x5
  let w2 := y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e1 :: e4 :: e5 :: rest
  have h41 := step1_smallInt { st0 with stack := w2, ip := 41 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h42 := step1_roll { st0 with stack := encodeScriptNum 8 :: w2, ip := 42 } 8 e1 w2 (y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h43 := step1_dup { st0 with stack := e1 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 43 } e1 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h44 := step1_add { st0 with stack := e1 :: e1 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 44 } x1 x1 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show x1 + x1 = 2 * x1 by omega] at h44
  have h45 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x1) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 45 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have h46 := step1_pick { st0 with stack := encodeScriptNum 7 :: encodeScriptNum (2 * x1) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 46 } 7 es _ rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have h47 := step1_add { st0 with stack := es :: encodeScriptNum (2 * x1) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 47 } (2 * x1) s _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h48 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x1 + s) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 48 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h49 := step1_roll { st0 with stack := encodeScriptNum 10 :: encodeScriptNum (2 * x1 + s) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: e5 :: rest, ip := 49 } 10 e5 _ (encodeScriptNum (2 * x1 + s) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 10 (by decide)) rfl rfl
  have h50 := step1_sub { st0 with stack := e5 :: encodeScriptNum (2 * x1 + s) :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: rest, ip := 50 } (2 * x1 + s) x5 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  -- y4 = 2*x0 + s - x4
  let w3 := y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e0 :: e4 :: rest
  have h51 := step1_smallInt { st0 with stack := w3, ip := 51 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h52 := step1_roll { st0 with stack := encodeScriptNum 8 :: w3, ip := 52 } 8 e0 w3 (y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e4 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h53 := step1_dup { st0 with stack := e0 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e4 :: rest, ip := 53 } e0 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h54 := step1_add { st0 with stack := e0 :: e0 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e4 :: rest, ip := 54 } x0 x0 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  rw [show x0 + x0 = 2 * x0 by omega] at h54
  have h55 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x0) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e4 :: rest, ip := 55 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h56 := step1_roll { st0 with stack := encodeScriptNum 8 :: encodeScriptNum (2 * x0) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: es :: e4 :: rest, ip := 56 } 8 es _ (encodeScriptNum (2 * x0) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: e4 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h57 := step1_add { st0 with stack := es :: encodeScriptNum (2 * x0) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: e4 :: rest, ip := 57 } (2 * x0) s _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  have h58 := step1_smallInt { st0 with stack := encodeScriptNum (2 * x0 + s) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: e4 :: rest, ip := 58 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h59 := step1_roll { st0 with stack := encodeScriptNum 8 :: encodeScriptNum (2 * x0 + s) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: e4 :: rest, ip := 59 } 8 e4 _ (encodeScriptNum (2 * x0 + s) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl rfl
  have h60 := step1_sub { st0 with stack := e4 :: encodeScriptNum (2 * x0 + s) :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 60 } (2 * x0 + s) x4 _ rfl hcfg hact (by dsimp [st0]; decide) rfl (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) (hfit _ (by omega) (by omega)) rfl
  -- Permute [y4, y5, y6, y7, y0, y1, y2, y3] -> [y0, y1, y2, y3, y4, y5, y6, y7]
  have h61 := step1_smallInt { st0 with stack := y4 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 61 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h62 := step1_roll { st0 with stack := encodeScriptNum 3 :: y4 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 62 } 3 y7 _ (y4 :: y5 :: y6 :: y0 :: y1 :: y2 :: y3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h63 := step1_smallInt { st0 with stack := y7 :: y4 :: y5 :: y6 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 63 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h64 := step1_roll { st0 with stack := encodeScriptNum 3 :: y7 :: y4 :: y5 :: y6 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 64 } 3 y6 _ (y7 :: y4 :: y5 :: y0 :: y1 :: y2 :: y3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h65 := step1_smallInt { st0 with stack := y6 :: y7 :: y4 :: y5 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 65 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h66 := step1_roll { st0 with stack := encodeScriptNum 3 :: y6 :: y7 :: y4 :: y5 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 66 } 3 y5 _ (y6 :: y7 :: y4 :: y0 :: y1 :: y2 :: y3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h67 := step1_smallInt { st0 with stack := y5 :: y6 :: y7 :: y4 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 67 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h68 := step1_roll { st0 with stack := encodeScriptNum 3 :: y5 :: y6 :: y7 :: y4 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 68 } 3 y4 _ (y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h69 := step1_push { st0 with stack := y4 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 69 } (.direct 1) (ByteArray.mk #[0x1a]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h70 := invoke_spec_fn cert_v2_fn26_ROLL7_3
    { st0 with stack := ByteArray.mk #[0x1a] :: y4 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest, ip := 70 }
    (ByteArray.mk #[0x1a]) v2FnBody_26 (y4 :: y5 :: y6 :: y7 :: y0 :: y1 :: y2 :: y3 :: rest)
    (y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y0 :: rest) altOut fnOut 6
    rfl hact (by dsimp [st0]; decide) rfl rfl hlk26 decode_v2FnBody_26
    ⟨hcfg, rfl, rfl, rfl, y4, y5, y6, y7, y0, y1, y2, y3, rest, rfl, rfl⟩
  have h71 := step1_smallInt { st0 with stack := y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y0 :: rest, ip := 71 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have h72 := step1_roll { st0 with stack := encodeScriptNum 7 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y0 :: rest, ip := 72 } 7 y0 _ (y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 7 (by decide)) rfl rfl
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15) h16) h17) h18) h19) h20
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28) h29) h30
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h31 h32) h33) h34) h35) h36) h37) h38) h39) h40
  have g4 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h41 h42) h43) h44) h45) h46) h47) h48) h49) h50
  have g5 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h51 h52) h53) h54) h55) h56) h57) h58) h59) h60
  have g6 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h61 h62) h63) h64) h65) h66) h67) h68) h69) h70) h71) h72
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3) g4) g5) g6

end CashVM.WhirD13V2Cert
