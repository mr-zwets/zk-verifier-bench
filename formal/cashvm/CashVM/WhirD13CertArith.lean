import CashVM.WhirD13CertBase

/-!
# CashVM.WhirD13CertArith

Direct zero-`sorry` Lean 4 certification of 14 core field, packing, unpacking, and
Goldilocks³ arithmetic `OP_DEFINE` functions extracted directly from the exact shipped
9,877-byte `whir-m1-d13/code/blob1.hex` (`whirD13_blob1`):

- `fnBody_24` (`MUL7_MOD_P`, 6 B) — `x ↦ (7·x) mod P` (compositional call to `fnBody_17`)
- `fnBody_71` (`UNP_F`, 10 B) — 8B unsigned LE decode + canonical `< P` check (`FnSpec` + **`iff`**)
- `fnBody_11` (`UNPF_FAST`, 19 B) — 24B → 3×8B unsigned LE `EF3` triple
- `fnBody_6` (`UNP_EF`, 36 B) — 24B → canonical `< P` `EF3` triple (`FnSpec` + **`iff`**)
- `fnBody_1` (`GET_EF`, 5 B) — compositional `SLICE_24` (`23`) + `UNPF_FAST` (`11`)
- `fnBody_7` (`PICK_GET_EF0`, 4 B) — compositional `PICK` + `GET_EF` (`1`) at offset `0`
- `fnBody_3` (`PK_EF`, 21 B) — canonical `EF3` → 24B LE encoding (exact right-inverse of `UNP_EF`)
- `fnBody_4` (`UNPK_SK`, 49 B) — 51B Kronecker integer → `unpack17` `EF3` triple
- `fnBody_8` (`CANON17`, 57 B) — 51B Kronecker integer → `canon17 v = pack17 (unpack17 v)`
- `fnBody_40` (`SWAP_UNP_EF_PACK17`, 13 B) — compositional `UNP_EF` (`6`) + `pack17`
- `fnBody_2` (`ADDE`, 43 B) — exact `EF3.add a b`
- `fnBody_5` (`SUBE`, 78 B) — exact `EF3.sub a b`
- `fnBody_29` (`MULF`, 42 B) — exact `EF3.scale a s`
- `fnBody_16` (`ONE_M`, 38 B) — exact `EF3.oneMinus a` (compositional calls to `fnBody_17`)

ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

namespace CashVM.WhirD13Cert

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec

/-! ## Shared Arithmetic & Encoding Lemmas -/

theorem tmod_eq_emod_of_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Int.tmod a b = a % b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => omega
  | negSucc m => omega


private theorem foldl_ba_append_toList (init : ByteArray) :
    ∀ (l : List Opcode),
      (l.foldl (fun acc o => acc ++ encodeOpcode o) init).data.toList =
        init.data.toList ++ (l.map (fun o => (encodeOpcode o).data.toList)).flatten
  | [] => by simp
  | o :: os => by
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, foldl_ba_append_toList,
               ba_data_append, Array.toList_append, List.append_assoc]

theorem encodeBytecode_toList (ops : Array Opcode) :
    (encodeBytecode ops).data.toList =
      (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
  unfold encodeBytecode
  rw [← Array.foldl_toList, foldl_ba_append_toList]
  rfl

theorem array_all_of_list_all {α : Type} {p : α → Bool} {xs : Array α}
    (h : xs.toList.all p = true) : xs.all p = true := by
  simpa [List.all_toArray] using h

theorem decode_of_list_eq (body : ByteArray) (ops : Array Opcode)
    (heq : body.data.toList = (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (hcan : ops.all validOpEncoding = true) :
    decodeBytecode body = some ops := by
  have hb : body = encodeBytecode ops := by
    apply ba_ext; apply Array.toList_inj.mp
    rw [encodeBytecode_toList]; exact heq
  rw [hb]
  exact decodeBytecode_encodeBytecode ops hcan

theorem encodeScriptNum_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_51 : encodeScriptNum (Int.ofNat 51) = ByteArray.mk #[0x33] :=
  encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_85 : encodeScriptNum (Int.ofNat 85) = ByteArray.mk #[0x55] :=
  encodeScriptNum_of_pos_bytes 85 [0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_136 : encodeScriptNum (Int.ofNat 136) = ByteArray.mk #[0x88, 0x00] :=
  encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_6676 : encodeScriptNum (Int.ofNat 6676) = ByteArray.mk #[0x14, 0x1a] :=
  encodeScriptNum_of_pos_bytes 6676 [0x14, 0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_9880 : encodeScriptNum (Int.ofNat 9880) = ByteArray.mk #[0x98, 0x26] :=
  encodeScriptNum_of_pos_bytes 9880 [0x98, 0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem two_pow_136_eq_B136 : Int.ofNat (2 ^ 136) = B136 := by decide

theorem pack17_horner (c0 c1 c2 : Int) :
    (c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136) + c0 = pack17 ⟨c0, c1, c2⟩ := by
  have hb : B272 = B136 * B136 := by decide
  rw [two_pow_136_eq_B136]
  unfold pack17
  dsimp only
  rw [hb, Int.add_mul, Int.mul_assoc]
  omega

theorem decode8_props (bs : ByteArray) (hsz : bs.size = 8) :
    let x := decodeScriptNum (bs ++ ByteArray.mk #[0x00])
    0 ≤ x ∧ x < Int.ofNat (256 ^ 8) ∧ FitsNum x ∧ (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
  have hlen : bs.data.toList.length = 8 := hsz
  have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) :=
    decodeScriptNum_append_zero bs
  have hlt : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow bs.data.toList
    rw [hlen] at this; exact this
  have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
    rw [ba_data_append, Array.size_append]; change bs.size + 1 = 9; omega
  refine ⟨?_, ?_, ?_, hcatSz⟩
  · rw [hdec]; exact Int.natCast_nonneg _
  · rw [hdec]; exact Int.ofNat_lt.mpr hlt
  · rw [hdec]; exact fitsNum_small _ (by omega)

/-- Exact 8-byte unsigned LE encoding of any canonical Goldilocks field element `0 ≤ x < P`. -/
def encodeFp8 (x : Int) : ByteArray :=
  ByteArray.mk (encodeNatFixed 8 x.toNat).toArray

theorem fpCanon_toNat_lt_256_8 (x : Int) (hx : FpCanon x) : x.toNat < 256 ^ 8 := by
  have hof : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
  have h1 : Int.ofNat x.toNat < Int.ofNat 18446744069414584321 := by rw [hof]; exact hx.2
  have h2 : x.toNat < 18446744069414584321 := Int.ofNat_lt.mp h1
  have h3 : 18446744069414584321 < 256 ^ 8 := by decide
  omega

theorem pad9_of_fpCanon (x : Int) (hx : FpCanon x) :
    padScriptNum (encodeScriptNum x) 9 = some (ByteArray.mk (encodeNatFixed 9 x.toNat).toArray) := by
  have h256 := fpCanon_toNat_lt_256_8 x hx
  have hlt : x.toNat < 128 * 256 ^ 8 := by omega
  have hof : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx.1
  rw [← hof]
  exact padScriptNum_ofNat_lt_fixed 8 x.toNat hlt

theorem extract8_encodeNatFixed9 (n : Nat) (hn : n < 256 ^ 8) :
    (ByteArray.mk (encodeNatFixed 9 n).toArray).extract 0 8 =
      ByteArray.mk (encodeNatFixed 8 n).toArray := by
  have h9 : encodeNatFixed 9 n = encodeNatFixed 8 n ++ encodeNatFixed 1 0 := by
    simpa using encodeNatFixed_add 8 1 n 0 hn
  have hlen8 : (encodeNatFixed 8 n).length = 8 := encodeNatFixed_length 8 n
  apply ba_ext
  rw [ba_data_extract _ 0 8 (by decide)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, List.drop_zero, Nat.sub_zero, h9]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem encodeFp8_size (x : Int) : (encodeFp8 x).size = 8 := by
  change (encodeNatFixed 8 x.toNat).toArray.size = 8
  rw [List.size_toArray, encodeNatFixed_length]

theorem decode_encodeFp8 (x : Int) (hx : FpCanon x) :
    decodeScriptNum (encodeFp8 x ++ ByteArray.mk #[0x00]) = x := by
  have hlt := fpCanon_toNat_lt_256_8 x hx
  have h9 : encodeNatFixed 9 x.toNat = encodeNatFixed 8 x.toNat ++ [0x00] := by
    simpa [encodeNatFixed] using encodeNatFixed_add 8 1 x.toNat 0 hlt
  have hcat : (encodeFp8 x ++ ByteArray.mk #[0x00]).data.toList = encodeNatFixed 9 x.toNat := by
    unfold encodeFp8
    rw [ba_data_append, Array.toList_append, List.toList_toArray, h9]
  unfold decodeScriptNum
  rw [hcat, decodeScriptNumBytes_encodeNatFixed 8 x.toNat (by omega)]
  exact Int.toNat_of_nonneg hx.1

/-- Exact 24-byte LE encoding of an `EF3` element (`encodeFp8 c0 ++ encodeFp8 c1 ++ encodeFp8 c2`). -/
def encodeEF3_24 (a : EF3) : ByteArray :=
  encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2

theorem encodeEF3_24_size (a : EF3) : (encodeEF3_24 a).size = 24 := by
  change (encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2).data.size = 24
  rw [ba_data_append, ba_data_append, Array.size_append, Array.size_append]
  have h0 := encodeFp8_size a.c0
  have h1 := encodeFp8_size a.c1
  have h2 := encodeFp8_size a.c2
  change (encodeFp8 a.c0).data.size = 8 at h0
  change (encodeFp8 a.c1).data.size = 8 at h1
  change (encodeFp8 a.c2).data.size = 8 at h2
  omega

/-- Decode 24 bytes into an `EF3` triple (exact semantics of `UNPF_FAST` / `UNP_EF`). -/
def decodeEF3_24 (bs : ByteArray) : EF3 :=
  ⟨ decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00]),
    decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00]),
    decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00]) ⟩

theorem decodeEF3_24_encodeEF3_24 (a : EF3) (ha : a.canonical) :
    decodeEF3_24 (encodeEF3_24 a) = a := by
  have h0 := encodeFp8_size a.c0
  have h1 := encodeFp8_size a.c1
  have h2 := encodeFp8_size a.c2
  have hl0 : (encodeFp8 a.c0).data.toList.length = 8 := h0
  have hl1 : (encodeFp8 a.c1).data.toList.length = 8 := h1
  have hl2 : (encodeFp8 a.c2).data.toList.length = 8 := h2
  have ex0 : (encodeEF3_24 a).extract 0 8 = encodeFp8 a.c0 := by
    apply ba_ext; rw [ba_data_extract _ 0 8 (by decide)]; apply Array.toList_inj.mp
    simp only [encodeEF3_24, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero,
               ba_data_append, Array.toList_append, List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have ex1 : (encodeEF3_24 a).extract 8 16 = encodeFp8 a.c1 := by
    apply ba_ext; rw [ba_data_extract _ 8 16 (by decide)]; apply Array.toList_inj.mp
    simp only [encodeEF3_24, Array.toList_extract, List.extract_eq_take_drop,
               ba_data_append, Array.toList_append, List.append_assoc]
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have ex2 : (encodeEF3_24 a).extract 16 24 = encodeFp8 a.c2 := by
    apply ba_ext; rw [ba_data_extract _ 16 24 (by decide)]; apply Array.toList_inj.mp
    simp only [encodeEF3_24, Array.toList_extract, List.extract_eq_take_drop,
               ba_data_append, Array.toList_append]
    rw [List.drop_append_of_le_length (by simp [hl0, hl1]), List.drop_eq_nil_of_le (by simp [hl0, hl1]),
        List.nil_append, List.take_of_length_le (by omega)]
  unfold decodeEF3_24
  rw [ex0, ex1, ex2, decode_encodeFp8 a.c0 ha.1, decode_encodeFp8 a.c1 ha.2.1, decode_encodeFp8 a.c2 ha.2.2]

/-! ## Certified `fnBody_24` (`MUL7_MOD_P`, 6 B) -/

def fnOps_24 : Array Opcode :=
  #[.opSmallInt 7, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opMod]

theorem decode_fnBody_24 : decodeBytecode fnBody_24 = some fnOps_24 := by
  rw [show fnBody_24 = encodeBytecode fnOps_24 by decide]
  exact decodeBytecode_encodeBytecode fnOps_24 (by unfold fnOps_24; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_24` (`MUL7_MOD_P`, 6 B):** multiplies a canonical Goldilocks element by `7` mod `P`. -/
theorem cert_fn24_MUL7_MOD_P :
    FnSpec fnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : Int) (rest : List ByteArray),
        FpCanon x ∧
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum ((x * 7) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, x, rest, hx, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_24, ip := 0, codeSep := cs, stack := encodeScriptNum x :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hfx := fitsNum_canon hx
  have hf7 : FitsNum 7 := fitsNum_small 7 (by decide)
  have hf7x : FitsNum (x * 7) := fitsNum_of_nonneg_lt (Int.mul_nonneg hx.1 (by decide))
    (by have : x * 7 < P * 7 := Int.mul_lt_mul_of_pos_right hx.2 (by decide); exact this) (by decide)
  have hmodEq : Int.tmod (x * 7) P = (x * 7) % P := tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 (by decide)) (by decide)
  have hfMod : FitsNum (Int.tmod (x * 7) P) := by
    rw [hmodEq]
    exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have h0 := step1_smallInt s0 7 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_mul { s0 with stack := encodeScriptNum 7 :: encodeScriptNum x :: rest, ip := 1 }
    x 7 rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfx hf7 hf7x rfl
  have h2 := step1_push { s0 with stack := encodeScriptNum (x * 7) :: rest, ip := 2 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h3 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (x * 7) :: rest, ip := 3 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum (x * 7) :: rest) (encodeScriptNum P :: encodeScriptNum (x * 7) :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_17) decode_fnBody_17
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h4 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (x * 7) :: rest, ip := 4 }
    (x * 7) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl hf7x fitsNum_P pGoldilocks_ne_zero hfMod rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  rw [hmodEq] at htot
  exact htot

/-! ## Certified `fnBody_71` (`UNP_F`, 10 B) — `FnSpec` + Bidirectional `iff` -/

def fnOps_71 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opLessThan, .opVerify]

theorem decode_fnBody_71 : decodeBytecode fnBody_71 = some fnOps_71 := by
  rw [show fnBody_71 = encodeBytecode fnOps_71 by decide]
  exact decodeBytecode_encodeBytecode fnOps_71 (by unfold fnOps_71; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_71` (`UNP_F`, 10 B) — Compositional `FnSpec`:** -/
theorem cert_fn71_UNP_F :
    FnSpec fnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 9 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 8 ∧
        FpCanon (decodeScriptNum (bs ++ ByteArray.mk #[0x00])) ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeScriptNum (bs ++ ByteArray.mk #[0x00])) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hsz, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x := decodeScriptNum (bs ++ ByteArray.mk #[0x00])
  have ⟨_, _, hfx, hcatSz⟩ := decode8_props bs hsz
  let s0 : VmState := {
    ops := fnOps_71, ip := 0, codeSep := cs, stack := bs :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
    bs (ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega)
  have h2 := step1_bin2num { s0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
    (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by omega) hfx
  have h3 := step1_dup { s0 with stack := encodeScriptNum x :: rest, ip := 3 }
    (encodeScriptNum x) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_17) decode_fnBody_17
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h6 := step1_lt { s0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 6 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hfx fitsNum_P rfl
  have h7 := step1_verify { s0 with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 7 }
    (encodeBool (decide (x < P))) (encodeScriptNum x :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
    (by simp [show x < P from hcan.2, encodeBool, toBool, toBoolBytes])
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7

/-- **Certified `fnBody_71` (`UNP_F`, 10 B) — Bidirectional `iff` Canonical Goldilocks Soundness:**
    Executing `fnBody_71` on an 8-byte item `bs` succeeds **if and only if** its unsigned LE value
    is strictly `< P` (`FpCanon`). -/
theorem cert_fn71_UNP_F_iff (bs : ByteArray) (rest : List ByteArray)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hsz : bs.size = 8) (fuel : Nat) (hfuel : fuel ≥ 9) :
    let init : VmState := {
      ops := fnOps_71, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := whirD13_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel init
    (fin.error = none ∧ fin.stack = encodeScriptNum (decodeScriptNum (bs ++ ByteArray.mk #[0x00])) :: rest) ↔
    FpCanon (decodeScriptNum (bs ++ ByteArray.mk #[0x00])) := by
  intro init fin
  let x := decodeScriptNum (bs ++ ByteArray.mk #[0x00])
  have ⟨hx0, _, hfx, hcatSz⟩ := decode8_props bs hsz
  constructor
  · intro ⟨hok, _⟩
    have h0 := step1_push init (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg rfl (by dsimp [init]; decide) rfl (by decide) (by decide)
    have h1 := step1_cat { init with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
      bs (ByteArray.mk #[0x00]) rest rfl hcfg rfl (by dsimp [init]; decide) rfl rfl (by omega)
    have h2 := step1_bin2num { init with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
      (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg rfl (by dsimp [init]; decide) rfl rfl (by omega) hfx
    have h3 := step1_dup { init with stack := encodeScriptNum x :: rest, ip := 3 }
      (encodeScriptNum x) rest rfl rfl (by dsimp [init]; decide) rfl rfl
    have h4 := step1_push { init with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
      (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg rfl (by dsimp [init]; decide) rfl (by decide) (by decide)
    have h5 := invoke_spec_fn cert_fn17_P_CONST
      { init with stack := ByteArray.mk #[0x11] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
      (ByteArray.mk #[0x11]) fnBody_17
      (encodeScriptNum x :: encodeScriptNum x :: rest)
      (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) [] whirD13_fnTable 1
      rfl rfl (by dsimp [init]; decide) rfl rfl fnLookup_17 decode_fnBody_17
      ⟨hcfg, rfl, rfl, rfl, rfl⟩
    have h6 := step1_lt { init with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 6 }
      x P (encodeScriptNum x :: rest) rfl hcfg rfl (by dsimp [init]; decide) rfl hfx fitsNum_P rfl
    have hpre : RunsTo 8 init { init with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 7 } :=
      runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 8 + (k + 1) := ⟨fuel - 9, by omega⟩
    have hrun : fin = runLoop (k + 1) { init with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 7 } :=
      hpre (k + 1)
    rw [hrun] at hok
    obtain ⟨ht, _, _, _⟩ := verify_extract hok rfl rfl (by decide : 7 < fnOps_71.size) rfl rfl
    refine ⟨hx0, ?_⟩
    apply Classical.byContradiction; intro hnot
    have hnf : ¬ (x < P) := hnot
    simp [hnf, encodeBool, toBool, toBoolBytes] at ht
  · intro hcan
    have hrun := cert_fn71_UNP_F tx idx cfg whirD13_fnTable (bs :: rest) [] 9
      (encodeScriptNum x :: rest) [] whirD13_fnTable
      ⟨hcfg, hasWhirD13Table_self, rfl, rfl, rfl, bs, rest, hsz, hcan, rfl, rfl⟩ 0 [] rfl
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 9 + k := ⟨fuel - 9, by omega⟩
    have hfin : fin = runLoop k { init with stack := encodeScriptNum x :: rest, ip := 8 } := hrun k
    have hterm : runLoop k { init with stack := encodeScriptNum x :: rest, ip := 8 } =
        { init with stack := encodeScriptNum x :: rest, ip := 8 } := by
      cases k with
      | zero => rfl
      | succ k' =>
        unfold runLoop unwindFrames
        simp [init, show ¬ (8 < fnOps_71.size) by decide]
    rw [hfin, hterm]
    exact ⟨rfl, rfl⟩

/-! ## Certified `fnBody_11` (`UNPF_FAST`, 19 B) & `fnBody_6` (`UNP_EF`, 36 B) -/

def fnOps_11 : Array Opcode :=
  #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_11 : decodeBytecode fnBody_11 = some fnOps_11 := by
  rw [show fnBody_11 = encodeBytecode fnOps_11 by decide]
  exact decodeBytecode_encodeBytecode fnOps_11 (by unfold fnOps_11; rw [List.all_toArray]; decide)

/-- Shared 16-op prefix execution for both `UNPF_FAST` (`fnBody_11`) and `UNP_EF` (`fnBody_6`). -/
private theorem run_unp24_prefix (ops : Array Opcode) (hszOps : 16 ≤ ops.size)
    (hpref : ∀ k : Nat, (hk : k < 16) → ops[k]'(by omega) = fnOps_11[k]'hk)
    (st : VmState) (bs : ByteArray) (rest : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = 0) (hs : st.stack = bs :: rest) (hbs : bs.size = 24) :
    let a := decodeEF3_24 bs
    RunsTo 16 st { st with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 16 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let s0 : VmState := {
    ops := ops, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h8 : FitsNum (Int.ofNat 8) := fitsNum_small 8 (by decide)
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbs]; decide
  let b0 := bs.extract 0 8
  let b1 := bs.extract 8 16
  let b2 := bs.extract 16 24
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 :=
    ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 :=
    ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have ⟨_, _, hfc0, hsz0⟩ := decode8_props b0 hb0Sz
  have ⟨_, _, hfc1, hsz1⟩ := decode8_props b1 hb1Sz
  have ⟨_, _, hfc2, hsz2⟩ := decode8_props b2 hb2Sz
  let c0 := decodeScriptNum (b0 ++ ByteArray.mk #[0x00])
  let c1 := decodeScriptNum (b1 ++ ByteArray.mk #[0x00])
  let c2 := decodeScriptNum (b2 ++ ByteArray.mk #[0x00])
  have h0 := step1_smallInt s0 8 rfl hact (by dsimp [s0]; omega) (hpref 0 (by decide))
  have h1 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 8) :: bs :: rest, ip := 1 }
    8 bs rest rfl hcfg hact (by dsimp [s0]; omega) (hpref 1 (by decide)) h8 rfl (by omega)
  rw [hbs] at h1
  have h2 := step1_smallInt { s0 with stack := bs.extract 8 24 :: b0 :: rest, ip := 2 } 8
    rfl hact (by dsimp [s0]; omega) (hpref 2 (by decide))
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 8) :: bs.extract 8 24 :: b0 :: rest, ip := 3 }
    8 (bs.extract 8 24) (b0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 3 (by decide)) h8 rfl (by omega)
  rw [hremSz, hb1Eq, hb2Eq] at h3
  have h4 := step1_push { s0 with stack := b2 :: b1 :: b0 :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 4 (by decide)) (by decide) (by decide)
  have h5 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: rest, ip := 5 }
    b2 (ByteArray.mk #[0x00]) (b1 :: b0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 5 (by decide)) rfl (by omega)
  have h6 := step1_bin2num { s0 with stack := (b2 ++ ByteArray.mk #[0x00]) :: b1 :: b0 :: rest, ip := 6 }
    (b2 ++ ByteArray.mk #[0x00]) (b1 :: b0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 6 (by decide)) rfl (by omega) hfc2
  have h7 := step1_rot { s0 with stack := encodeScriptNum c2 :: b1 :: b0 :: rest, ip := 7 }
    (encodeScriptNum c2) b1 b0 rest rfl hact (by dsimp [s0]; omega) (hpref 7 (by decide)) rfl
  have h8s := step1_push { s0 with stack := b0 :: encodeScriptNum c2 :: b1 :: rest, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 8 (by decide)) (by decide) (by decide)
  have h9 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b0 :: encodeScriptNum c2 :: b1 :: rest, ip := 9 }
    b0 (ByteArray.mk #[0x00]) (encodeScriptNum c2 :: b1 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 9 (by decide)) rfl (by omega)
  have h10 := step1_bin2num { s0 with stack := (b0 ++ ByteArray.mk #[0x00]) :: encodeScriptNum c2 :: b1 :: rest, ip := 10 }
    (b0 ++ ByteArray.mk #[0x00]) (encodeScriptNum c2 :: b1 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 10 (by decide)) rfl (by omega) hfc0
  have h11 := step1_rot { s0 with stack := encodeScriptNum c0 :: encodeScriptNum c2 :: b1 :: rest, ip := 11 }
    (encodeScriptNum c0) (encodeScriptNum c2) b1 rest rfl hact (by dsimp [s0]; omega) (hpref 11 (by decide)) rfl
  have h12 := step1_push { s0 with stack := b1 :: encodeScriptNum c0 :: encodeScriptNum c2 :: rest, ip := 12 }
    (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 12 (by decide)) (by decide) (by decide)
  have h13 := step1_cat { s0 with stack := ByteArray.mk #[0x00] :: b1 :: encodeScriptNum c0 :: encodeScriptNum c2 :: rest, ip := 13 }
    b1 (ByteArray.mk #[0x00]) (encodeScriptNum c0 :: encodeScriptNum c2 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 13 (by decide)) rfl (by omega)
  have h14 := step1_bin2num { s0 with stack := (b1 ++ ByteArray.mk #[0x00]) :: encodeScriptNum c0 :: encodeScriptNum c2 :: rest, ip := 14 }
    (b1 ++ ByteArray.mk #[0x00]) (encodeScriptNum c0 :: encodeScriptNum c2 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hpref 14 (by decide)) rfl (by omega) hfc1
  have h15 := step1_rot { s0 with stack := encodeScriptNum c1 :: encodeScriptNum c0 :: encodeScriptNum c2 :: rest, ip := 15 }
    (encodeScriptNum c1) (encodeScriptNum c0) (encodeScriptNum c2) rest rfl hact (by dsimp [s0]; omega) (hpref 15 (by decide)) rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8s h9) h10) h11) h12) h13) h14) h15
  dsimp only [decodeEF3_24]
  exact runsTo_trans hA hB

/-- **Certified `fnBody_11` (`UNPF_FAST`, 19 B):** unpacks 24 bytes into `decodeEF3_24 bs` (`c2 :: c1 :: c0`). -/
theorem cert_fn11_UNPF_FAST :
    FnSpec fnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hbs, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  exact run_unp24_prefix fnOps_11 (by decide) (fun _ _ => rfl)
    { ops := fnOps_11, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    bs rest rfl hcfg hact rfl rfl rfl hbs

def fnOps_6 : Array Opcode :=
  #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot,
    .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax,
    .push (.direct 9) pGoldilocksBytes, .opLessThan, .opVerify]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_6 : decodeBytecode fnBody_6 = some fnOps_6 := by
  rw [show fnBody_6 = encodeBytecode fnOps_6 by decide]
  exact decodeBytecode_encodeBytecode fnOps_6 (by unfold fnOps_6; rw [List.all_toArray]; decide)

private theorem fnOps6_pref : ∀ k : Nat, (hk : k < 16) → fnOps_6[k]'(by have : fnOps_6.size = 24 := rfl; omega) = fnOps_11[k]'hk := by
  intro k hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
            k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- **Certified `fnBody_6` (`UNP_EF`, 36 B) — Compositional `FnSpec`:** -/
theorem cert_fn6_UNP_EF :
    FnSpec fnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        (decodeEF3_24 bs).canonical ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hbs, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let a := decodeEF3_24 bs
  let s0 : VmState := {
    ops := fnOps_6, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_unp24_prefix fnOps_6 (by decide) fnOps6_pref s0 bs rest rfl hcfg hact rfl rfl rfl hbs
  have hfc0 := fitsNum_canon hcan.1
  have hfc1 := fitsNum_canon hcan.2.1
  have hfc2 := fitsNum_canon hcan.2.2
  let m12 := if a.c1 > a.c2 then a.c1 else a.c2
  let m012 := if m12 > a.c0 then m12 else a.c0
  have hfm12 : FitsNum m12 := by
    by_cases h : a.c1 > a.c2
    · rw [show m12 = a.c1 from ite_eq_left h]; exact hfc1
    · rw [show m12 = a.c2 from ite_eq_right h]; exact hfc2
  have hfm012 : FitsNum m012 := by
    by_cases h : m12 > a.c0
    · rw [show m012 = m12 from ite_eq_left h]; exact hfm12
    · rw [show m012 = a.c0 from ite_eq_right h]; exact hfc0
  have hmLt : m012 < P := by
    have h0 := hcan.1.2; have h1 := hcan.2.1.2; have h2 := hcan.2.2.2
    dsimp [m012, m12]; split <;> split <;> omega
  have h16 := step1_2dup { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 16 }
    (encodeScriptNum a.c2) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_max { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 17 }
    a.c1 a.c2 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hfc1 hfc2 rfl
  have h18 := step1_smallInt { s0 with stack := encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 18 }
    3 rfl hact (by dsimp [s0]; decide) rfl
  have h19 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 19 }
    3 (encodeScriptNum a.c0) (encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h20 := step1_max { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 20 }
    m12 a.c0 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hfm12 hfc0 rfl
  have h21 := step1_push { s0 with stack := encodeScriptNum m012 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 21 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h21
  have h22 := step1_lt { s0 with stack := encodeScriptNum P :: encodeScriptNum m012 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 22 }
    m012 P (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl hfm012 fitsNum_P rfl
  have h23 := step1_verify { s0 with stack := encodeBool (decide (m012 < P)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 23 }
    (encodeBool (decide (m012 < P))) (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl (by simp [hmLt, encodeBool, toBool, toBoolBytes])
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h16) h17) h18) h19) h20) h21) h22) h23

/-- **Certified `fnBody_6` (`UNP_EF`, 36 B) — Bidirectional `iff` Canonical `F_{p³}` Soundness:**
    Executing `fnBody_6` on a 24-byte item `bs` succeeds **if and only if** all 3 lanes of
    `decodeEF3_24 bs` are canonical Goldilocks field elements `< P`! -/
theorem cert_fn6_UNP_EF_iff (bs : ByteArray) (rest : List ByteArray)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hbs : bs.size = 24) (fuel : Nat) (hfuel : fuel ≥ 24) :
    let a := decodeEF3_24 bs
    let fin := evalOps fnOps_6 (bs :: rest) tx idx cfg fuel
    (fin.error = none ∧ fin.stack = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) ↔
    a.canonical := by
  intro a fin
  have hb0Sz : (bs.extract 0 8).size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbs]; decide
  have hb1Sz : (bs.extract 8 16).size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbs]; decide
  have hb2Sz : (bs.extract 16 24).size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbs]; decide
  have hc0_nn : 0 ≤ a.c0 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 0 8) hb0Sz).1
  have hc1_nn : 0 ≤ a.c1 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 8 16) hb1Sz).1
  have hc2_nn : 0 ≤ a.c2 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 16 24) hb2Sz).1
  have hfc0 : FitsNum a.c0 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 0 8) hb0Sz).2.2.1
  have hfc1 : FitsNum a.c1 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 8 16) hb1Sz).2.2.1
  have hfc2 : FitsNum a.c2 := by dsimp only [a, decodeEF3_24]; exact (decode8_props (bs.extract 16 24) hb2Sz).2.2.1
  let m12 := if a.c1 > a.c2 then a.c1 else a.c2
  let m012 := if m12 > a.c0 then m12 else a.c0
  have hfm12 : FitsNum m12 := by
    by_cases h : a.c1 > a.c2
    · rw [show m12 = a.c1 from ite_eq_left h]; exact hfc1
    · rw [show m12 = a.c2 from ite_eq_right h]; exact hfc2
  have hfm012 : FitsNum m012 := by
    by_cases h : m12 > a.c0
    · rw [show m012 = m12 from ite_eq_left h]; exact hfm12
    · rw [show m012 = a.c0 from ite_eq_right h]; exact hfc0
  constructor
  · intro ⟨hok, _⟩
    let s0 : VmState := {
      ops := fnOps_6, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
    have hpre := run_unp24_prefix fnOps_6 (by decide) fnOps6_pref s0 bs rest rfl hcfg rfl rfl rfl rfl hbs
    have h16 := step1_2dup { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 16 }
      (encodeScriptNum a.c2) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl rfl (by dsimp [s0]; decide) rfl rfl
    have h17 := step1_max { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 17 }
      a.c1 a.c2 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      rfl hcfg rfl (by dsimp [s0]; decide) rfl hfc1 hfc2 rfl
    have h18 := step1_smallInt { s0 with stack := encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 18 }
      3 rfl rfl (by dsimp [s0]; decide) rfl
    have h19 := step1_pick { s0 with stack := encodeScriptNum 3 :: encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 19 }
      3 (encodeScriptNum a.c0) (encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      rfl hcfg rfl (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
    have h20 := step1_max { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum m12 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 20 }
      m12 a.c0 (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      rfl hcfg rfl (by dsimp [s0]; decide) rfl hfm12 hfc0 rfl
    have h21 := step1_push { s0 with stack := encodeScriptNum m012 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 21 }
      (.direct 9) pGoldilocksBytes rfl hcfg rfl (by dsimp [s0]; decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks] at h21
    have h22 := step1_lt { s0 with stack := encodeScriptNum P :: encodeScriptNum m012 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 22 }
      m012 P (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
      rfl hcfg rfl (by dsimp [s0]; decide) rfl hfm012 fitsNum_P rfl
    have h23 : RunsTo 23 s0 { s0 with stack := encodeBool (decide (m012 < P)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 23 } :=
      runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h16) h17) h18) h19) h20) h21) h22
    obtain ⟨k, rfl⟩ : ∃ k, fuel = 23 + (k + 1) := ⟨fuel - 24, by omega⟩
    have hrun : fin = runLoop (k + 1) { s0 with stack := encodeBool (decide (m012 < P)) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 23 } :=
      h23 (k + 1)
    rw [hrun] at hok
    obtain ⟨ht, _, _, _⟩ := verify_extract hok rfl rfl (by decide : 23 < fnOps_6.size) rfl rfl
    have hmLt : m012 < P := by
      apply Classical.byContradiction; intro hnot
      have hnf : ¬ (m012 < P) := hnot
      simp [hnf, encodeBool, toBool, toBoolBytes] at ht
    refine ⟨⟨hc0_nn, ?_⟩, ⟨hc1_nn, ?_⟩, ⟨hc2_nn, ?_⟩⟩ <;>
      (dsimp only [m012, m12] at hmLt; split at hmLt <;> (try split at hmLt) <;> omega)
  · intro hcan
    have hrun := cert_fn6_UNP_EF tx idx cfg [] (bs :: rest) [] 24
      (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) [] []
      ⟨hcfg, rfl, rfl, rfl, bs, rest, hbs, hcan, rfl, rfl⟩ 0 [] rfl
    have hev := runsTo_evalOps hrun rfl rfl (by dsimp; decide) hfuel
    change fin = _ at hev
    rw [hev]; exact ⟨rfl, rfl⟩

/-! ## Certified `fnBody_1` (`GET_EF`, 5 B) & `fnBody_7` (`PICK_GET_EF0`, 4 B) -/

def fnOps_1 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 11, .opInvoke]

theorem decode_fnBody_1 : decodeBytecode fnBody_1 = some fnOps_1 := by
  rw [show fnBody_1 = encodeBytecode fnOps_1 by decide]
  exact decodeBytecode_encodeBytecode fnOps_1 (by unfold fnOps_1; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_1` (`GET_EF`, 5 B):** compositional `SLICE_24` (`23`) + `UNPF_FAST` (`11`). -/
theorem cert_fn1_GET_EF :
    FnSpec fnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 25 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (off : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, off, blob, rest, hfit, hbd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let sl := blob.extract off (off + 24)
  have hslSz : sl.size = 24 := by rw [ba_size_extract blob off (off + 24) (by omega)]; omega
  let s0 : VmState := {
    ops := fnOps_1, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat off) :: blob :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x17]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_fn23_SLICE_24
    { s0 with stack := ByteArray.mk #[0x17] :: encodeScriptNum (Int.ofNat off) :: blob :: rest, ip := 1 }
    (ByteArray.mk #[0x17]) fnBody_23
    (encodeScriptNum (Int.ofNat off) :: blob :: rest) (sl :: rest) altOut fnOut 5
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_23) decode_fnBody_23
    ⟨hcfg, rfl, rfl, rfl, off, blob, rest, hfit, hbd, rfl, rfl⟩
  have h11b : encodeScriptNum (Int.ofNat 11) = ByteArray.mk #[0x0b] :=
    encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := step1_smallInt { s0 with stack := sl :: rest, ip := 2 } 11 rfl hact (by dsimp [s0]; decide) rfl
  rw [h11b] at h2
  have h3 := invoke_spec_fn cert_fn11_UNPF_FAST
    { s0 with stack := ByteArray.mk #[0x0b] :: sl :: rest, ip := 3 }
    (ByteArray.mk #[0x0b]) fnBody_11
    (sl :: rest)
    (encodeScriptNum (decodeEF3_24 sl).c2 :: encodeScriptNum (decodeEF3_24 sl).c1 :: encodeScriptNum (decodeEF3_24 sl).c0 :: rest)
    altOut fnOut 16
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_11) decode_fnBody_11
    ⟨hcfg, rfl, rfl, rfl, sl, rest, hslSz, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

def fnOps_7 : Array Opcode :=
  #[.opPick, .push .op0 ByteArray.empty, .opSmallInt 1, .opInvoke]

theorem decode_fnBody_7 : decodeBytecode fnBody_7 = some fnOps_7 := by
  rw [show fnBody_7 = encodeBytecode fnOps_7 by decide]
  exact decodeBytecode_encodeBytecode fnOps_7 (by unfold fnOps_7; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_7` (`PICK_GET_EF0`, 4 B):** picks `rest[n]` and unpacks its leading 24B `EF3`. -/
theorem cert_fn7_PICK_GET_EF0 :
    FnSpec fnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob : ByteArray) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ rest[n]? = some blob ∧ 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat n) :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, n, blob, rest, hfnFit, hget, hbd, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_7, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat n) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_pick s0 n blob rest rfl hcfg hact (by dsimp [s0]; decide) rfl hfnFit rfl hget
  have h1 := step1_push { s0 with stack := blob :: rest, ip := 1 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1b : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
    encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := step1_smallInt { s0 with stack := ByteArray.empty :: blob :: rest, ip := 2 } 1 rfl hact (by dsimp [s0]; decide) rfl
  rw [h1b] at h2
  have h3 := invoke_spec_fn cert_fn1_GET_EF
    { s0 with stack := ByteArray.mk #[0x01] :: ByteArray.empty :: blob :: rest, ip := 3 }
    (ByteArray.mk #[0x01]) fnBody_1
    (ByteArray.empty :: blob :: rest)
    (encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c2 ::
     encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c1 ::
     encodeScriptNum (decodeEF3_24 (blob.extract 0 24)).c0 :: rest)
    altOut fnOut 25
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_1) decode_fnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, 0, blob, rest, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

/-! ## Certified `fnBody_3` (`PK_EF`, 21 B) — Exact 24B Canonical Packing -/

def fnOps_3 : Array Opcode :=
  #[.opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack,
    .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack,
    .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop,
    .opFromAltStack, .opCat, .opFromAltStack, .opCat]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_3 : decodeBytecode fnBody_3 = some fnOps_3 := by
  rw [show fnBody_3 = encodeBytecode fnOps_3 by decide]
  exact decodeBytecode_encodeBytecode fnOps_3 (by unfold fnOps_3; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_3` (`PK_EF`, 21 B):** packs canonical `EF3` triple `(c2 :: c1 :: c0)` into
    `encodeEF3_24 a` (`24` B LE, exact right-inverse of `UNP_EF` / `decodeEF3_24`!). -/
theorem cert_fn3_PK_EF :
    FnSpec fnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 21 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeEF3_24 a :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_3, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf9 := fitsNum_small 9 (by decide)
  have hf8 := fitsNum_small 8 (by decide)
  have hlt : ∀ x : Int, FpCanon x → x.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8
  let b9_2 := ByteArray.mk (encodeNatFixed 9 a.c2.toNat).toArray
  let b9_1 := ByteArray.mk (encodeNatFixed 9 a.c1.toNat).toArray
  let b9_0 := ByteArray.mk (encodeNatFixed 9 a.c0.toNat).toArray
  have hsz9_2 : b9_2.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hsz9_1 : b9_1.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hsz9_0 : b9_0.size = 9 := by change (encodeNatFixed 9 _).toArray.size = 9; rw [List.size_toArray, encodeNatFixed_length]
  have hex2 : b9_2.extract 0 8 = encodeFp8 a.c2 := extract8_encodeNatFixed9 _ (hlt _ ha.2.2)
  have hex1 : b9_1.extract 0 8 = encodeFp8 a.c1 := extract8_encodeNatFixed9 _ (hlt _ ha.2.1)
  have hex0 : b9_0.extract 0 8 = encodeFp8 a.c0 := extract8_encodeNatFixed9 _ (hlt _ ha.1)
  -- c2 -> alt
  have h0 := step1_smallInt s0 9 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    9 a.c2 b9_2 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl
    hf9 (by decide) (fitsNum_canon ha.2.2) rfl (pad9_of_fpCanon a.c2 ha.2.2)
  have h2 := step1_smallInt { s0 with stack := b9_2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 } 8 rfl hact (by dsimp [s0]; decide) rfl
  have h3 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    8 b9_2 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex2] at h3
  have h4 := step1_drop { s0 with stack := b9_2.extract 8 b9_2.size :: encodeFp8 a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    _ (encodeFp8 a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_toAltStack { s0 with stack := encodeFp8 a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (encodeFp8 a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c1 -> alt
  have h6 := step1_smallInt { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 6 }
    9 rfl hact (by dsimp [s0]; decide) rfl
  have h7 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 7 }
    9 a.c1 b9_1 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl
    hf9 (by decide) (fitsNum_canon ha.2.1) rfl (pad9_of_fpCanon a.c1 ha.2.1)
  have h8 := step1_smallInt { s0 with stack := b9_1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 8 }
    8 rfl hact (by dsimp [s0]; decide) rfl
  have h9 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 9 }
    8 b9_1 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex1] at h9
  have h10 := step1_drop { s0 with stack := b9_1.extract 8 b9_1.size :: encodeFp8 a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 10 }
    _ (encodeFp8 a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_toAltStack { s0 with stack := encodeFp8 a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 11 }
    (encodeFp8 a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c0 + concat
  have h12 := step1_smallInt { s0 with stack := encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 12 }
    9 rfl hact (by dsimp [s0]; decide) rfl
  have h13 := step1_num2bin { s0 with stack := encodeScriptNum 9 :: encodeScriptNum a.c0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 13 }
    9 a.c0 b9_0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl
    hf9 (by decide) (fitsNum_canon ha.1) rfl (pad9_of_fpCanon a.c0 ha.1)
  have h14 := step1_smallInt { s0 with stack := b9_0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 14 }
    8 rfl hact (by dsimp [s0]; decide) rfl
  have h15 := step1_split { s0 with stack := encodeScriptNum 8 :: b9_0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 15 }
    8 b9_0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl hf8 rfl (by omega)
  rw [hex0] at h15
  have h16 := step1_drop { s0 with stack := b9_0.extract 8 b9_0.size :: encodeFp8 a.c0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 16 }
    _ (encodeFp8 a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h17 := step1_fromAltStack { s0 with stack := encodeFp8 a.c0 :: rest, altStack := encodeFp8 a.c1 :: encodeFp8 a.c2 :: altOut, ip := 17 }
    (encodeFp8 a.c1) (encodeFp8 a.c2 :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have hsz01 : (encodeFp8 a.c0 ++ encodeFp8 a.c1).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append]
    have e0 := encodeFp8_size a.c0; have e1 := encodeFp8_size a.c1
    change (encodeFp8 a.c0).data.size = 8 at e0; change (encodeFp8 a.c1).data.size = 8 at e1; omega
  have h18 := step1_cat { s0 with stack := encodeFp8 a.c1 :: encodeFp8 a.c0 :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 18 }
    (encodeFp8 a.c0) (encodeFp8 a.c1) rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl hsz01
  have h19 := step1_fromAltStack { s0 with stack := (encodeFp8 a.c0 ++ encodeFp8 a.c1) :: rest, altStack := encodeFp8 a.c2 :: altOut, ip := 19 }
    (encodeFp8 a.c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hsz012 : (encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2).data.size ≤ 10000 := by
    have := encodeEF3_24_size a; change (encodeFp8 a.c0 ++ encodeFp8 a.c1 ++ encodeFp8 a.c2).data.size = 24 at this; omega
  have h20 := step1_cat { s0 with stack := encodeFp8 a.c2 :: (encodeFp8 a.c0 ++ encodeFp8 a.c1) :: rest, altStack := altOut, ip := 20 }
    (encodeFp8 a.c0 ++ encodeFp8 a.c1) (encodeFp8 a.c2) rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl hsz012
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8) h9) h10) h11
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18) h19) h20
  exact runsTo_trans (runsTo_trans hA hB) hC

/-! ## Shared 51-Byte 3-Slot Kronecker Split Helper & Certified `fnBody_4` (`UNPK_SK`) & `fnBody_8` (`CANON17`) -/

/-- Exact 6-op Kronecker split prefix (`51 NUM2BIN 17 SPLIT 17 SPLIT`) used by `UNPK_SK`, `CANON17`, `MULE_PK`, `MUL_COL17_PK`, `MUL_COL17_CANON`. -/
def split51PrefixOps : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit]

theorem run_split51_prefix (ops : Array Opcode) (base : Nat) (hszOps : base + 6 ≤ ops.size)
    (hpref : ∀ k : Nat, (hk : k < 6) → ops[base + k]'(by omega) = split51PrefixOps[k]'hk)
    (st : VmState) (x0 x1 x2 : Nat) (rest : List ByteArray)
    (hx0 : x0 < 128 * 256 ^ 16) (hx1 : x1 < 128 * 256 ^ 16) (hx2 : x2 < 128 * 256 ^ 16)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = base)
    (hs : st.stack = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest) :
    let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
    let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
    let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
    RunsTo 6 st { st with stack := s2b :: s1b :: s0b :: rest, ip := base + 6 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let v := x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)
  let bs := ByteArray.mk (encodeNatFixed 51 v).toArray
  have ⟨hpad, hsz51, hex0, hex1, hex2, _, _, _⟩ := split51_three_slots x0 x1 x2 hx0 hx1 hx2
  have hremSz : (bs.extract 17 51).size = 34 := by rw [ba_size_extract bs 17 51 (by decide), hsz51]; decide
  have hvFits : FitsNum (Int.ofNat v) := by
    have hlt : v < 256 ^ 51 := by
      have : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 17 + 256 ^ 17 * (256 ^ 17 - 1 + 256 ^ 17 * (256 ^ 17 - 1)) := by omega
      have h51 : 256 ^ 17 + 256 ^ 17 * (256 ^ 17 - 1 + 256 ^ 17 * (256 ^ 17 - 1)) = 256 ^ 51 := by decide
      omega
    exact fitsNum_of_nonneg_lt (Int.natCast_nonneg v) (Int.ofNat_lt.mpr hlt) (by decide)
  let s0 : VmState := {
    ops := ops, ip := base, codeSep := cs, stack := encodeScriptNum (Int.ofNat v) :: rest,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x33]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 0 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_51] at h0
  have h1 := step1_num2bin { s0 with stack := encodeScriptNum (Int.ofNat 51) :: encodeScriptNum (Int.ofNat v) :: rest, ip := base + 1 }
    51 (Int.ofNat v) bs rest rfl hcfg hact (by dsimp [s0]; omega) (hpref 1 (by decide))
    (fitsNum_small 51 (by decide)) (by decide) hvFits rfl hpad
  have h2 := step1_push { s0 with stack := bs :: rest, ip := base + 2 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 2 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_17] at h2
  have h3 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 17) :: bs :: rest, ip := base + 3 }
    17 bs rest rfl hcfg hact (by dsimp [s0]; omega) (hpref 3 (by decide)) (fitsNum_small 17 (by decide)) rfl (by rw [hsz51]; decide)
  rw [hsz51, hex0] at h3
  have h4 := step1_push { s0 with stack := bs.extract 17 51 :: ByteArray.mk (encodeNatFixed 17 x0).toArray :: rest, ip := base + 4 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; omega) (hpref 4 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_17] at h4
  have h5 := step1_split { s0 with stack := encodeScriptNum (Int.ofNat 17) :: bs.extract 17 51 :: ByteArray.mk (encodeNatFixed 17 x0).toArray :: rest, ip := base + 5 }
    17 (bs.extract 17 51) (ByteArray.mk (encodeNatFixed 17 x0).toArray :: rest)
    rfl hcfg hact (by dsimp [s0]; omega) (hpref 5 (by decide)) (fitsNum_small 17 (by decide)) rfl (by omega)
  rw [hremSz, hex1, hex2] at h5
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

theorem fitsNum_slot17 {x : Nat} (hx : x < 128 * 256 ^ 16) : FitsNum (Int.ofNat x) :=
  fitsNum_of_nonneg_lt (Int.natCast_nonneg x) (Int.ofNat_lt.mpr hx) (by decide)

theorem slot17_size (x : Nat) : (ByteArray.mk (encodeNatFixed 17 x).toArray).data.size = 17 := by
  rw [List.size_toArray, encodeNatFixed_length]

theorem slot17_decode (x : Nat) (hx : x < 128 * 256 ^ 16) :
    decodeScriptNum (ByteArray.mk (encodeNatFixed 17 x).toArray) = Int.ofNat x := by
  have ⟨_, _, _, _, _, hd, _, _⟩ := split51_three_slots x 0 0 hx (by decide) (by decide)
  exact hd

def fnOps_4 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opFromAltStack, .opFromAltStack]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_4 : decodeBytecode fnBody_4 = some fnOps_4 := by
  rw [show fnBody_4 = encodeBytecode fnOps_4 by decide]
  exact decodeBytecode_encodeBytecode fnOps_4 (by unfold fnOps_4; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_4` (`UNPK_SK`, 49 B):** unpacks any 3-slot 51B Kronecker integer
    `x0 + x1·B136 + x2·B272` (`x_i < 2^135`) into `((x2 % P) :: (x1 % P) :: (x0 % P)) = unpack17 v`! -/
theorem cert_fn4_UNPK_SK :
    FnSpec fnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : Nat) (rest : List ByteArray),
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        sin = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest ∧
        sout = encodeScriptNum (Int.ofNat x2 % P) ::
               encodeScriptNum (Int.ofNat x1 % P) ::
               encodeScriptNum (Int.ofNat x0 % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x0, x1, x2, rest, hx0, hx1, hx2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let v := x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)
  let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
  let s0 : VmState := {
    ops := fnOps_4, ip := 0, codeSep := cs, stack := encodeScriptNum (Int.ofNat v) :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_split51_prefix fnOps_4 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    s0 x0 x1 x2 rest hx0 hx1 hx2 rfl hcfg hact rfl rfl rfl
  have hd0 := slot17_decode x0 hx0; have hd1 := slot17_decode x1 hx1; have hd2 := slot17_decode x2 hx2
  have htm0 : Int.tmod (Int.ofNat x0) P = Int.ofNat x0 % P := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm1 : Int.tmod (Int.ofNat x1) P = Int.ofNat x1 % P := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm2 : Int.tmod (Int.ofNat x2) P = Int.ofNat x2 % P := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have hfm0 : FitsNum (Int.tmod (Int.ofNat x0) P) := by rw [htm0]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfm1 : FitsNum (Int.tmod (Int.ofNat x1) P) := by rw [htm1]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfm2 : FitsNum (Int.tmod (Int.ofNat x2) P) := by rw [htm2]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  -- Slot 2
  have h6 := step1_bin2num { s0 with stack := s2b :: s1b :: s0b :: rest, ip := 6 }
    s2b (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd2]; exact fitsNum_slot17 hx2)
  rw [hd2] at h6
  have h7 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := 7 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h7
  have h8 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := 8 }
    (Int.ofNat x2) P (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx2) fitsNum_P pGoldilocks_ne_zero hfm2 rfl
  rw [htm2] at h8
  have h9 := step1_toAltStack { s0 with stack := encodeScriptNum (Int.ofNat x2 % P) :: s1b :: s0b :: rest, ip := 9 }
    (encodeScriptNum (Int.ofNat x2 % P)) (s1b :: s0b :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- Slot 1
  have h10 := step1_bin2num { s0 with stack := s1b :: s0b :: rest, altStack := encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 10 }
    s1b (s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd1]; exact fitsNum_slot17 hx1)
  rw [hd1] at h10
  have h11 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x1) :: s0b :: rest, altStack := encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 11 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h11
  have h12 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x1) :: s0b :: rest, altStack := encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 12 }
    (Int.ofNat x1) P (s0b :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx1) fitsNum_P pGoldilocks_ne_zero hfm1 rfl
  rw [htm1] at h12
  have h13 := step1_toAltStack { s0 with stack := encodeScriptNum (Int.ofNat x1 % P) :: s0b :: rest, altStack := encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 13 }
    (encodeScriptNum (Int.ofNat x1 % P)) (s0b :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- Slot 0 + pop alt
  have h14 := step1_bin2num { s0 with stack := s0b :: rest, altStack := encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 14 }
    s0b rest rfl hcfg hact (by dsimp [s0]; decide) rfl rfl (by rw [slot17_size]; decide) (by rw [hd0]; exact fitsNum_slot17 hx0)
  rw [hd0] at h14
  have h15 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x0) :: rest, altStack := encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 15 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h15
  have h16 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x0) :: rest, altStack := encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 16 }
    (Int.ofNat x0) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_slot17 hx0) fitsNum_P pGoldilocks_ne_zero hfm0 rfl
  rw [htm0] at h16
  have h17 := step1_fromAltStack { s0 with stack := encodeScriptNum (Int.ofNat x0 % P) :: rest, altStack := encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 17 }
    (encodeScriptNum (Int.ofNat x1 % P)) (encodeScriptNum (Int.ofNat x2 % P) :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_fromAltStack { s0 with stack := encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x0 % P) :: rest, altStack := encodeScriptNum (Int.ofNat x2 % P) :: altOut, ip := 18 }
    (encodeScriptNum (Int.ofNat x2 % P)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h6) h7) h8) h9
  have hB := runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h14 h15) h16) h17) h18
  exact runsTo_trans (runsTo_trans hA hB) hC

/-- Reusable 23-op Kronecker canonicalization block (`CANON17`, shared by `fnBody_8`, `fnBody_28`, `fnBody_75`). -/
def fnOps_8 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap,
    .opBin2Num, .push (.direct 9) pGoldilocksBytes, .opMod, .opAdd]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_8 : decodeBytecode fnBody_8 = some fnOps_8 := by
  rw [show fnBody_8 = encodeBytecode fnOps_8 by decide]
  exact decodeBytecode_encodeBytecode fnOps_8 (by unfold fnOps_8; rw [List.all_toArray]; decide)

theorem run_canon17_block (ops : Array Opcode) (base : Nat) (hszOps : base + 23 ≤ ops.size)
    (hblock : ∀ k : Nat, (hk : k < 23) → ops[base + k]'(by omega) = fnOps_8[k]'hk)
    (st : VmState) (x0 x1 x2 : Nat) (rest : List ByteArray)
    (hx0 : x0 < 128 * 256 ^ 16) (hx1 : x1 < 128 * 256 ^ 16) (hx2 : x2 < 128 * 256 ^ 16)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = base)
    (hs : st.stack = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest) :
    RunsTo 23 st
      { st with
        stack := encodeScriptNum (pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩) :: rest,
        ip := base + 23 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let v := x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)
  let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
  let s0 : VmState := {
    ops := ops, ip := base, codeSep := cs, stack := encodeScriptNum (Int.ofNat v) :: rest,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpre := run_split51_prefix ops base (by omega)
    (fun k hk => by
      have h1 := hblock k (by omega)
      have hsame : fnOps_8[k]'(by have : fnOps_8.size = 23 := rfl; omega) = split51PrefixOps[k]'hk := by
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      exact h1.trans hsame)
    s0 x0 x1 x2 rest hx0 hx1 hx2 rfl hcfg hact rfl rfl rfl
  let c0 := Int.ofNat x0 % P
  let c1 := Int.ofNat x1 % P
  let c2 := Int.ofNat x2 % P
  have hc0 : FpCanon c0 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hc1 : FpCanon c1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hc2 : FpCanon c2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hd0 := slot17_decode x0 hx0; have hd1 := slot17_decode x1 hx1; have hd2 := slot17_decode x2 hx2
  have htm0 : Int.tmod (Int.ofNat x0) P = c0 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm1 : Int.tmod (Int.ofNat x1) P = c1 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have htm2 : Int.tmod (Int.ofNat x2) P = c2 := tmod_eq_emod_of_nonneg _ _ (Int.natCast_nonneg _) (by decide)
  have hf136 : FitsNum (Int.ofNat 136) := fitsNum_small 136 (by decide)
  have hsh1 : FitsNum (c2 * Int.ofNat (2 ^ 136)) := fitsNum_of_nonneg_lt
    (Int.mul_nonneg hc2.1 (by decide))
    (by have : c2 * Int.ofNat (2 ^ 136) < P * Int.ofNat (2 ^ 136) := Int.mul_lt_mul_of_pos_right hc2.2 (by decide); exact this) (by decide)
  have hadd1 : FitsNum (c2 * Int.ofNat (2 ^ 136) + c1) := fitsNum_of_nonneg_lt (bound := P * Int.ofNat (2 ^ 136) + P)
    (Int.add_nonneg (Int.mul_nonneg hc2.1 (by decide)) hc1.1)
    (by have : c2 * Int.ofNat (2 ^ 136) < P * Int.ofNat (2 ^ 136) := Int.mul_lt_mul_of_pos_right hc2.2 (by decide); have := hc1.2; omega) (by decide)
  have hsh2 : FitsNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) := fitsNum_of_nonneg_lt
    (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hc2.1 (by decide)) hc1.1) (by decide))
    (by
      have h1 : c2 * Int.ofNat (2 ^ 136) + c1 < P * Int.ofNat (2 ^ 136) + P := by
        have := Int.mul_lt_mul_of_pos_right hc2.2 (by decide : (0 : Int) < Int.ofNat (2 ^ 136)); have := hc1.2; omega
      exact Int.mul_lt_mul_of_pos_right h1 (by decide)) (by decide)
  have hpackFits : FitsNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136) + c0) := by
    rw [pack17_horner]; exact fitsNum_pack17 ⟨hc0, hc1, hc2⟩
  -- 6..11: slot2 mod P << 136, swap
  have h6 := step1_bin2num { s0 with stack := s2b :: s1b :: s0b :: rest, ip := base + 6 }
    s2b (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 6 (by decide)) rfl (by rw [slot17_size]; decide) (by rw [hd2]; exact fitsNum_slot17 hx2)
  rw [hd2] at h6
  have h7 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := base + 7 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; omega) (hblock 7 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h7
  have h8 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x2) :: s1b :: s0b :: rest, ip := base + 8 }
    (Int.ofNat x2) P (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 8 (by decide)) (fitsNum_slot17 hx2) fitsNum_P pGoldilocks_ne_zero (by rw [htm2]; exact fitsNum_canon hc2) rfl
  rw [htm2] at h8
  have h9 := step1_push { s0 with stack := encodeScriptNum c2 :: s1b :: s0b :: rest, ip := base + 9 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hblock 9 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_136] at h9
  have h10 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum c2 :: s1b :: s0b :: rest, ip := base + 10 }
    c2 136 (s1b :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 10 (by decide)) (fitsNum_canon hc2) hf136 (by decide) hsh1 rfl
  have h11 := step1_swap { s0 with stack := encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s1b :: s0b :: rest, ip := base + 11 }
    (encodeScriptNum (c2 * Int.ofNat (2 ^ 136))) s1b (s0b :: rest) rfl hact (by dsimp [s0]; omega) (hblock 11 (by decide)) rfl
  -- 12..18: slot1 mod P, add, << 136, swap
  have h12 := step1_bin2num { s0 with stack := s1b :: encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest, ip := base + 12 }
    s1b (encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 12 (by decide)) rfl (by rw [slot17_size]; decide) (by rw [hd1]; exact fitsNum_slot17 hx1)
  rw [hd1] at h12
  have h13 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x1) :: encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest, ip := base + 13 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; omega) (hblock 13 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h13
  have h14 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x1) :: encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest, ip := base + 14 }
    (Int.ofNat x1) P (encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 14 (by decide)) (fitsNum_slot17 hx1) fitsNum_P pGoldilocks_ne_zero (by rw [htm1]; exact fitsNum_canon hc1) rfl
  rw [htm1] at h14
  have h15 := step1_add { s0 with stack := encodeScriptNum c1 :: encodeScriptNum (c2 * Int.ofNat (2 ^ 136)) :: s0b :: rest, ip := base + 15 }
    (c2 * Int.ofNat (2 ^ 136)) c1 (s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 15 (by decide)) hsh1 (fitsNum_canon hc1) hadd1 rfl
  have h16 := step1_push { s0 with stack := encodeScriptNum (c2 * Int.ofNat (2 ^ 136) + c1) :: s0b :: rest, ip := base + 16 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hblock 16 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_136] at h16
  have h17 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum (c2 * Int.ofNat (2 ^ 136) + c1) :: s0b :: rest, ip := base + 17 }
    (c2 * Int.ofNat (2 ^ 136) + c1) 136 (s0b :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 17 (by decide)) hadd1 hf136 (by decide) hsh2 rfl
  have h18 := step1_swap { s0 with stack := encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: s0b :: rest, ip := base + 18 }
    (encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136))) s0b rest rfl hact (by dsimp [s0]; omega) (hblock 18 (by decide)) rfl
  -- 19..22: slot0 mod P, add
  have h19 := step1_bin2num { s0 with stack := s0b :: encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest, ip := base + 19 }
    s0b (encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 19 (by decide)) rfl (by rw [slot17_size]; decide) (by rw [hd0]; exact fitsNum_slot17 hx0)
  rw [hd0] at h19
  have h20 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat x0) :: encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest, ip := base + 20 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; omega) (hblock 20 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h20
  have h21 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (Int.ofNat x0) :: encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest, ip := base + 21 }
    (Int.ofNat x0) P (encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 21 (by decide)) (fitsNum_slot17 hx0) fitsNum_P pGoldilocks_ne_zero (by rw [htm0]; exact fitsNum_canon hc0) rfl
  rw [htm0] at h21
  have h22 := step1_add { s0 with stack := encodeScriptNum c0 :: encodeScriptNum ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) :: rest, ip := base + 22 }
    ((c2 * Int.ofNat (2 ^ 136) + c1) * Int.ofNat (2 ^ 136)) c0 rest rfl hcfg hact (by dsimp [s0]; omega) (hblock 22 (by decide)) hsh2 (fitsNum_canon hc0) hpackFits rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre h6) h7) h8) h9) h10) h11
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h13) h14) h15) h16) h17) h18
  have hC := runsTo_trans (runsTo_trans (runsTo_trans h19 h20) h21) h22
  have htot := runsTo_trans (runsTo_trans hA hB) hC
  rw [pack17_horner] at htot
  exact htot

/-- **Certified `fnBody_8` (`CANON17`, 57 B):** reduces all 3 Kronecker slots mod `P` into `canon17 v`. -/
theorem cert_fn8_CANON17 :
    FnSpec fnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : Nat) (rest : List ByteArray),
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        sin = encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest ∧
        sout = encodeScriptNum (pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x0, x1, x2, rest, hx0, hx1, hx2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  exact run_canon17_block fnOps_8 0 (by decide) (fun k hk => by simp only [Nat.zero_add]; rfl)
    { ops := fnOps_8, ip := 0, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    x0 x1 x2 rest hx0 hx1 hx2 rfl hcfg hact rfl rfl rfl

/-! ## Certified `fnBody_40` (`SWAP_UNP_EF_PACK17`, 13 B) -/

def fnOps_40 : Array Opcode :=
  #[.opSwap, .opSmallInt 6, .opInvoke,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]

theorem decode_fnBody_40 : decodeBytecode fnBody_40 = some fnOps_40 := by
  rw [show fnBody_40 = encodeBytecode fnOps_40 by decide]
  exact decodeBytecode_encodeBytecode fnOps_40 (by unfold fnOps_40; rw [List.all_toArray]; decide)

/-- Reusable 6-op `EF3` triple → `pack17` encoder (`136 LSHIFTNUM ADD 136 LSHIFTNUM ADD`). -/
def pack17SixOps : Array Opcode :=
  #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd,
    .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]

theorem run_pack17_six (ops : Array Opcode) (base : Nat) (hszOps : base + 6 ≤ ops.size)
    (hblock : ∀ k : Nat, (hk : k < 6) → ops[base + k]'(by omega) = pack17SixOps[k]'hk)
    (st : VmState) (a : EF3) (rest : List ByteArray) (ha : a.canonical)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hip : st.ip = base)
    (hs : st.stack = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) :
    RunsTo 6 st { st with stack := encodeScriptNum (pack17 a) :: rest, ip := base + 6 } := by
  cases st with | mk ops0 ip0 cs sk0 alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip hs ⊢
  cases hops; cases hip; cases he; cases hs
  let s0 : VmState := {
    ops := ops, ip := base, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hf136 : FitsNum (Int.ofNat 136) := fitsNum_small 136 (by decide)
  have hsh1 : FitsNum (a.c2 * Int.ofNat (2 ^ 136)) := fitsNum_of_nonneg_lt
    (Int.mul_nonneg ha.2.2.1 (by decide))
    (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have hadd1 : FitsNum (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) := fitsNum_of_nonneg_lt (bound := P + P * Int.ofNat (2 ^ 136))
    (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide)))
    (by have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < Int.ofNat (2 ^ 136)); have := ha.2.1.2; omega) (by decide)
  have hsh2 : FitsNum ((a.c1 + a.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136)) := fitsNum_of_nonneg_lt
    (Int.mul_nonneg (Int.add_nonneg ha.2.1.1 (Int.mul_nonneg ha.2.2.1 (by decide))) (by decide))
    (by
      have h1 : a.c1 + a.c2 * Int.ofNat (2 ^ 136) < P + P * Int.ofNat (2 ^ 136) := by
        have := Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide : (0 : Int) < Int.ofNat (2 ^ 136)); have := ha.2.1.2; omega
      exact Int.mul_lt_mul_of_pos_right h1 (by decide)) (by decide)
  have hpk : a.c0 + (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136) = pack17 a := by
    have := pack17_horner a.c0 a.c1 a.c2
    rw [Int.add_comm a.c1, Int.add_comm a.c0]; exact this
  have hadd2 : FitsNum (a.c0 + (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136)) := by
    rw [hpk]; exact fitsNum_pack17 ha
  have h0 := step1_push s0 (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hblock 0 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_136] at h0
  have h1 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := base + 1 }
    a.c2 136 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 1 (by decide)) (fitsNum_canon ha.2.2) hf136 (by decide) hsh1 rfl
  have h2 := step1_add { s0 with stack := encodeScriptNum (a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := base + 2 }
    a.c1 (a.c2 * Int.ofNat (2 ^ 136)) (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 2 (by decide)) (fitsNum_canon ha.2.1) hsh1 hadd1 rfl
  have h3 := step1_push { s0 with stack := encodeScriptNum (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c0 :: rest, ip := base + 3 }
    (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [s0]; omega) (hblock 3 (by decide)) (by decide) (by decide)
  rw [← encodeScriptNum_136] at h3
  have h4 := step1_lshiftnum { s0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c0 :: rest, ip := base + 4 }
    (a.c1 + a.c2 * Int.ofNat (2 ^ 136)) 136 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; omega) (hblock 4 (by decide)) hadd1 hf136 (by decide) hsh2 rfl
  have h5 := step1_add { s0 with stack := encodeScriptNum ((a.c1 + a.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136)) :: encodeScriptNum a.c0 :: rest, ip := base + 5 }
    a.c0 ((a.c1 + a.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136)) rest rfl hcfg hact (by dsimp [s0]; omega) (hblock 5 (by decide)) (fitsNum_canon ha.1) hsh2 hadd2 rfl
  have htot := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  rw [hpk] at htot
  exact htot

/-- **Certified `fnBody_40` (`SWAP_UNP_EF_PACK17`, 13 B):** swaps under top, unpacks canonical 24B `EF3`
    via `fnBody_6`, and Kronecker-packs into `pack17 (decodeEF3_24 bs)`! -/
theorem cert_fn40_SWAP_UNP_EF_PACK17 :
    FnSpec fnOps_40 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 33 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (top bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧
        sin = top :: bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: top :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, top, bs, rest, hbs, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let a := decodeEF3_24 bs
  let s0 : VmState := {
    ops := fnOps_40, ip := 0, codeSep := cs, stack := top :: bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_swap s0 top bs rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h6b : encodeScriptNum (Int.ofNat 6) = ByteArray.mk #[0x06] :=
    encodeScriptNum_of_pos_bytes 6 [0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := step1_smallInt { s0 with stack := bs :: top :: rest, ip := 1 } 6 rfl hact (by dsimp [s0]; decide) rfl
  rw [h6b] at h1
  have h2 := invoke_spec_fn cert_fn6_UNP_EF
    { s0 with stack := ByteArray.mk #[0x06] :: bs :: top :: rest, ip := 2 }
    (ByteArray.mk #[0x06]) fnBody_6
    (bs :: top :: rest)
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: top :: rest) altOut fnOut 24
    rfl hact (by dsimp [s0]; decide) rfl rfl (fnLookup_of_hasTable htbl fnLookup_6) decode_fnBody_6
    ⟨hcfg, rfl, rfl, rfl, bs, top :: rest, hbs, hcan, rfl, rfl⟩
  have h3 := run_pack17_six fnOps_40 3 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: top :: rest, ip := 3 }
    a (top :: rest) hcan rfl hcfg hact rfl rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3

/-! ## Certified `EF3` Field Operations: `fnBody_2` (`ADDE`), `fnBody_5` (`SUBE`), `fnBody_29` (`MULF`), `fnBody_16` (`ONE_M`) -/

def fnOps_2 : Array Opcode :=
  #[.opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opRot, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opFromAltStack, .opFromAltStack]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_2 : decodeBytecode fnBody_2 = some fnOps_2 := by
  rw [show fnBody_2 = encodeBytecode fnOps_2 by decide]
  exact decodeBytecode_encodeBytecode fnOps_2 (by unfold fnOps_2; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_2` (`ADDE`, 43 B):** exact Goldilocks³ addition `EF3.add a b`. -/
theorem cert_fn2_ADDE :
    FnSpec fnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.add a b).c2 ::
               encodeScriptNum (EF3.add a b).c1 ::
               encodeScriptNum (EF3.add a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_2, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
             encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hsumFits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x + y) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (Int.add_nonneg hx.1 hy.1) (by have := hx.2; have := hy.2; omega : x + y < 2 * P) (by decide)
  have htmAdd : ∀ x y : Int, FpCanon x → FpCanon y → Int.tmod (x + y) P = fAdd x y := fun x y hx hy =>
    tmod_eq_emod_of_nonneg _ _ (Int.add_nonneg hx.1 hy.1) (by decide)
  have haddC := EF3.add_canonical a b
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    3 (encodeScriptNum a.c2)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h2 := step1_add { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    b.c2 a.c2 (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb.2.2) (fitsNum_canon ha.2.2) (hsumFits _ _ hb.2.2 ha.2.2) rfl
  have h3 := step1_push { s0 with stack := encodeScriptNum (b.c2 + a.c2) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h3
  have h4 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (b.c2 + a.c2) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    (b.c2 + a.c2) P (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsumFits _ _ hb.2.2 ha.2.2) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmAdd _ _ hb.2.2 ha.2.2, show fAdd b.c2 a.c2 = fAdd a.c2 b.c2 by unfold fAdd; rw [Int.add_comm]]; exact fitsNum_canon haddC.2.2) rfl
  rw [htmAdd _ _ hb.2.2 ha.2.2, show fAdd b.c2 a.c2 = (EF3.add a b).c2 by unfold EF3.add fAdd; dsimp; rw [Int.add_comm]] at h4
  have h5 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.add a b).c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (encodeScriptNum (EF3.add a b).c2) (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c1
  have h6 := step1_rot { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 6 }
    (encodeScriptNum b.c1) (encodeScriptNum b.c0) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h7 := step1_add { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 7 }
    b.c1 a.c1 (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon hb.2.1) (fitsNum_canon ha.2.1) (hsumFits _ _ hb.2.1 ha.2.1) rfl
  have h8 := step1_push { s0 with stack := encodeScriptNum (b.c1 + a.c1) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 8 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h8
  have h9 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (b.c1 + a.c1) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 9 }
    (b.c1 + a.c1) P (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsumFits _ _ hb.2.1 ha.2.1) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmAdd _ _ hb.2.1 ha.2.1, show fAdd b.c1 a.c1 = fAdd a.c1 b.c1 by unfold fAdd; rw [Int.add_comm]]; exact fitsNum_canon haddC.2.1) rfl
  rw [htmAdd _ _ hb.2.1 ha.2.1, show fAdd b.c1 a.c1 = (EF3.add a b).c1 by unfold EF3.add fAdd; dsimp; rw [Int.add_comm]] at h9
  have h10 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 10 }
    (encodeScriptNum (EF3.add a b).c1) (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c0
  have h11 := step1_add { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 11 }
    a.c0 b.c0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.1) (fitsNum_canon hb.1) (hsumFits _ _ ha.1 hb.1) rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum (a.c0 + b.c0) :: rest, altStack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 12 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h12
  have h13 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c0 + b.c0) :: rest, altStack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 13 }
    (a.c0 + b.c0) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hsumFits _ _ ha.1 hb.1) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmAdd _ _ ha.1 hb.1]; exact fitsNum_canon haddC.1) rfl
  rw [htmAdd _ _ ha.1 hb.1] at h13
  have h14 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.add a b).c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 14 }
    (encodeScriptNum (EF3.add a b).c1) (encodeScriptNum (EF3.add a b).c2 :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h15 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.add a b).c1 :: encodeScriptNum (EF3.add a b).c0 :: rest, altStack := encodeScriptNum (EF3.add a b).c2 :: altOut, ip := 15 }
    (encodeScriptNum (EF3.add a b).c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h6 h7) h8) h9) h10
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h11 h12) h13) h14) h15
  exact runsTo_trans (runsTo_trans hA hB) hC

def fnOps_5 : Array Opcode :=
  #[.opSmallInt 3, .opRoll, .opSwap, .opSub, .push (.direct 9) p2GoldilocksBytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opRot, .opSwap, .opSub, .push (.direct 9) p2GoldilocksBytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opSub, .push (.direct 9) p2GoldilocksBytes, .opAdd, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opFromAltStack, .opFromAltStack]

theorem decode_fnBody_5 : decodeBytecode fnBody_5 = some fnOps_5 :=
  decode_of_list_eq fnBody_5 fnOps_5 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- **Certified `fnBody_5` (`SUBE`, 78 B):** exact Goldilocks³ subtraction `EF3.sub a b`. -/
theorem cert_fn5_SUBE :
    FnSpec fnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub a b).c2 ::
               encodeScriptNum (EF3.sub a b).c1 ::
               encodeScriptNum (EF3.sub a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_5, ip := 0, codeSep := cs,
    stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
             encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hsubFits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x - y) := fun x y hx hy =>
    fitsNum_of_natAbs_lt (x - y) 10 (by omega)
      (by
        have h1 := hx.1; have h2 := hx.2; have h3 := hy.1; have h4 := hy.2
        have hp : P < 1208925819614629174706176 := by decide
        have hpow : (256 : Nat) ^ 10 = 1208925819614629174706176 := by decide
        rw [hpow]; omega)
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have h2pFits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x - y + 2 * P) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := 3 * P)
      (by have := hx.1; have := hy.2; omega)
      (by have := hx.2; have := hy.1; omega) (by decide)
  have htmSub : ∀ x y : Int, FpCanon x → FpCanon y → Int.tmod (x - y + 2 * P) P = fSub x y := fun x y hx hy => by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hx.1; have := hy.2; omega) (by decide)]
    unfold fSub
    rw [show x - y + 2 * P = (x - y + P) + P by omega, Int.add_emod_right]
  have hsubC := EF3.sub_canonical a b
  -- c2
  have h0 := step1_smallInt s0 3 rfl hact (by dsimp [s0]; decide) rfl
  have h1 := step1_roll { s0 with stack := encodeScriptNum 3 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    3 (encodeScriptNum a.c2)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h2 := step1_swap { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    (encodeScriptNum a.c2) (encodeScriptNum b.c2) (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_sub { s0 with stack := encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    a.c2 b.c2 (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.2) (fitsNum_canon hb.2.2) (hsubFits _ _ ha.2.2 hb.2.2) rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum (a.c2 - b.c2) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h4
  have h5 := step1_add { s0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (a.c2 - b.c2) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (a.c2 - b.c2) (2 * P) (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsubFits _ _ ha.2.2 hb.2.2) fitsNum_2P (h2pFits _ _ ha.2.2 hb.2.2) rfl
  have h6 := step1_push { s0 with stack := encodeScriptNum (a.c2 - b.c2 + 2 * P) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h6
  have h7 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c2 - b.c2 + 2 * P) :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 7 }
    (a.c2 - b.c2 + 2 * P) P (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (h2pFits _ _ ha.2.2 hb.2.2) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmSub _ _ ha.2.2 hb.2.2]; exact fitsNum_canon hsubC.2.2) rfl
  rw [htmSub _ _ ha.2.2 hb.2.2] at h7
  have h8 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.sub a b).c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 8 }
    (encodeScriptNum (EF3.sub a b).c2) (encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c1
  have h9 := step1_rot { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 9 }
    (encodeScriptNum b.c1) (encodeScriptNum b.c0) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_swap { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 10 }
    (encodeScriptNum a.c1) (encodeScriptNum b.c1) (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_sub { s0 with stack := encodeScriptNum b.c1 :: encodeScriptNum a.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 11 }
    a.c1 b.c1 (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.1) (fitsNum_canon hb.2.1) (hsubFits _ _ ha.2.1 hb.2.1) rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum (a.c1 - b.c1) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 12 }
    (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h12
  have h13 := step1_add { s0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (a.c1 - b.c1) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 13 }
    (a.c1 - b.c1) (2 * P) (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hsubFits _ _ ha.2.1 hb.2.1) fitsNum_2P (h2pFits _ _ ha.2.1 hb.2.1) rfl
  have h14 := step1_push { s0 with stack := encodeScriptNum (a.c1 - b.c1 + 2 * P) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 14 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h14
  have h15 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c1 - b.c1 + 2 * P) :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 15 }
    (a.c1 - b.c1 + 2 * P) P (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (h2pFits _ _ ha.2.1 hb.2.1) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmSub _ _ ha.2.1 hb.2.1]; exact fitsNum_canon hsubC.2.1) rfl
  rw [htmSub _ _ ha.2.1 hb.2.1] at h15
  have h16 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 16 }
    (encodeScriptNum (EF3.sub a b).c1) (encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c0
  have h17 := step1_sub { s0 with stack := encodeScriptNum b.c0 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 17 }
    a.c0 b.c0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.1) (fitsNum_canon hb.1) (hsubFits _ _ ha.1 hb.1) rfl
  have h18 := step1_push { s0 with stack := encodeScriptNum (a.c0 - b.c0) :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 18 }
    (.direct 9) p2GoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_2P] at h18
  have h19 := step1_add { s0 with stack := encodeScriptNum (2 * P) :: encodeScriptNum (a.c0 - b.c0) :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 19 }
    (a.c0 - b.c0) (2 * P) rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hsubFits _ _ ha.1 hb.1) fitsNum_2P (h2pFits _ _ ha.1 hb.1) rfl
  have h20 := step1_push { s0 with stack := encodeScriptNum (a.c0 - b.c0 + 2 * P) :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 20 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h20
  have h21 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c0 - b.c0 + 2 * P) :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 21 }
    (a.c0 - b.c0 + 2 * P) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (h2pFits _ _ ha.1 hb.1) fitsNum_P pGoldilocks_ne_zero
    (by rw [htmSub _ _ ha.1 hb.1]; exact fitsNum_canon hsubC.1) rfl
  rw [htmSub _ _ ha.1 hb.1] at h21
  have h22 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.sub a b).c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 22 }
    (encodeScriptNum (EF3.sub a b).c1) (encodeScriptNum (EF3.sub a b).c2 :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.sub a b).c1 :: encodeScriptNum (EF3.sub a b).c0 :: rest, altStack := encodeScriptNum (EF3.sub a b).c2 :: altOut, ip := 23 }
    (encodeScriptNum (EF3.sub a b).c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h9 h10) h11) h12) h13) h14) h15) h16
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h17 h18) h19) h20) h21) h22) h23
  exact runsTo_trans (runsTo_trans hA hB) hC

def fnOps_29 : Array Opcode :=
  #[.opTuck, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opTuck, .opMul, .push (.direct 9) pGoldilocksBytes, .opMod, .opToAltStack,
    .opMul, .push (.direct 9) pGoldilocksBytes, .opMod,
    .opFromAltStack, .opFromAltStack]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_29 : decodeBytecode fnBody_29 = some fnOps_29 := by
  rw [show fnBody_29 = encodeBytecode fnOps_29 by decide]
  exact decodeBytecode_encodeBytecode fnOps_29 (by unfold fnOps_29; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_29` (`MULF`, 42 B):** exact base-field scaling `EF3.scale a s`. -/
theorem cert_fn29_MULF :
    FnSpec fnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (s : Int) (rest : List ByteArray),
        a.canonical ∧ FpCanon s ∧
        sin = encodeScriptNum s :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.scale a s).c2 ::
               encodeScriptNum (EF3.scale a s).c1 ::
               encodeScriptNum (EF3.scale a s).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, s, rest, ha, hs, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_29, ip := 0, codeSep := cs,
    stack := encodeScriptNum s :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hmulFits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x * y) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := P * P) (Int.mul_nonneg hx.1 hy.1)
      (by
        have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by have := hx.2; omega) hy.1
        have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by have := hy.2; omega) (by decide)
        have h3 : (P - 1) * (P - 1) < P * P := by decide
        omega) (by decide)
  have htmMul : ∀ x y : Int, FpCanon x → FpCanon y → Int.tmod (x * y) P = fMul x y := fun x y hx hy =>
    tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 hy.1) (by decide)
  have hfmC : ∀ x y : Int, FpCanon (fMul x y) := fun _ _ => ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have h0 := step1_tuck s0 (encodeScriptNum s) (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h1 := step1_mul { s0 with stack := encodeScriptNum s :: encodeScriptNum a.c2 :: encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    a.c2 s (encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.2) (fitsNum_canon hs) (hmulFits _ _ ha.2.2 hs) rfl
  have h2 := step1_push { s0 with stack := encodeScriptNum (a.c2 * s) :: encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h2
  have h3 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c2 * s) :: encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    (a.c2 * s) P (encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hmulFits _ _ ha.2.2 hs) fitsNum_P pGoldilocks_ne_zero (by rw [htmMul _ _ ha.2.2 hs]; exact fitsNum_canon (hfmC _ _)) rfl
  rw [htmMul _ _ ha.2.2 hs] at h3
  have h4 := step1_toAltStack { s0 with stack := encodeScriptNum (fMul a.c2 s) :: encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    (encodeScriptNum (fMul a.c2 s)) (encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h5 := step1_tuck { s0 with stack := encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 5 }
    (encodeScriptNum s) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h6 := step1_mul { s0 with stack := encodeScriptNum s :: encodeScriptNum a.c1 :: encodeScriptNum s :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 6 }
    a.c1 s (encodeScriptNum s :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.2.1) (fitsNum_canon hs) (hmulFits _ _ ha.2.1 hs) rfl
  have h7 := step1_push { s0 with stack := encodeScriptNum (a.c1 * s) :: encodeScriptNum s :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 7 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h7
  have h8 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c1 * s) :: encodeScriptNum s :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 8 }
    (a.c1 * s) P (encodeScriptNum s :: encodeScriptNum a.c0 :: rest)
    rfl hcfg hact (by dsimp [s0]; decide) rfl (hmulFits _ _ ha.2.1 hs) fitsNum_P pGoldilocks_ne_zero (by rw [htmMul _ _ ha.2.1 hs]; exact fitsNum_canon (hfmC _ _)) rfl
  rw [htmMul _ _ ha.2.1 hs] at h8
  have h9 := step1_toAltStack { s0 with stack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum s :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 9 }
    (encodeScriptNum (fMul a.c1 s)) (encodeScriptNum s :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h10 := step1_mul { s0 with stack := encodeScriptNum s :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum (fMul a.c2 s) :: altOut, ip := 10 }
    a.c0 s rest rfl hcfg hact (by dsimp [s0]; decide) rfl (fitsNum_canon ha.1) (fitsNum_canon hs) (hmulFits _ _ ha.1 hs) rfl
  have h11 := step1_push { s0 with stack := encodeScriptNum (a.c0 * s) :: rest, altStack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum (fMul a.c2 s) :: altOut, ip := 11 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at h11
  have h12 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (a.c0 * s) :: rest, altStack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum (fMul a.c2 s) :: altOut, ip := 12 }
    (a.c0 * s) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hmulFits _ _ ha.1 hs) fitsNum_P pGoldilocks_ne_zero (by rw [htmMul _ _ ha.1 hs]; exact fitsNum_canon (hfmC _ _)) rfl
  rw [htmMul _ _ ha.1 hs] at h12
  have h13 := step1_fromAltStack { s0 with stack := encodeScriptNum (fMul a.c0 s) :: rest, altStack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum (fMul a.c2 s) :: altOut, ip := 13 }
    (encodeScriptNum (fMul a.c1 s)) (encodeScriptNum (fMul a.c2 s) :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h14 := step1_fromAltStack { s0 with stack := encodeScriptNum (fMul a.c1 s) :: encodeScriptNum (fMul a.c0 s) :: rest, altStack := encodeScriptNum (fMul a.c2 s) :: altOut, ip := 14 }
    (encodeScriptNum (fMul a.c2 s)) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h5 h6) h7) h8) h9
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14
  exact runsTo_trans (runsTo_trans hA hB) hC

def fnOps_16 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opMod, .opToAltStack,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opMod, .opToAltStack,
    .push (.direct 9) pPlus1Bytes, .opSwap, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opMod,
    .opFromAltStack, .opFromAltStack]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem decode_fnBody_16 : decodeBytecode fnBody_16 = some fnOps_16 := by
  rw [show fnBody_16 = encodeBytecode fnOps_16 by decide]
  exact decodeBytecode_encodeBytecode fnOps_16 (by unfold fnOps_16; rw [List.all_toArray]; decide)

/-- **Certified `fnBody_16` (`ONE_M`, 38 B):** computes `EF3.oneMinus a = 1 - a` in `F_{p³}`
    using 5 compositional calls to `fnBody_17` (`P_CONST`). -/
theorem cert_fn16_ONE_M :
    FnSpec fnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.oneMinus a).c2 ::
               encodeScriptNum (EF3.oneMinus a).c1 ::
               encodeScriptNum (EF3.oneMinus a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let s0 : VmState := {
    ops := fnOps_16, ip := 0, codeSep := cs,
    stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hpSubFits : ∀ x : Int, FpCanon x → FitsNum (P - x) := fun x hx =>
    fitsNum_of_nonneg_lt (by have := hx.2; omega) (by have := hx.1; omega : P - x < P + 1) (by decide)
  have hp1SubFits : ∀ x : Int, FpCanon x → FitsNum (P + 1 - x) := fun x hx =>
    fitsNum_of_nonneg_lt (by have := hx.2; omega) (by have := hx.1; omega : P + 1 - x < P + 2) (by decide)
  have htmNeg : ∀ x : Int, FpCanon x → Int.tmod (P - x) P = fSub 0 x := fun x hx => by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hx.2; omega) (by decide)]
    unfold fSub; congr 1; omega
  have htmOne : ∀ x : Int, FpCanon x → Int.tmod (P + 1 - x) P = fSub 1 x := fun x hx => by
    rw [tmod_eq_emod_of_nonneg _ _ (by have := hx.2; omega) (by decide)]
    unfold fSub; congr 1; omega
  have homC : (EF3.oneMinus a).canonical := EF3.sub_canonical EF3.one a
  have hlk17 := fnLookup_of_hasTable htbl fnLookup_17
  -- c2 -> alt
  have h0 := step1_push s0 (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h1 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 1 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_fnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h2 := step1_swap { s0 with stack := encodeScriptNum P :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 2 }
    (encodeScriptNum P) (encodeScriptNum a.c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h3 := step1_sub { s0 with stack := encodeScriptNum a.c2 :: encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 3 }
    P a.c2 (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl fitsNum_P (fitsNum_canon ha.2.2) (hpSubFits _ ha.2.2) rfl
  have h4 := step1_push { s0 with stack := encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 4 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h5 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 5 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) altOut fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_fnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h6 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P - a.c2) :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 6 }
    (P - a.c2) P (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (hpSubFits _ ha.2.2) fitsNum_P pGoldilocks_ne_zero (by rw [htmNeg _ ha.2.2]; exact fitsNum_canon homC.2.2) rfl
  rw [htmNeg _ ha.2.2] at h6
  have h7 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.oneMinus a).c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, ip := 7 }
    (encodeScriptNum (EF3.oneMinus a).c2) (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c1 -> alt
  have h8 := step1_push { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 8 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h9 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 9 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) (encodeScriptNum (EF3.oneMinus a).c2 :: altOut) fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_fnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h10 := step1_swap { s0 with stack := encodeScriptNum P :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 10 }
    (encodeScriptNum P) (encodeScriptNum a.c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h11 := step1_sub { s0 with stack := encodeScriptNum a.c1 :: encodeScriptNum P :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 11 }
    P a.c1 (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl fitsNum_P (fitsNum_canon ha.2.1) (hpSubFits _ ha.2.1) rfl
  have h12 := step1_push { s0 with stack := encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 12 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h13 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 13 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest)
    (encodeScriptNum P :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest) (encodeScriptNum (EF3.oneMinus a).c2 :: altOut) fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_fnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h14 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P - a.c1) :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 14 }
    (P - a.c1) P (encodeScriptNum a.c0 :: rest) rfl hcfg hact (by dsimp [s0]; decide) rfl (hpSubFits _ ha.2.1) fitsNum_P pGoldilocks_ne_zero (by rw [htmNeg _ ha.2.1]; exact fitsNum_canon homC.2.1) rfl
  rw [htmNeg _ ha.2.1] at h14
  have h15 := step1_toAltStack { s0 with stack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 15 }
    (encodeScriptNum (EF3.oneMinus a).c1) (encodeScriptNum a.c0 :: rest) rfl hact (by dsimp [s0]; decide) rfl rfl
  -- c0
  have h16 := step1_push { s0 with stack := encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 16 }
    (.direct 9) pPlus1Bytes rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pPlus1] at h16
  have h17 := step1_swap { s0 with stack := encodeScriptNum (P + 1) :: encodeScriptNum a.c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 17 }
    (encodeScriptNum (P + 1)) (encodeScriptNum a.c0) rest rfl hact (by dsimp [s0]; decide) rfl rfl
  have h18 := step1_sub { s0 with stack := encodeScriptNum a.c0 :: encodeScriptNum (P + 1) :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 18 }
    (P + 1) a.c0 rest rfl hcfg hact (by dsimp [s0]; decide) rfl fitsNum_P1 (fitsNum_canon ha.1) (hp1SubFits _ ha.1) rfl
  have h19 := step1_push { s0 with stack := encodeScriptNum (P + 1 - a.c0) :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 19 }
    (.direct 1) (ByteArray.mk #[0x11]) rfl hcfg hact (by dsimp [s0]; decide) rfl (by decide) (by decide)
  have h20 := invoke_spec_fn cert_fn17_P_CONST
    { s0 with stack := ByteArray.mk #[0x11] :: encodeScriptNum (P + 1 - a.c0) :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 20 }
    (ByteArray.mk #[0x11]) fnBody_17
    (encodeScriptNum (P + 1 - a.c0) :: rest)
    (encodeScriptNum P :: encodeScriptNum (P + 1 - a.c0) :: rest) (encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut) fnOut 1
    rfl hact (by dsimp [s0]; decide) rfl rfl hlk17 decode_fnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h21 := step1_mod { s0 with stack := encodeScriptNum P :: encodeScriptNum (P + 1 - a.c0) :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 21 }
    (P + 1 - a.c0) P rest rfl hcfg hact (by dsimp [s0]; decide) rfl (hp1SubFits _ ha.1) fitsNum_P pGoldilocks_ne_zero (by rw [htmOne _ ha.1]; exact fitsNum_canon homC.1) rfl
  rw [htmOne _ ha.1] at h21
  have h22 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.oneMinus a).c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 22 }
    (encodeScriptNum (EF3.oneMinus a).c1) (encodeScriptNum (EF3.oneMinus a).c2 :: altOut) rfl hact (by dsimp [s0]; decide) rfl rfl
  have h23 := step1_fromAltStack { s0 with stack := encodeScriptNum (EF3.oneMinus a).c1 :: encodeScriptNum (EF3.oneMinus a).c0 :: rest, altStack := encodeScriptNum (EF3.oneMinus a).c2 :: altOut, ip := 23 }
    (encodeScriptNum (EF3.oneMinus a).c2) altOut rfl hact (by dsimp [s0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h8 h9) h10) h11) h12) h13) h14) h15
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h16 h17) h18) h19) h20) h21) h22) h23
  exact runsTo_trans (runsTo_trans hA hB) hC

end CashVM.WhirD13Cert
