/-
  CashVM.WhirD13Cert
  ===================
  Master Frontier 1 Bytecode Certification Module for shipped `whir-m1-d13`.

  Imports the entire certified tower:
  - `WhirD13CertBase`    : 70 B `R.hex` pinning + 90-fn install + 5-input dispatch + 7 base functions
  - `WhirD13CertArith`   : 14 arithmetic/encoding/packing functions (`UNP_F`/`UNP_EF` iff, `ADDE`, `SUBE`, ...)
  - `WhirD13CertKron`    : 11 Kronecker/Poseidon2-S-box/cross-input functions (`MULE_PK`, `SBOX7_PK`, ...)
  - `WhirD13CertKernels` : 8 MDS/sumcheck-factor/pow5/Fiat-Shamir-loop functions (`M4_PK`, `ME_PK`, `EQ_STEP`, `COLW_STEP`, `POW5`, `SQZ_EF`, ...)

  And certifies directly on the EXACT shipped bytes of `whirD13_blob1`:
  1. **41st full `OP_DEFINE` function — `fnBody_35` (`PK24_TO_17_ALT`, 37 B, 18 ops):**
     direct byte-level 24B-packed `EF3` → 17B-lane Kronecker integer packing while saving TOS to altstack.
  2. **Extracted Sub-Kernel 1 — `fnBody_62.extract 0 14` (`ROLE_T0` checked zero-pad, 14 B, 12 ops):**
     bidirectional **`iff`** certification over `evalOps` proving 0 B witness malleability (`checkedZeroPadSpec 3600 sibs pad`).
  3. **Extracted Sub-Kernel 2 — `fnBody_60.extract 29 82` (`ROLE_HEAD` `CTX` output loop, 53 B, 53 ops):**
     full `OP_BEGIN..OP_UNTIL` loop induction over arbitrary `tx.outputs.size ≥ 1` proving exact
     `SHA256(serializeOutputsVm tx.outputs)` (and bit-exact equality with `WhirD13Spec.serializeOutputs`!).
  4. **Extracted Sub-Kernel 3 — `fnBody_74.extract 204 228` (`MERKLE_PRUNED` climb loop, 24 B, 23 ops):**
     full `OP_BEGIN..OP_UNTIL` loop induction over arbitrary 1-based binary-heap depth `d ≥ 1`
     proving exact iterated SHA-256 Merkle root climb (`merkleHeapClimb`).
  5. **Extracted Sub-Kernel 4 — `fnBody_70.extract 49 118` (`SC_DEG2` sumcheck round algebra, 69 B, 68 ops):**
     compositional proof via `cert_fn6_UNP_EF` (×2), `cert_fn2_ADDE` (×3), `cert_fn5_SUBE` (×2),
     `cert_fn0_MULE` (×2) proving exact `scDeg2RoundSpec claim p0 p2 r` (with `scDeg2_eval0_plus_eval1` soundness!).
  6. **Master Summary Theorem — `whirD13_shipped_certification_summary`** tying together all Frontier 1 results.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`!
-/
import CashVM.WhirD13CertKernels

namespace CashVM.WhirD13Cert

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec

/-! ## 1. 41st Certified Full `OP_DEFINE` Function: `fnBody_35` (`PK24_TO_17_ALT`, 37 B) -/

private def zeros9 : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]

def fnOps_35 : Array Opcode :=
  #[.opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap,
    .push (.direct 9) zeros9, .opCat, .opSwap, .opCat, .opSwap,
    .push (.direct 9) zeros9, .opCat, .opSwap, .opCat, .opBin2Num]

theorem decode_fnBody_35 : decodeBytecode fnBody_35 = some fnOps_35 :=
  decode_of_list_eq fnBody_35 fnOps_35 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem decodeNatLE_append : ∀ (l1 l2 : List UInt8),
    decodeNatLE (l1 ++ l2) = decodeNatLE l1 + decodeNatLE l2 * 256 ^ l1.length
  | [], l2 => by simp [decodeNatLE]
  | b :: bs, l2 => by
    simp only [List.cons_append, decodeNatLE, List.length_cons, Nat.pow_succ]
    rw [decodeNatLE_append bs l2]
    have hmul : (decodeNatLE bs + decodeNatLE l2 * 256 ^ bs.length) * 256 =
        decodeNatLE bs * 256 + decodeNatLE l2 * (256 ^ bs.length * 256) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

private theorem decodeNatLE_append_zeros9 (l : List UInt8) :
    decodeNatLE (l ++ [0, 0, 0, 0, 0, 0, 0, 0, 0]) = decodeNatLE l := by
  rw [decodeNatLE_append]
  have hz : decodeNatLE [0, 0, 0, 0, 0, 0, 0, 0, 0] = 0 := rfl
  rw [hz]; omega

private theorem decode_pk24_to_17 (b0 b1 b2 : ByteArray)
    (h0 : b0.size = 8) (h1 : b1.size = 8) (h2 : b2.size = 8) :
    let c0 := decodeScriptNum (b0 ++ ByteArray.mk #[0x00])
    let c1 := decodeScriptNum (b1 ++ ByteArray.mk #[0x00])
    let c2 := decodeScriptNum (b2 ++ ByteArray.mk #[0x00])
    let a : EF3 := { c0 := c0, c1 := c1, c2 := c2 }
    let packed := ((b0 ++ zeros9) ++ ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])))
    decodeScriptNum packed = pack17 a ∧ packed.data.size = 43 ∧ FitsNum (pack17 a) := by
  intro c0 c1 c2 a packed
  have hl0 : b0.data.toList.length = 8 := h0
  have hl1 : b1.data.toList.length = 8 := h1
  have hl2 : b2.data.toList.length = 8 := h2
  have hc0 : c0 = Int.ofNat (decodeNatLE b0.data.toList) := decodeScriptNum_append_zeroByte b0
  have hc1 : c1 = Int.ofNat (decodeNatLE b1.data.toList) := decodeScriptNum_append_zeroByte b1
  have hc2 : c2 = Int.ofNat (decodeNatLE b2.data.toList) := decodeScriptNum_append_zeroByte b2
  have hlt0 : decodeNatLE b0.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow b0.data.toList; rw [hl0] at this; exact this
  have hlt1 : decodeNatLE b1.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow b1.data.toList; rw [hl1] at this; exact this
  have hlt2 : decodeNatLE b2.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow b2.data.toList; rw [hl2] at this; exact this
  let prefix42 := b0.data.toList ++ [0, 0, 0, 0, 0, 0, 0, 0, 0] ++
                  b1.data.toList ++ [0, 0, 0, 0, 0, 0, 0, 0, 0] ++ b2.data.toList
  have hpackedEq : packed = ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00] := by
    apply ba_ext
    apply Array.ext_iff.mpr
    constructor
    · simp only [packed, zeros9, prefix42, ba_data_append, Array.size_append, List.size_toArray,
                 List.length_append, List.length_cons, List.length_nil]
      change b0.size + 9 + (b1.size + 9 + (b2.size + 1)) = b0.data.toList.length + 9 + b1.data.toList.length + 9 + b2.data.toList.length + 1
      omega
    · intro i hi1 hi2
      have hlist : packed.data.toList = (ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00]).data.toList := by
        simp only [packed, zeros9, prefix42, ba_data_append, Array.toList_append, List.toList_toArray, List.append_assoc]
      have hget : packed.data.toList[i]'(by simpa using hi1) =
          (ByteArray.mk prefix42.toArray ++ ByteArray.mk #[0x00]).data.toList[i]'(by simpa using hi2) := by
        simp only [hlist]
      exact hget
  have hlen : packed.data.size = 43 := by
    rw [hpackedEq, ba_data_append, Array.size_append, List.size_toArray]
    simp only [prefix42, List.length_append, List.length_cons, List.length_nil, hl0, hl1, hl2]
    decide
  have hdec : decodeScriptNum packed = Int.ofNat (decodeNatLE prefix42) := by
    rw [hpackedEq, decodeScriptNum_append_zeroByte]
  have hnat : decodeNatLE prefix42 =
      decodeNatLE b0.data.toList +
      decodeNatLE b1.data.toList * 256 ^ 17 +
      decodeNatLE b2.data.toList * 256 ^ 34 := by
    dsimp only [prefix42]
    rw [decodeNatLE_append, decodeNatLE_append_zeros9,
        decodeNatLE_append, decodeNatLE_append_zeros9]
    simp only [List.length_append, List.length_cons, List.length_nil, hl0, hl1]
  have hpkEq : decodeScriptNum packed = pack17 a := by
    rw [hdec, hnat]
    dsimp only [pack17, a]
    rw [hc0, hc1, hc2]
    have h136 : ((256 ^ 17 : Nat) : Int) = B136 := by decide
    have h272 : ((256 ^ 34 : Nat) : Int) = B272 := by decide
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h136, h272]
  have hfit : FitsNum (pack17 a) := by
    rw [← hpkEq, hdec, hnat]
    refine fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 45)) (Int.natCast_nonneg _) ?_ (by decide)
    have h1 : decodeNatLE b0.data.toList + decodeNatLE b1.data.toList * 256 ^ 17 +
              decodeNatLE b2.data.toList * 256 ^ 34 < 256 ^ 45 := by
      have hpow : 256 ^ 8 + 256 ^ 8 * 256 ^ 17 + 256 ^ 8 * 256 ^ 34 ≤ 256 ^ 45 := by decide
      have hm1 : decodeNatLE b1.data.toList * 256 ^ 17 ≤ 256 ^ 8 * 256 ^ 17 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt1)
      have hm2 : decodeNatLE b2.data.toList * 256 ^ 34 ≤ 256 ^ 8 * 256 ^ 34 := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt2)
      omega
    exact Int.ofNat_lt.mpr h1
  exact ⟨hpkEq, hlen, hfit⟩

/-- **Certified `fnBody_35` (`PK24_TO_17_ALT`, 37 B, 18 ops):** moves top-of-stack `top` to altstack
    and packs a 24-byte `EF3` (`b0 || b1 || b2`) directly into its 17-byte-lane Kronecker integer
    `pack17 (decodeEF3_24 bs)`! -/
theorem cert_fn35_PK24_TO_17_ALT :
    FnSpec fnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 18 ∧ fnOut = fn ∧
      ∃ (top bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = top :: bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest ∧
        altOut = top :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, hfn, top, bs, rest, hbsSz, hsin, hsout, halt⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  let b0 := bs.extract 0 8
  let b1 := bs.extract 8 16
  let b2 := bs.extract 16 24
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbsSz]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbsSz]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbsSz]; decide
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbsSz]; decide
  have hex1 : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hex2 : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have ⟨hpkEq, hpkSz, hpkFit⟩ := decode_pk24_to_17 b0 b1 b2 hb0Sz hb1Sz hb2Sz
  have h8 : FitsNum (Int.ofNat 8) := fitsNum_small 8 (by decide)
  have hs1 : (b2 ++ ByteArray.mk #[0x00]).data.size = 9 := by
    rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
  have hs2 : (b1 ++ zeros9).data.size = 17 := by
    rw [ba_data_append, Array.size_append]; change b1.size + 9 = 17; omega
  have hs3 : ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])).data.size = 26 := by
    rw [ba_data_append, Array.size_append, hs2, hs1]
  have hs4 : (b0 ++ zeros9).data.size = 17 := by
    rw [ba_data_append, Array.size_append]; change b0.size + 9 = 17; omega
  let st0 : VmState := {
    ops := fnOps_35, ip := 0, codeSep := cs, stack := top :: bs :: rest, altStack := alt,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let alt1 := top :: alt
  have h0 := step1_toAltStack st0 top (bs :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_smallInt { st0 with stack := bs :: rest, altStack := alt1, ip := 1 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 8) :: bs :: rest, altStack := alt1, ip := 2 }
    8 bs rest rfl hcfg hact (by dsimp [st0]; decide) rfl h8 rfl (by rw [hbsSz]; decide)
  rw [hbsSz] at h2
  have h3 := step1_smallInt { st0 with stack := bs.extract 8 24 :: b0 :: rest, altStack := alt1, ip := 3 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h4 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 8) :: bs.extract 8 24 :: b0 :: rest, altStack := alt1, ip := 4 }
    8 (bs.extract 8 24) (b0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h8 rfl (by rw [hremSz]; decide)
  rw [hremSz, hex1, hex2] at h4
  have h5 := step1_push { st0 with stack := b2 :: b1 :: b0 :: rest, altStack := alt1, ip := 5 } (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h6 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: b2 :: b1 :: b0 :: rest, altStack := alt1, ip := 6 } b2 (ByteArray.mk #[0x00]) (b1 :: b0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [hs1]; decide)
  have h7 := step1_swap { st0 with stack := (b2 ++ ByteArray.mk #[0x00]) :: b1 :: b0 :: rest, altStack := alt1, ip := 7 } (b2 ++ ByteArray.mk #[0x00]) b1 (b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h8s := step1_push { st0 with stack := b1 :: (b2 ++ ByteArray.mk #[0x00]) :: b0 :: rest, altStack := alt1, ip := 8 } (.direct 9) zeros9 rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h9 := step1_cat { st0 with stack := zeros9 :: b1 :: (b2 ++ ByteArray.mk #[0x00]) :: b0 :: rest, altStack := alt1, ip := 9 } b1 zeros9 ((b2 ++ ByteArray.mk #[0x00]) :: b0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [hs2]; decide)
  have h10 := step1_swap { st0 with stack := (b1 ++ zeros9) :: (b2 ++ ByteArray.mk #[0x00]) :: b0 :: rest, altStack := alt1, ip := 10 } (b1 ++ zeros9) (b2 ++ ByteArray.mk #[0x00]) (b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h11 := step1_cat { st0 with stack := (b2 ++ ByteArray.mk #[0x00]) :: (b1 ++ zeros9) :: b0 :: rest, altStack := alt1, ip := 11 } (b1 ++ zeros9) (b2 ++ ByteArray.mk #[0x00]) (b0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [hs3]; decide)
  have h12 := step1_swap { st0 with stack := ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: b0 :: rest, altStack := alt1, ip := 12 } _ b0 rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h13 := step1_push { st0 with stack := b0 :: ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: rest, altStack := alt1, ip := 13 } (.direct 9) zeros9 rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h14 := step1_cat { st0 with stack := zeros9 :: b0 :: ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: rest, altStack := alt1, ip := 14 } b0 zeros9 (((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [hs4]; decide)
  have h15 := step1_swap { st0 with stack := (b0 ++ zeros9) :: ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: rest, altStack := alt1, ip := 15 } (b0 ++ zeros9) ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h16 := step1_cat { st0 with stack := ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) :: (b0 ++ zeros9) :: rest, altStack := alt1, ip := 16 } (b0 ++ zeros9) ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [hpkSz]; decide)
  have h17 := step1_bin2num { st0 with stack := ((b0 ++ zeros9) ++ ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00]))) :: rest, altStack := alt1, ip := 17 }
    ((b0 ++ zeros9) ++ ((b1 ++ zeros9) ++ (b2 ++ ByteArray.mk #[0x00]))) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl
    (by rw [hpkSz]; decide) (by rw [hpkEq]; exact hpkFit)
  rw [hpkEq] at h17
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8s
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h9 h10) h11) h12) h13) h14) h15) h16) h17
  exact runsTo_trans hA hB

/-! ## 2. Extracted Shipped Sub-Kernel 1: `ROLE_T0` Checked Zero-Pad (`fnBody_62[0..14]`, Bidirectional `iff`) -/

/-- Exact 14-byte prefix of shipped `fnBody_62` (`ROLE_T0`): enforces depth = 3 and
    `pad = 0^{3600 - sibs.size}` with **zero witness malleability**. -/
def roleT0_zeroPad_bytes : ByteArray := fnBody_62.extract 0 14

def roleT0_zeroPad_ops : Array Opcode :=
  #[.opDepth, .opSmallInt 3, .opNumEqualVerify,
    .push .op0 ByteArray.empty, .push (.direct 2) (ByteArray.mk #[0x10, 0x0e]),
    .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify]

set_option maxRecDepth 20000 in
theorem decode_roleT0_zeroPad : decodeBytecode roleT0_zeroPad_bytes = some roleT0_zeroPad_ops :=
  decode_of_list_eq roleT0_zeroPad_bytes roleT0_zeroPad_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem padScriptNum_empty (k : Nat) :
    padScriptNum ByteArray.empty k = some (ByteArray.mk (List.replicate k (0x00 : UInt8)).toArray) := by
  cases k with
  | zero => rfl
  | succ m =>
    unfold padScriptNum padScriptNumBytes
    rw [show ByteArray.empty.data.toList = [] from rfl]
    simp only [List.length_nil, Nat.zero_lt_succ, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte, beq_iff_eq,
               Nat.zero_ne_add_one, splitSign, Nat.sub_zero, Nat.add_sub_cancel, Option.map_some]
    congr 1; congr 1; simp [List.replicate_succ']

private theorem zeroBytes_eq_of_spec (k : Nat) (pad : ByteArray)
    (hsz : pad.size = k) (hz : ∀ i : Nat, (hi : i < pad.size) → pad.data[i]'hi = 0x00) :
    pad = ByteArray.mk (List.replicate k (0x00 : UInt8)).toArray := by
  apply ba_ext
  apply Array.ext
  · change pad.size = (List.replicate k (0x00 : UInt8)).toArray.size
    rw [List.size_toArray, List.length_replicate]; exact hsz
  · intro i hi1 hi2
    rw [hz i hi1]
    simp [List.getElem_replicate]

private theorem pad3600_bytes_eq : ByteArray.mk #[0x10, 0x0e] = encodeScriptNum (Int.ofNat 3600) := by
  symm
  exact encodeScriptNum_of_pos_bytes 3600 [0x10, 0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Certified Shipped `ROLE_T0` Checked Zero-Pad (`fnBody_62[0..14]`, Bidirectional `iff`):**
    On input stack `[pad, sibs, x]` (with `sibs.size ≤ 10000` and `fuel ≥ 12`), executing the exact
    14-byte shipped prefix of `ROLE_T0` via `evalOps` succeeds (`error = none` and leaves `[sibs, x]`)
    **if and only if** `checkedZeroPadSpec 3600 sibs pad` (`sibs.size ≤ 3600 ∧ pad = 0^{3600 - sibs.size}`)! -/
theorem cert_roleT0_checked_zero_pad_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (pad sibs x : ByteArray) (hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (hfuel : fuel ≥ 12) :
    let fin := evalOps roleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
    (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec 3600 sibs pad := by
  intro fin
  have h3600Fit : FitsNum (Int.ofNat 3600) := fitsNum_small 3600 (by decide)
  have hsibsFit : FitsNum (Int.ofNat sibs.size) := fitsNum_small sibs.size (by omega)
  have hdiffFit : FitsNum (Int.ofNat 3600 - Int.ofNat sibs.size) :=
    fitsNum_of_natAbs_lt _ 4 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)
  let st0 : VmState := {
    ops := roleT0_zeroPad_ops, ip := 0, codeSep := 0, stack := [pad, sibs, x],
    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  -- Execute deterministic prefix steps 0..9 (10 steps)
  have h0 := step1_depth st0 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat 3) :: [pad, sibs, x], ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_numEqualVerify { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat 3) :: [pad, sibs, x], ip := 2 }
    3 3 [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl rfl
  have h3 := step1_push { st0 with stack := [pad, sibs, x], ip := 3 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := step1_push { st0 with stack := ByteArray.empty :: [pad, sibs, x], ip := 4 } (.direct 2) (ByteArray.mk #[0x10, 0x0e]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [pad3600_bytes_eq] at h4
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x], ip := 5 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x], ip := 6 }
    3 sibs (encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x]) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h7 := step1_size { st0 with stack := sibs :: encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x], ip := 7 }
    sibs (encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x]) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h8 := step1_nip { st0 with stack := encodeScriptNum (Int.ofNat sibs.size) :: sibs :: encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x], ip := 8 }
    (encodeScriptNum (Int.ofNat sibs.size)) sibs (encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x]) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h9 := step1_sub { st0 with stack := encodeScriptNum (Int.ofNat sibs.size) :: encodeScriptNum (Int.ofNat 3600) :: ByteArray.empty :: [pad, sibs, x], ip := 9 }
    (Int.ofNat 3600) (Int.ofNat sibs.size) (ByteArray.empty :: [pad, sibs, x]) rfl hcfg hact (by dsimp [st0]; decide) rfl h3600Fit hsibsFit hdiffFit rfl
  let st10 : VmState := { st0 with stack := encodeScriptNum (Int.ofNat 3600 - Int.ofNat sibs.size) :: ByteArray.empty :: [pad, sibs, x], ip := 10 }
  have hPre : RunsTo 10 st0 st10 :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8) h9
  have hfin10 : fin = runLoop (fuel - 10) st10 := by
    have h := hPre (fuel - 10)
    rw [show 10 + (fuel - 10) = fuel by omega] at h
    exact h
  constructor
  · -- Soundness: if `fin.error = none`, `checkedZeroPadSpec 3600 sibs pad` MUST hold!
    intro ⟨hok, _⟩
    have hdecDiff : decodeNum cfg (encodeScriptNum (Int.ofNat 3600 - Int.ofNat sibs.size)) =
        .ok (Int.ofNat 3600 - Int.ofNat sibs.size) := decodeNum_okCfg_encode hcfg hdiffFit
    by_cases hle : sibs.size ≤ 3600
    · have hsubEq : Int.ofNat 3600 - Int.ofNat sibs.size = Int.ofNat (3600 - sibs.size) := by
        simp only [Int.ofNat_eq_natCast]; omega
      let zpad := ByteArray.mk (List.replicate (3600 - sibs.size) (0x00 : UInt8)).toArray
      have h10 : RunsTo 1 st10 { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } := by
        have h := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat (3600 - sibs.size)) :: ByteArray.empty :: [pad, sibs, x], ip := 10 }
          (3600 - sibs.size) 0 zpad [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl
          (fitsNum_small (3600 - sibs.size) (by omega)) (by omega) (fitsNum_small 0 (by decide)) rfl
          (padScriptNum_empty (3600 - sibs.size))
        dsimp only [st10]; rw [hsubEq]; exact h
      have hfin11 : fin = runLoop (fuel - 11) { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } := by
        have h := h10 (fuel - 11)
        rw [show 1 + (fuel - 11) = fuel - 10 by omega] at h
        rw [hfin10, h]
      have hbeq : (pad == zpad) = true := by
        by_cases h : (pad == zpad) = true
        · exact h
        · exfalso
          have hf : (pad == zpad) = false := Bool.eq_false_iff.mpr h
          have h11fail : stepOne { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } .opEqualVerify =
              fail { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } .failedVerify := by
            unfold stepOne stepActive
            simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf, fail]
          have hstep11 : RunsTo 1 { st0 with stack := zpad :: [pad, sibs, x], ip := 11 }
              (fail { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } .failedVerify) :=
            runsTo_step_eq _ _ .opEqualVerify rfl (by dsimp [st0]; decide) rfl h11fail
          have h11eq := hstep11 (fuel - 12)
          rw [show 1 + (fuel - 12) = fuel - 11 by omega] at h11eq
          rw [hfin11, h11eq] at hok
          have herr : (runLoop (fuel - 12) (fail { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } .failedVerify)).error = some .failedVerify := by
            cases (fuel - 12) with
            | zero => rfl
            | succ k => unfold runLoop; rfl
          rw [herr] at hok; cases hok
      have hpadEq : pad = zpad := eq_of_beq hbeq
      refine ⟨hle, ?_, ?_⟩
      · rw [hpadEq]; dsimp [zpad]
        change (List.replicate (3600 - sibs.size) (0x00 : UInt8)).toArray.size = _
        rw [List.size_toArray, List.length_replicate]
      · intro i hi; subst hpadEq; simp [zpad, List.getElem_replicate]
    · -- Case `sibs.size > 3600`: step 10 (`OP_NUM2BIN`) fails with `.insufficientLength`!
      exfalso
      have hneg : Int.ofNat 3600 - Int.ofNat sibs.size < 0 := by simp only [Int.ofNat_eq_natCast]; omega
      have h10fail : stepOne st10 .opNum2Bin = fail st10 .insufficientLength := by
        unfold stepOne stepActive
        simp only [st10, st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdecDiff, hneg, fail]
      have hstep10 : RunsTo 1 st10 (fail st10 .insufficientLength) :=
        runsTo_step_eq st10 _ .opNum2Bin rfl (by dsimp [st10, st0]; decide) rfl h10fail
      have h10eq := hstep10 (fuel - 11)
      rw [show 1 + (fuel - 11) = fuel - 10 by omega] at h10eq
      rw [hfin10, h10eq] at hok
      have herr : (runLoop (fuel - 11) (fail st10 .insufficientLength)).error = some .insufficientLength := by
        cases (fuel - 11) with
        | zero => rfl
        | succ k => unfold runLoop; rfl
      rw [herr] at hok; cases hok
  · -- Completeness: `checkedZeroPadSpec 3600 sibs pad` → succeeds cleanly with `[sibs, x]`!
    intro ⟨hle, hsz, hall0⟩
    have hsubEq : Int.ofNat 3600 - Int.ofNat sibs.size = Int.ofNat (3600 - sibs.size) := by
      simp only [Int.ofNat_eq_natCast]; omega
    let zpad := ByteArray.mk (List.replicate (3600 - sibs.size) (0x00 : UInt8)).toArray
    have hpadEq : pad = zpad := zeroBytes_eq_of_spec (3600 - sibs.size) pad hsz hall0
    have h10 : RunsTo 1 st10 { st0 with stack := zpad :: [pad, sibs, x], ip := 11 } := by
      have h := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat (3600 - sibs.size)) :: ByteArray.empty :: [pad, sibs, x], ip := 10 }
        (3600 - sibs.size) 0 zpad [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl
        (fitsNum_small (3600 - sibs.size) (by omega)) (by omega) (fitsNum_small 0 (by decide)) rfl
        (padScriptNum_empty (3600 - sibs.size))
      dsimp only [st10]; rw [hsubEq]; exact h
    have h11 := step1_equalVerify { st0 with stack := zpad :: pad :: [sibs, x], ip := 11 }
      pad zpad [sibs, x] rfl hact (by dsimp [st0]; decide) rfl rfl hpadEq
    have h12 : RunsTo 12 st0 { st0 with stack := [sibs, x], ip := 12 } :=
      runsTo_trans (runsTo_trans hPre h10) h11
    have hfin12 : fin = { st0 with stack := [sibs, x], ip := 12 } := by
      have h := h12 (fuel - 12)
      rw [show 12 + (fuel - 12) = fuel by omega] at h
      have hdone : runLoop (fuel - 12) { st0 with stack := [sibs, x], ip := 12 } = { st0 with stack := [sibs, x], ip := 12 } := by
        cases (fuel - 12) with
        | zero => rfl
        | succ m =>
          unfold runLoop unwindFrames
          have hge : ¬ (12 < roleT0_zeroPad_ops.size) := by decide
          have hge2 : 12 ≥ roleT0_zeroPad_ops.size := by decide
          simp only [st0, hge, hge2, ↓reduceIte, ↓reduceDIte, List.length_nil, List.isEmpty_nil]
      rw [← hdone]; exact h
    rw [hfin12]; exact ⟨rfl, rfl⟩

/-! ## 3. Extracted Shipped Sub-Kernel 2: `ROLE_HEAD` `CTX` Output Loop (`fnBody_60[29..82]`, 53 B) -/

/-- Exact 53-byte `CTX` output-serialization + SHA-256 kernel extracted from shipped `fnBody_60` (`ROLE_HEAD`). -/
def roleHead_ctx_bytes : ByteArray := fnBody_60.extract 29 82

def roleHead_ctx_ops : Array Opcode :=
  #[.opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty,
    .opBegin,
      .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin,
      .opOver, .opOutputTokenCategory, .opSize, .opSmallInt 1, .opNum2Bin, .opSwap, .opCat, .opCat,
      .opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat,
      .opOver, .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat,
      .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat,
      .opSmallInt 3, .opRoll, .opSwap, .opCat,
      .opRot, .opRot, .op1Add, .op2Dup, .opNumEqual,
    .opUntil,
    .opDrop, .opDrop, .opSha256]

set_option maxRecDepth 20000 in
theorem decode_roleHead_ctx : decodeBytecode roleHead_ctx_bytes = some roleHead_ctx_ops :=
  decode_of_list_eq roleHead_ctx_bytes roleHead_ctx_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Exact BCH-2026 CashVM per-output serialization matching `OP_OUTPUT*` introspection opcodes. -/
def serializeOutputVm (o : TxOutput) : ByteArray :=
  let cat := encodeTokenCategory o.token
  let com := encodeTokenCommitment o.token
  let lb  := o.lockingBytecode
  uLeBytes o.valueSatoshis 8
    ++ uLeBytes cat.size 1 ++ cat
    ++ uLeBytes com.size 2 ++ com
    ++ uLeBytes (outputTokenAmount o) 8
    ++ uLeBytes lb.size 4 ++ lb

/-- Recursive prefix serialization `u32le(n) || ser(o_0) || ... || ser(o_{k-1})`. -/
def serializeOutputsVmPrefix (outs : Array TxOutput) : Nat → ByteArray
  | 0 => uLeBytes outs.size 4
  | k + 1 =>
    match outs[k]? with
    | some o => serializeOutputsVmPrefix outs k ++ serializeOutputVm o
    | none => serializeOutputsVmPrefix outs k

/-- Complete CashVM `CTX` output stream `u32le(outs.size) || ser(o_0) || ... || ser(o_{n-1})`. -/
def serializeOutputsVm (outs : Array TxOutput) : ByteArray :=
  serializeOutputsVmPrefix outs outs.size

/-- Every non-token output has identical `serializeOutputVm o = serializeOutput o`! -/
theorem serializeOutputVm_eq_spec_noToken (o : TxOutput) (hnt : o.token = none) :
    serializeOutputVm o = serializeOutput o := by
  simp [serializeOutputVm, serializeOutput, encodeTokenCategory, encodeTokenCommitment,
        outputTokenCategoryBytes, outputTokenCommitmentBytes, hnt]

/-- Well-formedness predicate for outputs serialized by the 53-byte `CTX` loop:
    each field fits in its fixed `OP_NUM2BIN` width and stays within BCH's 10 KB stack-element limit. -/
def OkCtxOutput (o : TxOutput) : Prop :=
  let cat := encodeTokenCategory o.token
  let com := encodeTokenCommitment o.token
  let lb  := o.lockingBytecode
  FitsNum o.valueSatoshis ∧ (padScriptNum (encodeScriptNum o.valueSatoshis) 8).isSome = true ∧
  cat.size < 128 ∧ (padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1).isSome = true ∧
  com.size < 10000 ∧ (padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2).isSome = true ∧
  FitsNum (outputTokenAmount o) ∧ (padScriptNum (encodeScriptNum (outputTokenAmount o)) 8).isSome = true ∧
  lb.size ≤ 10000 ∧ (padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4).isSome = true

private theorem padScriptNum_some_of_isSome (bs : ByteArray) (len : Nat)
    (h : (padScriptNum bs len).isSome = true) :
    padScriptNum bs len = some (match padScriptNum bs len with | some b => b | none => ByteArray.empty) := by
  cases hp : padScriptNum bs len with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some b => rfl

private theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext
  simp only [ba_data_append, Array.append_assoc]

private theorem padScriptNum_nat_u32 (n : Nat) (h : n < 256 ^ 3) :
    (padScriptNum (encodeScriptNum (Int.ofNat n)) 4).isSome = true := by
  have hlen : (encodeScriptNum (Int.ofNat n)).data.toList.length ≤ 4 := by
    have hnat : (encodeNatLE n).length ≤ 3 := encodeNatLE_length_le 3 n h
    change (encodeScriptNumBytes (Int.ofNat n)).length ≤ 4
    cases n with
    | zero => simp [encodeScriptNumBytes]
    | succ m =>
      unfold encodeScriptNumBytes; dsimp only
      have ha := attachSign_length_le false (encodeNatLE (m + 1))
      omega
  unfold padScriptNum padScriptNumBytes
  have hng : ¬ ((encodeScriptNum (Int.ofNat n)).data.toList.length > 4) := by omega
  simp only [hng, ↓reduceIte]
  split <;> rfl

/-- Single iteration of the `CTX` output-serialization loop (`ip = 7..49`, 43 steps):
    serializes `tx.outputs[k]` onto `acc` and increments `k ↦ k + 1`, exiting to `ip = 50` iff `k + 1 = n`! -/
private theorem ctx_loop_body_step (tx : Tx) (idx cs k n : Nat) (o : TxOutput) (acc : ByteArray)
    (rest alt : List ByteArray) (ctrl : List ControlEntry) (fn : List (ByteArray × ByteArray))
    (cfg : VmConfig) (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hkLt : k < n) (hnFit : n < 100000)
    (ho : tx.outputs[k]? = some o) (hokO : OkCtxOutput o)
    (haccSz : (acc ++ serializeOutputVm o).size ≤ 10000) :
    let s7 : VmState := {
      ops := roleHead_ctx_ops, ip := 7, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest,
      altStack := alt, controlStack := .loop 6 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    RunsTo 43 s7
      (if k + 1 = n then
        { s7 with ip := 50, controlStack := ctrl, stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: (acc ++ serializeOutputVm o) :: rest }
      else
        { s7 with ip := 7, stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: (acc ++ serializeOutputVm o) :: rest }) := by
  intro s7
  have hactL : executionIsActive (.loop 6 false :: ctrl) = true := by simp [executionIsActive, hact]
  let cat := encodeTokenCategory o.token
  let com := encodeTokenCommitment o.token
  let lb  := o.lockingBytecode
  let v8  := uLeBytes o.valueSatoshis 8
  let c1  := uLeBytes (Int.ofNat cat.size) 1
  let m2  := uLeBytes (Int.ofNat com.size) 2
  let a8  := uLeBytes (outputTokenAmount o) 8
  let l4  := uLeBytes (Int.ofNat lb.size) 4
  have ⟨hfVal, hpVal, hcatLt, hpCat, hcomLt, hpCom, hfAmt, hpAmt, hlbLe, hpLb⟩ := hokO
  have hpadVal : padScriptNum (encodeScriptNum o.valueSatoshis) 8 = some v8 := by
    dsimp only [v8, uLeBytes]; exact padScriptNum_some_of_isSome _ 8 hpVal
  have hpadCat : padScriptNum (encodeScriptNum (Int.ofNat cat.size)) 1 = some c1 := by
    dsimp only [c1, uLeBytes]; exact padScriptNum_some_of_isSome _ 1 hpCat
  have hpadCom : padScriptNum (encodeScriptNum (Int.ofNat com.size)) 2 = some m2 := by
    dsimp only [m2, uLeBytes]; exact padScriptNum_some_of_isSome _ 2 hpCom
  have hpadAmt : padScriptNum (encodeScriptNum (outputTokenAmount o)) 8 = some a8 := by
    dsimp only [a8, uLeBytes]; exact padScriptNum_some_of_isSome _ 8 hpAmt
  have hpadLb  : padScriptNum (encodeScriptNum (Int.ofNat lb.size)) 4 = some l4 := by
    dsimp only [l4, uLeBytes]; exact padScriptNum_some_of_isSome _ 4 hpLb
  have hserDef : serializeOutputVm o = ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)) := by
    unfold serializeOutputVm
    dsimp only [v8, c1, m2, a8, l4, cat, com, lb]
    simp only [ba_append_assoc, Int.ofNat_eq_natCast]
  have hserSz : ((((v8 ++ (c1 ++ cat)) ++ (m2 ++ com)) ++ a8) ++ (l4 ++ lb)).size ≤ 10000 := by
    rw [← hserDef]
    have hle : (serializeOutputVm o).size ≤ (acc ++ serializeOutputVm o).size := by
      change (serializeOutputVm o).data.size ≤ (acc ++ serializeOutputVm o).data.size
      rw [ba_data_append, Array.size_append]; omega
    omega
  have hsz_add : ∀ x y : ByteArray, (x ++ y).size = x.size + y.size := fun x y => by
    change (x ++ y).data.size = x.data.size + y.data.size; rw [ba_data_append, Array.size_append]
  have hserSum : v8.size + c1.size + cat.size + m2.size + com.size + a8.size + l4.size + lb.size ≤ 10000 := by
    simp only [hsz_add] at hserSz; omega
  have hfk : FitsNum (Int.ofNat k) := fitsNum_small k (by omega)
  have hfn : FitsNum (Int.ofNat n) := fitsNum_small n (by omega)
  have hfk1 : FitsNum (Int.ofNat k + 1) := by
    have : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl; rw [this]; exact fitsNum_small (k + 1) (by omega)
  have hAmtEnc : encodeTokenAmount o.token = encodeScriptNum (outputTokenAmount o) := by
    cases h : o.token with
    | none => simp [encodeTokenAmount, outputTokenAmount, h]; rfl
    | some t => simp [encodeTokenAmount, outputTokenAmount, h]
  let tail := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc :: rest
  -- 7..10: DUP, OUTPUTVALUE, 8, NUM2BIN -> v8
  have h7 := step1_dup s7 (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n) :: acc :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h8 := step1_outputValue { s7 with stack := encodeScriptNum (Int.ofNat k) :: tail, ip := 8 } k o tail rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk rfl ho
  have h9 := step1_smallInt { s7 with stack := encodeScriptNum o.valueSatoshis :: tail, ip := 9 } 8 rfl hactL (by dsimp [s7]; decide) rfl
  have h10 := step1_num2bin { s7 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum o.valueSatoshis :: tail, ip := 10 }
    8 o.valueSatoshis v8 tail rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 8 (by decide)) (by decide) hfVal rfl hpadVal
  -- 11..18: OVER, OUTPUTTOKENCATEGORY, SIZE, 1, NUM2BIN, SWAP, CAT, CAT -> p1
  let p1 := v8 ++ (c1 ++ cat)
  have h11 := step1_over { s7 with stack := v8 :: tail, ip := 11 } v8 (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n) :: acc :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h12 := step1_outputTokenCategory { s7 with stack := encodeScriptNum (Int.ofNat k) :: v8 :: tail, ip := 12 } k o (v8 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk rfl ho
  have h13 := step1_size { s7 with stack := cat :: v8 :: tail, ip := 13 } cat (v8 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h14 := step1_smallInt { s7 with stack := encodeScriptNum (Int.ofNat cat.size) :: cat :: v8 :: tail, ip := 14 } 1 rfl hactL (by dsimp [s7]; decide) rfl
  have h15 := step1_num2bin { s7 with stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (Int.ofNat cat.size) :: cat :: v8 :: tail, ip := 15 }
    1 (Int.ofNat cat.size) c1 (cat :: v8 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 1 (by decide)) (by decide) (fitsNum_small cat.size (by omega)) rfl hpadCat
  have h16 := step1_swap { s7 with stack := c1 :: cat :: v8 :: tail, ip := 16 } c1 cat (v8 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h17 := step1_cat { s7 with stack := cat :: c1 :: v8 :: tail, ip := 17 } c1 cat (v8 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change (c1 ++ cat).size ≤ 10000; rw [hsz_add]; omega)
  have h18 := step1_cat { s7 with stack := (c1 ++ cat) :: v8 :: tail, ip := 18 } v8 (c1 ++ cat) tail rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change p1.size ≤ 10000; simp only [p1, hsz_add]; omega)
  -- 19..26: OVER, OUTPUTTOKENCOMMITMENT, SIZE, 2, NUM2BIN, SWAP, CAT, CAT -> p2
  let p2 := p1 ++ (m2 ++ com)
  have h19 := step1_over { s7 with stack := p1 :: tail, ip := 19 } p1 (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n) :: acc :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h20 := step1_outputTokenCommitment { s7 with stack := encodeScriptNum (Int.ofNat k) :: p1 :: tail, ip := 20 } k o (p1 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk rfl ho (by change com.size ≤ 10000; omega)
  have h21 := step1_size { s7 with stack := com :: p1 :: tail, ip := 21 } com (p1 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h22 := step1_smallInt { s7 with stack := encodeScriptNum (Int.ofNat com.size) :: com :: p1 :: tail, ip := 22 } 2 rfl hactL (by dsimp [s7]; decide) rfl
  have h23 := step1_num2bin { s7 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat com.size) :: com :: p1 :: tail, ip := 23 }
    2 (Int.ofNat com.size) m2 (com :: p1 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 2 (by decide)) (by decide) (fitsNum_small com.size (by omega)) rfl hpadCom
  have h24 := step1_swap { s7 with stack := m2 :: com :: p1 :: tail, ip := 24 } m2 com (p1 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h25 := step1_cat { s7 with stack := com :: m2 :: p1 :: tail, ip := 25 } m2 com (p1 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change (m2 ++ com).size ≤ 10000; rw [hsz_add]; omega)
  have h26 := step1_cat { s7 with stack := (m2 ++ com) :: p1 :: tail, ip := 26 } p1 (m2 ++ com) tail rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change p2.size ≤ 10000; simp only [p2, p1, hsz_add]; omega)
  -- 27..31: OVER, OUTPUTTOKENAMOUNT, 8, NUM2BIN, CAT -> p3
  let p3 := p2 ++ a8
  have h27 := step1_over { s7 with stack := p2 :: tail, ip := 27 } p2 (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n) :: acc :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h28 := step1_outputTokenAmount { s7 with stack := encodeScriptNum (Int.ofNat k) :: p2 :: tail, ip := 28 } k o (p2 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk rfl ho
  rw [hAmtEnc] at h28
  have h29 := step1_smallInt { s7 with stack := encodeScriptNum (outputTokenAmount o) :: p2 :: tail, ip := 29 } 8 rfl hactL (by dsimp [s7]; decide) rfl
  have h30 := step1_num2bin { s7 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum (outputTokenAmount o) :: p2 :: tail, ip := 30 }
    8 (outputTokenAmount o) a8 (p2 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 8 (by decide)) (by decide) hfAmt rfl hpadAmt
  have h31 := step1_cat { s7 with stack := a8 :: p2 :: tail, ip := 31 } p2 a8 tail rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change p3.size ≤ 10000; simp only [p3, p2, p1, hsz_add]; omega)
  -- 32..39: OVER, OUTPUTBYTECODE, SIZE, 4, NUM2BIN, SWAP, CAT, CAT -> ser = p3 ++ (l4 ++ lb)
  let ser := p3 ++ (l4 ++ lb)
  have hserEq : ser = serializeOutputVm o := hserDef.symm
  have h32 := step1_over { s7 with stack := p3 :: tail, ip := 32 } p3 (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n) :: acc :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h33 := step1_outputBytecode { s7 with stack := encodeScriptNum (Int.ofNat k) :: p3 :: tail, ip := 33 } k o (p3 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk rfl ho (by change lb.size ≤ 10000; omega)
  have h34 := step1_size { s7 with stack := lb :: p3 :: tail, ip := 34 } lb (p3 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h35 := step1_smallInt { s7 with stack := encodeScriptNum (Int.ofNat lb.size) :: lb :: p3 :: tail, ip := 35 } 4 rfl hactL (by dsimp [s7]; decide) rfl
  have h36 := step1_num2bin { s7 with stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat lb.size) :: lb :: p3 :: tail, ip := 36 }
    4 (Int.ofNat lb.size) l4 (lb :: p3 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small lb.size (by omega)) rfl hpadLb
  have h37 := step1_swap { s7 with stack := l4 :: lb :: p3 :: tail, ip := 37 } l4 lb (p3 :: tail) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h38 := step1_cat { s7 with stack := lb :: l4 :: p3 :: tail, ip := 38 } l4 lb (p3 :: tail) rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change (l4 ++ lb).size ≤ 10000; rw [hsz_add]; omega)
  have h39 := step1_cat { s7 with stack := (l4 ++ lb) :: p3 :: tail, ip := 39 } p3 (l4 ++ lb) tail rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl (by change ser.size ≤ 10000; rw [hserEq]; exact Nat.le_trans (by change (serializeOutputVm o).data.size ≤ (acc ++ serializeOutputVm o).data.size; rw [ba_data_append, Array.size_append]; omega) haccSz)
  rw [show p3 ++ (l4 ++ lb) = serializeOutputVm o from hserDef.symm] at h39
  -- 40..49: 3 ROLL, SWAP, CAT, ROT, ROT, 1ADD, 2DUP, NUMEQUAL, UNTIL
  let acc' := acc ++ serializeOutputVm o
  have h40 := step1_smallInt { s7 with stack := serializeOutputVm o :: tail, ip := 40 } 3 rfl hactL (by dsimp [s7]; decide) rfl
  have h41 := step1_roll { s7 with stack := encodeScriptNum (Int.ofNat 3) :: serializeOutputVm o :: tail, ip := 41 }
    3 acc (serializeOutputVm o :: tail) (serializeOutputVm o :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest)
    rfl hcfg hactL (by dsimp [s7]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h42 := step1_swap { s7 with stack := acc :: serializeOutputVm o :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest, ip := 42 }
    acc (serializeOutputVm o) (encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h43 := step1_cat { s7 with stack := serializeOutputVm o :: acc :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest, ip := 43 }
    acc (serializeOutputVm o) (encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest) rfl hcfg hactL (by dsimp [s7]; decide) rfl rfl haccSz
  have h44 := step1_rot { s7 with stack := acc' :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: rest, ip := 44 }
    acc' (encodeScriptNum (Int.ofNat k)) (encodeScriptNum (Int.ofNat n)) rest rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h45 := step1_rot { s7 with stack := encodeScriptNum (Int.ofNat n) :: acc' :: encodeScriptNum (Int.ofNat k) :: rest, ip := 45 }
    (encodeScriptNum (Int.ofNat n)) acc' (encodeScriptNum (Int.ofNat k)) rest rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h46 := step1_1add { s7 with stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 46 }
    (Int.ofNat k) (encodeScriptNum (Int.ofNat n) :: acc' :: rest) rfl hcfg hactL (by dsimp [s7]; decide) rfl hfk hfk1 rfl
  have h47 := step1_2dup { s7 with stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 47 }
    (encodeScriptNum (Int.ofNat (k + 1))) (encodeScriptNum (Int.ofNat n)) (acc' :: rest) rfl hactL (by dsimp [s7]; decide) rfl rfl
  have h48 := step1_numEqual { s7 with stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 48 }
    (Int.ofNat n) (Int.ofNat (k + 1)) (encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest)
    rfl hcfg hactL (by dsimp [s7]; decide) rfl hfn hfk1 rfl
  have hP1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h7 h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18
  have hP2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h19 h20) h21) h22) h23) h24) h25) h26) h27) h28) h29) h30) h31
  have hP3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h32 h33) h34) h35) h36) h37) h38) h39) h40) h41) h42) h43) h44) h45) h46) h47) h48
  have hBody : RunsTo 42 s7
      { s7 with stack := encodeBool (decide (Int.ofNat n = Int.ofNat (k + 1))) :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 49 } :=
    runsTo_trans (runsTo_trans hP1 hP2) hP3
  by_cases heq : k + 1 = n
  · rw [ite_eq_left heq]
    have hbT : decide (Int.ofNat n = Int.ofNat (k + 1)) = true := decide_eq_true (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbT] at hBody
    have h49 : RunsTo 1
        { s7 with stack := encodeBool true :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 49 }
        { s7 with stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, controlStack := ctrl, ip := 50 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s7]; decide) rfl
      unfold stepOne; have htb : toBool (encodeBool true) = true := rfl
      simp only [s7, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans hBody h49
  · rw [ite_eq_right heq]
    have hbF : decide (Int.ofNat n = Int.ofNat (k + 1)) = false := decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
    rw [hbF] at hBody
    have h49 : RunsTo 1
        { s7 with stack := encodeBool false :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 49 }
        { s7 with stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum (Int.ofNat n) :: acc' :: rest, ip := 7 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s7]; decide) rfl
      unfold stepOne; have htb : toBool (encodeBool false) = false := rfl
      simp only [s7, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans hBody h49

/-- **Certified Shipped `ROLE_HEAD` `CTX` Output-Commitment Loop (`fnBody_60[29..82]`, 53 B):**
    For ANY transaction `tx` with `1 ≤ tx.outputs.size < 100000`, well-formed outputs, and serialized
    stream `≤ 10,000` bytes, executing the exact 53-byte shipped `CTX` loop takes `10 + 43 * tx.outputs.size`
    steps and pushes **`Sha256.sha256 (serializeOutputsVm tx.outputs)`** onto the stack! -/
theorem cert_roleHead_CTX_loop :
    FnSpec roleHead_ctx_ops (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      1 ≤ tx.outputs.size ∧ tx.outputs.size < 100000 ∧
      (∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk)) ∧
      (serializeOutputsVm tx.outputs).size ≤ 10000 ∧
      cost = 10 + 43 * tx.outputs.size ∧
      sout = Sha256.sha256 (serializeOutputsVm tx.outputs) :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, hpos, hltN, hokAll, htotSz, hcost, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsout
  let n := tx.outputs.size
  have hpN := padScriptNum_nat_u32 n (by omega)
  have hpadN : padScriptNum (encodeScriptNum (Int.ofNat n)) 4 = some (uLeBytes (Int.ofNat n) 4) :=
    padScriptNum_some_of_isSome _ 4 hpN
  let st0 : VmState := {
    ops := roleHead_ctx_ops, ip := 0, codeSep := cs, stack := sin,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..6: TXOUTPUTCOUNT, DUP, 4, NUM2BIN, SWAP, OP_0, BEGIN
  have h0 := step1_txOutputCount st0 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_dup { st0 with stack := encodeScriptNum (Int.ofNat n) :: sin, ip := 1 } (encodeScriptNum (Int.ofNat n)) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have h2 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: sin, ip := 2 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h3 := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat 4) :: encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: sin, ip := 3 }
    4 (Int.ofNat n) (uLeBytes (Int.ofNat n) 4) (encodeScriptNum (Int.ofNat n) :: sin) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_small 4 (by decide)) (by decide) (fitsNum_small n (by omega)) rfl hpadN
  have h4 := step1_swap { st0 with stack := uLeBytes (Int.ofNat n) 4 :: encodeScriptNum (Int.ofNat n) :: sin, ip := 4 }
    (uLeBytes (Int.ofNat n) 4) (encodeScriptNum (Int.ofNat n)) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have h5 := step1_push { st0 with stack := encodeScriptNum (Int.ofNat n) :: uLeBytes (Int.ofNat n) 4 :: sin, ip := 5 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h6 := runsTo_begin { st0 with stack := ByteArray.empty :: encodeScriptNum (Int.ofNat n) :: uLeBytes (Int.ofNat n) 4 :: sin, ip := 6 }
    rfl hact (by dsimp [st0]; decide) rfl
  have hPre : RunsTo 7 st0
      { st0 with ip := 7, controlStack := .loop 6 false :: ctrl, stack := encodeScriptNum (Int.ofNat 0) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVmPrefix tx.outputs 0 :: sin } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
  -- Prefix monotonicity for intermediate size bounds
  have hprefLe : ∀ m : Nat, m ≤ n → (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVm tx.outputs).size := by
    intro m hm
    have hstepLe : ∀ j : Nat, (serializeOutputsVmPrefix tx.outputs j).size ≤ (serializeOutputsVmPrefix tx.outputs (j + 1)).size := by
      intro j
      show (serializeOutputsVmPrefix tx.outputs j).size ≤
        (match tx.outputs[j]? with
         | some o => serializeOutputsVmPrefix tx.outputs j ++ serializeOutputVm o
         | none => serializeOutputsVmPrefix tx.outputs j).size
      cases tx.outputs[j]? with
      | none => exact Nat.le_refl _
      | some o =>
        change (serializeOutputsVmPrefix tx.outputs j).data.size ≤ (serializeOutputsVmPrefix tx.outputs j ++ serializeOutputVm o).data.size
        rw [ba_data_append, Array.size_append]; omega
    have hdiff : ∀ d : Nat, (serializeOutputsVmPrefix tx.outputs m).size ≤ (serializeOutputsVmPrefix tx.outputs (m + d)).size := by
      intro d
      induction d with
      | zero => exact Nat.le_refl _
      | succ d' ih => exact Nat.le_trans ih (hstepLe (m + d'))
    have := hdiff (n - m)
    rw [Nat.add_sub_of_le hm] at this
    exact this
  -- Inductive loop execution for remaining `rem ≥ 1` outputs starting at index `k = n - rem`
  have hloop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ n →
      let k := n - rem
      RunsTo (43 * rem)
        { st0 with ip := 7, controlStack := .loop 6 false :: ctrl, stack := encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVmPrefix tx.outputs k :: sin }
        { st0 with ip := 50, controlStack := ctrl, stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: sin } := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hrLe
      let k := n - (r + 1)
      have hkLt : k < n := by omega
      have hget : tx.outputs[k]? = some (tx.outputs[k]'hkLt) := Array.getElem?_eq_getElem hkLt
      have hnextPref : serializeOutputsVmPrefix tx.outputs (k + 1) =
          serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hkLt) := by
        show (match tx.outputs[k]? with
              | some o => serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm o
              | none => serializeOutputsVmPrefix tx.outputs k) = _
        rw [hget]
      have hszNext : (serializeOutputsVmPrefix tx.outputs k ++ serializeOutputVm (tx.outputs[k]'hkLt)).size ≤ 10000 := by
        rw [← hnextPref]; exact Nat.le_trans (hprefLe (k + 1) (by omega)) htotSz
      have hstep := ctx_loop_body_step tx idx cs k n (tx.outputs[k]'hkLt) (serializeOutputsVmPrefix tx.outputs k)
        sin altOut ctrl fnOut cfg hcfg hact hkLt hltN hget (hokAll k hkLt) hszNext
      dsimp only at hstep
      rw [← hnextPref] at hstep
      cases r with
      | zero =>
        have hk1 : k + 1 = n := by omega
        rw [ite_eq_left hk1] at hstep
        simp only [hk1] at hstep
        exact hstep
      | succ r' =>
        have hne : k + 1 ≠ n := by omega
        rw [ite_eq_right hne] at hstep
        have hk1 : k + 1 = n - (r' + 1) := by omega
        rw [hk1] at hstep
        have hrest := ih (by omega) (by omega)
        have htot := runsTo_trans hstep hrest
        rw [show 43 + 43 * (r' + 1) = 43 * (r' + 1 + 1) by omega] at htot
        exact htot
  have hL := hloop n hpos (Nat.le_refl n)
  rw [Nat.sub_self] at hL
  -- 50..52: DROP, DROP, SHA256
  have h50 := step1_drop { st0 with ip := 50, stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: sin }
    (encodeScriptNum (Int.ofNat n)) (encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h51 := step1_drop { st0 with ip := 51, stack := encodeScriptNum (Int.ofNat n) :: serializeOutputsVm tx.outputs :: sin }
    (encodeScriptNum (Int.ofNat n)) (serializeOutputsVm tx.outputs :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h52 := step1_sha256 { st0 with ip := 52, stack := serializeOutputsVm tx.outputs :: sin }
    (serializeOutputsVm tx.outputs) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans hPre hL) (runsTo_trans (runsTo_trans h50 h51) h52)
  rw [show 7 + 43 * n + (1 + 1 + 1) = 10 + 43 * n by omega] at htot
  exact htot

/-! ## 4. Extracted Shipped Sub-Kernel 3: `MERKLE_PRUNED` Climb Loop (`fnBody_74[204..228]`, 24 B) -/

/-- Exact 24-byte `OP_BEGIN..OP_UNTIL` Merkle climb loop extracted from shipped `fnBody_74` (`MERKLE_PRUNED`). -/
def merklePruned_climb_bytes : ByteArray := fnBody_74.extract 204 228

def merklePruned_climb_ops : Array Opcode :=
  #[.opBegin,
      .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit,
      .opSmallInt 3, .opRoll, .opRot, .opSmallInt 3, .opPick,
      .opSmallInt 2, .opMod, .opIf, .opSwap, .opEndIf,
      .opCat, .opSha256,
      .opRot, .opSmallInt 1, .opRShiftNum, .opRot,
      .opOver, .op1Sub, .opNot,
    .opUntil]

set_option maxRecDepth 20000 in
theorem decode_merklePruned_climb :
    decodeBytecode merklePruned_climb_bytes = some merklePruned_climb_ops :=
  decode_of_list_eq merklePruned_climb_bytes merklePruned_climb_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Mathematical specification of the 1-based binary-heap Merkle root climb:
    consumes `d` consecutive 32-byte siblings from `sibs`, combining `cur` with each sibling
    using `WhirD13Spec.merkleParent nodeIdx cur sib` and advancing `nodeIdx ↦ nodeIdx / 2`. -/
def merkleHeapClimb : Nat → ByteArray → Nat → ByteArray → ByteArray × ByteArray
  | 0, sibs, _, cur => (sibs, cur)
  | d + 1, sibs, nodeIdx, cur =>
    let sib := sibs.extract 0 32
    let sibRem := sibs.extract 32 sibs.size
    let cur' := WhirD13Spec.merkleParent nodeIdx cur sib
    merkleHeapClimb d sibRem (nodeIdx / 2) cur'

private theorem merkle_climb_one_step (sibs cur : ByteArray) (nodeIdx : Nat)
    (rest alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (fn : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (hact : executionIsActive ctrl = true)
    (hnodeGe2 : 2 ≤ nodeIdx) (hnodeLt : nodeIdx < 2 ^ 30)
    (hsibsGe32 : 32 ≤ sibs.size) (hcurSz : cur.size = 32) :
    let sib := sibs.extract 0 32
    let sibRem := sibs.extract 32 sibs.size
    let cur' := WhirD13Spec.merkleParent nodeIdx cur sib
    let s1 : VmState := {
      ops := merklePruned_climb_ops, ip := 1, codeSep := cs,
      stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest,
      altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    RunsTo 22 s1
      (if nodeIdx / 2 = 1 then
        { s1 with ip := 23, controlStack := ctrl, stack := sibRem :: encodeScriptNum (Int.ofNat 1) :: cur' :: rest }
      else
        { s1 with ip := 1, stack := sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest }) := by
  intro sib sibRem cur' s1
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  have h32b : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) := by
    symm; exact encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsibSz : sib.size = 32 := by rw [ba_size_extract sibs 0 32 (by decide)]; omega
  have hfn : FitsNum (Int.ofNat nodeIdx) := fitsNum_small nodeIdx (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfn2 : FitsNum (Int.ofNat (nodeIdx / 2)) := fitsNum_small (nodeIdx / 2) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hfsub : FitsNum (Int.ofNat (nodeIdx / 2 - 1)) := fitsNum_small (nodeIdx / 2 - 1) (by have : 2 ^ 30 = 1073741824 := rfl; omega)
  have hmod : Int.tmod (Int.ofNat nodeIdx) (Int.ofNat 2) = Int.ofNat (nodeIdx % 2) := rfl
  have hfdiv : Int.fdiv (Int.ofNat nodeIdx) (Int.ofNat (2 ^ 1)) = Int.ofNat (nodeIdx / 2) := by
    cases nodeIdx with | zero => omega | succ m => rfl
  -- 1..9: 32, SPLIT, 3, ROLL, ROT, 3, PICK, 2, MOD
  have h1 := step1_push s1 (.direct 1) (ByteArray.mk #[0x20]) rfl hcfg hactL (by dsimp [s1]; decide) rfl (by decide) (by decide)
  rw [h32b] at h1
  have h2 := step1_split { s1 with stack := encodeScriptNum (Int.ofNat 32) :: sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest, ip := 2 }
    32 sibs (encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl (fitsNum_small 32 (by decide)) rfl hsibsGe32
  have h3 := step1_smallInt { s1 with stack := sibRem :: sib :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest, ip := 3 } 3 rfl hactL (by dsimp [s1]; decide) rfl
  have h4 := step1_roll { s1 with stack := encodeScriptNum (Int.ofNat 3) :: sibRem :: sib :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest, ip := 4 }
    3 cur (sibRem :: sib :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest)
    (sibRem :: sib :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h5 := step1_rot { s1 with stack := cur :: sibRem :: sib :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 5 }
    cur sibRem sib (encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h6 := step1_smallInt { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 6 } 3 rfl hactL (by dsimp [s1]; decide) rfl
  have h7 := step1_pick { s1 with stack := encodeScriptNum (Int.ofNat 3) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 7 }
    3 (encodeScriptNum (Int.ofNat nodeIdx)) (sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest)
    rfl hcfg hactL (by dsimp [s1]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h8 := step1_smallInt { s1 with stack := encodeScriptNum (Int.ofNat nodeIdx) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 8 } 2 rfl hactL (by dsimp [s1]; decide) rfl
  have h9 := step1_mod { s1 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat nodeIdx) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 9 }
    (Int.ofNat nodeIdx) (Int.ofNat 2) (sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest)
    rfl hcfg hactL (by dsimp [s1]; decide) rfl hfn (fitsNum_small 2 (by decide)) (by decide) (by rw [hmod]; exact fitsNum_small (nodeIdx % 2) (by omega)) rfl
  rw [hmod] at h9
  have hPre := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 h2) h3) h4) h5) h6) h7) h8) h9
  -- 10..14: IF SWAP ENDIF CAT SHA256 -> cur' :: sibRem :: nodeIdx :: rest
  have hHash : RunsTo 5
      { s1 with stack := encodeScriptNum (Int.ofNat (nodeIdx % 2)) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 10 }
      { s1 with stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 15 } := by
    by_cases hodd : nodeIdx % 2 = 1
    · have h1b : encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01] :=
        encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
      have hcur' : cur' = Sha256.sha256 (sib ++ cur) := by
        dsimp only [cur', WhirD13Spec.merkleParent]; rw [show (nodeIdx % 2 == 0) = false from by rw [hodd]; rfl]; rfl
      rw [hodd, h1b]
      have h10 : RunsTo 1
          { s1 with stack := ByteArray.mk #[0x01] :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 10 }
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 11 } := by
        apply runsTo_step_eq _ _ .opIf rfl (by dsimp [s1]; decide) rfl
        unfold stepOne; have htb : toBool (ByteArray.mk #[0x01]) = true := rfl
        simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hactIf : executionIsActive (.cond true :: .loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
      have h11 := step1_swap { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 11 }
        sib cur (sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hactIf (by dsimp [s1]; decide) rfl rfl
      have h12 : RunsTo 1
          { s1 with stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond true :: .loop 0 false :: ctrl, ip := 12 }
          { s1 with stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .loop 0 false :: ctrl, ip := 13 } := by
        apply runsTo_step_eq _ _ .opEndIf rfl (by dsimp [s1]; decide) rfl; unfold stepOne; rfl
      have h13 := step1_cat { s1 with stack := cur :: sib :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 13 }
        sib cur (sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl
        (by rw [ba_data_append, Array.size_append]; change sib.size + cur.size ≤ 10000; omega)
      have h14 := step1_sha256 { s1 with stack := (sib ++ cur) :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 14 }
        (sib ++ cur) (sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
      rw [← hcur'] at h14
      exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14
    · have heven : nodeIdx % 2 = 0 := by omega
      have hcur' : cur' = Sha256.sha256 (cur ++ sib) := by
        dsimp only [cur', WhirD13Spec.merkleParent]; rw [show (nodeIdx % 2 == 0) = true from by rw [heven]; rfl]; rfl
      rw [heven]
      have h10 : RunsTo 1
          { s1 with stack := encodeScriptNum (Int.ofNat 0) :: sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 10 }
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 11 } := by
        apply runsTo_step_eq _ _ .opIf rfl (by dsimp [s1]; decide) rfl
        unfold stepOne; have htb : toBool (encodeScriptNum (Int.ofNat 0)) = false := rfl
        simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hInact : executionIsActive (.cond false :: .loop 0 false :: ctrl) = false := rfl
      have h11 : RunsTo 1
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 11 }
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 12 } := by
        apply runsTo_step_eq _ _ .opSwap rfl (by dsimp [s1]; decide) rfl; unfold stepOne; simp only [hInact, Bool.not_false, ↓reduceIte]
      have h12 : RunsTo 1
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .cond false :: .loop 0 false :: ctrl, ip := 12 }
          { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, controlStack := .loop 0 false :: ctrl, ip := 13 } := by
        apply runsTo_step_eq _ _ .opEndIf rfl (by dsimp [s1]; decide) rfl; unfold stepOne; rfl
      have h13 := step1_cat { s1 with stack := sib :: cur :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 13 }
        cur sib (sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl rfl
        (by rw [ba_data_append, Array.size_append]; change cur.size + sib.size ≤ 10000; omega)
      have h14 := step1_sha256 { s1 with stack := (cur ++ sib) :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 14 }
        (cur ++ sib) (sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
      rw [← hcur'] at h14
      exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h10 h11) h12) h13) h14
  -- 15..22: ROT, 1, RSHIFTNUM, ROT, OVER, 1SUB, NOT, UNTIL
  have h15 := step1_rot { s1 with stack := cur' :: sibRem :: encodeScriptNum (Int.ofNat nodeIdx) :: rest, ip := 15 }
    cur' sibRem (encodeScriptNum (Int.ofNat nodeIdx)) rest rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h16 := step1_smallInt { s1 with stack := encodeScriptNum (Int.ofNat nodeIdx) :: cur' :: sibRem :: rest, ip := 16 } 1 rfl hactL (by dsimp [s1]; decide) rfl
  have h17 := step1_rshiftnum { s1 with stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (Int.ofNat nodeIdx) :: cur' :: sibRem :: rest, ip := 17 }
    (Int.ofNat nodeIdx) 1 (cur' :: sibRem :: rest) rfl hcfg hactL (by dsimp [s1]; decide) rfl hfn (fitsNum_small 1 (by decide)) (Int.natCast_nonneg _) (by rw [hfdiv]; exact hfn2) rfl
  rw [hfdiv] at h17
  have h18 := step1_rot { s1 with stack := encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: sibRem :: rest, ip := 18 }
    (encodeScriptNum (Int.ofNat (nodeIdx / 2))) cur' sibRem rest rfl hactL (by dsimp [s1]; decide) rfl rfl
  have h19 := step1_over { s1 with stack := sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest, ip := 19 }
    sibRem (encodeScriptNum (Int.ofNat (nodeIdx / 2))) (cur' :: rest) rfl hactL (by dsimp [s1]; decide) rfl rfl
  have hsubEq : Int.ofNat (nodeIdx / 2) - 1 = Int.ofNat (nodeIdx / 2 - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  have h20 := step1_1sub { s1 with stack := encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest, ip := 20 }
    (Int.ofNat (nodeIdx / 2)) (sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest)
    rfl hcfg hactL (by dsimp [s1]; decide) rfl hfn2 (by rw [hsubEq]; exact hfsub) rfl
  have h21 := step1_not { s1 with stack := encodeScriptNum (Int.ofNat (nodeIdx / 2) - 1) :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest, ip := 21 }
    (Int.ofNat (nodeIdx / 2) - 1) (sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest)
    rfl hcfg hactL (by dsimp [s1]; decide) rfl (by rw [hsubEq]; exact hfsub) rfl
  have hMid := runsTo_trans (runsTo_trans hPre hHash)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h15 h16) h17) h18) h19) h20) h21)
  by_cases hdone : nodeIdx / 2 = 1
  · rw [ite_eq_left hdone]
    have hcond : ((Int.ofNat (nodeIdx / 2) - 1 == 0) = true) := by rw [hdone]; rfl
    have h1b : encodeScriptNum (1 : Int) = ByteArray.mk #[0x01] :=
      encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hcond, hdone] at hMid
    have h22 : RunsTo 1
        { s1 with stack := encodeScriptNum (1 : Int) :: sibRem :: encodeScriptNum (Int.ofNat 1) :: cur' :: rest, ip := 22 }
        { s1 with stack := sibRem :: encodeScriptNum (Int.ofNat 1) :: cur' :: rest, controlStack := ctrl, ip := 23 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s1]; decide) rfl
      unfold stepOne; have htb : toBool (encodeScriptNum (1 : Int)) = true := by rw [h1b]; rfl
      simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans hMid h22
  · rw [ite_eq_right hdone]
    have hcond : ((Int.ofNat (nodeIdx / 2) - 1 == 0) = false) := by
      have : Int.ofNat (nodeIdx / 2) - 1 ≠ 0 := by simp only [Int.ofNat_eq_natCast]; omega
      exact beq_false_of_ne this
    rw [hcond] at hMid
    have h22 : RunsTo 1
        { s1 with stack := encodeScriptNum (0 : Int) :: sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest, ip := 22 }
        { s1 with stack := sibRem :: encodeScriptNum (Int.ofNat (nodeIdx / 2)) :: cur' :: rest, ip := 1 } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [s1]; decide) rfl
      unfold stepOne; have htb : toBool (encodeScriptNum (0 : Int)) = false := rfl
      simp only [s1, hactL, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runsTo_trans hMid h22

/-- **Certified Shipped `MERKLE_PRUNED` Multi-Level Climb Loop (`fnBody_74[204..228]`, 24 B):**
    For ANY tree depth `d ≥ 1` (`1 ≤ d < 30`) and ANY 1-based heap node index `2^d ≤ nodeIdx < 2^(d+1)`,
    executing the exact 24-byte shipped climb loop takes `1 + 22 * d` steps, consumes `32 * d` bytes
    of sibling hashes, climbs to heap root `1`, and produces **`merkleHeapClimb d sibs nodeIdx cur`**! -/
theorem cert_merklePruned_climb_loop :
    FnSpec merklePruned_climb_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (d nodeIdx : Nat) (sibs cur : ByteArray) (rest : List ByteArray),
        1 ≤ d ∧ d < 30 ∧ 2 ^ d ≤ nodeIdx ∧ nodeIdx < 2 ^ (d + 1) ∧
        32 * d ≤ sibs.size ∧ cur.size = 32 ∧
        cost = 1 + 22 * d ∧
        let (sibRem, root) := merkleHeapClimb d sibs nodeIdx cur
        sin = sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest ∧
        sout = sibRem :: encodeScriptNum (Int.ofNat 1) :: root :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, halt, hfn, d, nodeIdx, sibs, cur, rest, hd1, hdLt, hlo, hhi, hsibSz, hcurSz, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  let s0 : VmState := {
    ops := merklePruned_climb_ops, ip := 0, codeSep := cs,
    stack := sibs :: encodeScriptNum (Int.ofNat nodeIdx) :: cur :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hbeg := runsTo_begin s0 rfl hact (by dsimp [s0]; decide) rfl
  have hloop : ∀ (k : Nat) (ni : Nat) (sb cu : ByteArray),
      1 ≤ k → k < 30 → 2 ^ k ≤ ni → ni < 2 ^ (k + 1) → 32 * k ≤ sb.size → cu.size = 32 →
      let (sbRem, root) := merkleHeapClimb k sb ni cu
      RunsTo (22 * k)
        { s0 with ip := 1, controlStack := .loop 0 false :: ctrl, stack := sb :: encodeScriptNum (Int.ofNat ni) :: cu :: rest }
        { s0 with ip := 23, controlStack := ctrl, stack := sbRem :: encodeScriptNum (Int.ofNat 1) :: root :: rest } := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro ni sb cu _ hmLt hlo' hhi' hsb' hcu'
      have hniGe2 : 2 ≤ ni := by
        have h1 : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hniLt : ni < 2 ^ 30 := by
        have h1 : 2 ^ (m + 1 + 1) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hstep := merkle_climb_one_step sb cu ni rest altOut cs ctrl fnOut tx idx cfg hcfg hact
        hniGe2 hniLt (by omega) hcu'
      dsimp only at hstep
      cases m with
      | zero =>
        have hdiv1 : ni / 2 = 1 := by
          have : 2 ≤ ni ∧ ni < 4 := ⟨hlo', hhi'⟩; omega
        rw [ite_eq_left hdiv1] at hstep
        simpa [merkleHeapClimb] using hstep
      | succ m' =>
        have hpowLo : 2 ^ (m' + 1) ≤ ni / 2 := by
          have h1 : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ]; omega
          omega
        have hpowHi : ni / 2 < 2 ^ (m' + 1 + 1) := by
          have h1 : 2 * 2 ^ (m' + 1 + 1) = 2 ^ (m' + 1 + 1 + 1) := by rw [Nat.pow_succ]; omega
          exact Nat.div_lt_of_lt_mul (by rw [h1]; exact hhi')
        have hne1 : ni / 2 ≠ 1 := by
          have h1 : 2 ^ 1 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [ite_eq_right hne1] at hstep
        have hremSz : 32 * (m' + 1) ≤ (sb.extract 32 sb.size).size := by
          rw [ba_size_extract sb 32 sb.size (by omega)]; omega
        have hcu'Sz : (WhirD13Spec.merkleParent ni cu (sb.extract 0 32)).size = 32 := by
          unfold WhirD13Spec.merkleParent; split <;> exact sha256_size _
        have hrest := ih (ni / 2) (sb.extract 32 sb.size) (WhirD13Spec.merkleParent ni cu (sb.extract 0 32))
          (by omega) (by omega) hpowLo hpowHi hremSz hcu'Sz
        have htot := runsTo_trans hstep hrest
        rw [show 22 + 22 * (m' + 1) = 22 * (m' + 1 + 1) by omega] at htot
        simpa [merkleHeapClimb] using htot
  exact runsTo_trans hbeg (hloop d nodeIdx sibs cur hd1 hdLt hlo hhi hsibSz hcurSz)

/-! ## 5. Extracted Shipped Sub-Kernel 4: `SC_DEG2` Round Algebra (`fnBody_70[49..118]`, 69 B) -/

/-- Exact 69-byte degree-2 sumcheck round evaluation kernel extracted from shipped `fnBody_70` (`SC_DEG2`). -/
def scDeg2_round_bytes : ByteArray := fnBody_70.extract 49 118

def scDeg2_round_ops : Array Opcode :=
  #[.opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
    .opSmallInt 6, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 6, .opInvoke,
    .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opSmallInt 2, .opInvoke, .opSmallInt 5, .opInvoke,
    .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick,
    .opSmallInt 5, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opToAltStack, .opToAltStack, .opToAltStack,
    .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll,
    .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke]

set_option maxRecDepth 20000 in
theorem decode_scDeg2_round :
    decodeBytecode scDeg2_round_bytes = some scDeg2_round_ops :=
  decode_of_list_eq scDeg2_round_bytes scDeg2_round_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul; congr 1
  · congr 1
    have h0 : a.c0 * b.c0 = b.c0 * a.c0 := Int.mul_comm _ _
    have h1 : a.c1 * b.c2 = b.c2 * a.c1 := Int.mul_comm _ _
    have h2 : a.c2 * b.c1 = b.c1 * a.c2 := Int.mul_comm _ _
    omega
  · congr 1
    have h0 : a.c0 * b.c1 = b.c1 * a.c0 := Int.mul_comm _ _
    have h1 : a.c1 * b.c0 = b.c0 * a.c1 := Int.mul_comm _ _
    have h2 : a.c2 * b.c2 = b.c2 * a.c2 := Int.mul_comm _ _
    omega
  · congr 1
    have h0 : a.c0 * b.c2 = b.c2 * a.c0 := Int.mul_comm _ _
    have h1 : a.c1 * b.c1 = b.c1 * a.c1 := Int.mul_comm _ _
    have h2 : a.c2 * b.c0 = b.c0 * a.c2 := Int.mul_comm _ _
    omega

/-- **Certified Shipped `SC_DEG2` Round Kernel (`fnBody_70[49..118]`, 69 B, 68 ops):**
    Composes 2× `UNP_EF` (`6`), 3× `ADDE` (`2`), 2× `SUBE` (`5`), and 2× `MULE` (`0`) to unpack
    canonical `(p0, p2)` from the 48-byte round message, derive `p1 = claim - 2·p0 - p2`, and
    evaluate **`scDeg2RoundSpec claim p0 p2 r = p0 + r·(p1 + r·p2)`**! -/
theorem cert_scDeg2_round_kernel :
    FnSpec scDeg2_round_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13Table fn ∧ cost = 304 ∧ fnOut = fn ∧
      ∃ (claim r : EF3) (fs' msgRem msg48 : ByteArray) (rest altRest : List ByteArray),
        claim.canonical ∧ r.canonical ∧ msg48.size = 48 ∧
        let p0 := decodeEF3_24 (msg48.extract 0 24)
        let p2 := decodeEF3_24 (msg48.extract 24 48)
        p0.canonical ∧ p2.canonical ∧
        let claim' := scDeg2RoundSpec claim p0 p2 r
        sin = fs' :: msgRem :: msg48 ::
              encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest ∧
        alt = encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altRest ∧
        sout = encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               fs' :: msgRem :: rest ∧
        altOut = altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, claim, r, fs', msgRem, msg48, rest, altRest,
     hclaimC, hrC, hmsgSz, hp0C, hp2C, hsin, haltIn, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst haltIn; subst hsout; subst haltOut
  let b0 := msg48.extract 0 24
  let b2 := msg48.extract 24 48
  let p0 := decodeEF3_24 b0
  let p2 := decodeEF3_24 b2
  let twoP0 := EF3.add p0 p0
  let t1 := EF3.sub claim twoP0
  let p1 := EF3.sub t1 p2
  let rp2 := EF3.mul r p2
  let mid := EF3.add p1 rp2
  let midr := EF3.mul mid r
  let claim' := EF3.add p0 midr
  have hclaimEq : claim' = scDeg2RoundSpec claim p0 p2 r := by
    dsimp only [claim', midr, mid, rp2, p1, t1, twoP0, scDeg2RoundSpec]
    rw [ef3_mul_comm mid r]
  have hb0Sz : b0.size = 24 := by rw [ba_size_extract msg48 0 24 (by decide), hmsgSz]; decide
  have hb2Sz : b2.size = 24 := by rw [ba_size_extract msg48 24 48 (by decide), hmsgSz]; decide
  have htwoP0C : twoP0.canonical := EF3.add_canonical _ _
  have ht1C : t1.canonical := EF3.sub_canonical _ _
  have hp1C : p1.canonical := EF3.sub_canonical _ _
  have hrp2C : rp2.canonical := EF3.mul_canonical _ _
  have hmidC : mid.canonical := EF3.add_canonical _ _
  have hmidrC : midr.canonical := EF3.mul_canonical _ _
  have h24b : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) := by
    symm; exact encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6b : encodeScriptNum (Int.ofNat 6) = ByteArray.mk #[0x06] :=
    encodeScriptNum_of_pos_bytes 6 [0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5b : encodeScriptNum (Int.ofNat 5) = ByteArray.mk #[0x05] :=
    encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2b : encodeScriptNum (Int.ofNat 2) = ByteArray.mk #[0x02] :=
    encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf10 := fitsNum_small 10 (by decide); have hf11 := fitsNum_small 11 (by decide)
  let baseR := fs' :: msgRem :: rest
  let clBase := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest
  let st0 : VmState := {
    ops := scDeg2_round_ops, ip := 0, codeSep := cs,
    stack := fs' :: msgRem :: msg48 :: clBase,
    altStack := encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  -- 0..8: ROT, 24 SPLIT, UNP_EF(b2), 3 ROLL, UNP_EF(b0)
  have h0 := step1_rot st0 fs' msgRem msg48 clBase rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_push { st0 with stack := msg48 :: fs' :: msgRem :: clBase, ip := 1 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h24b] at h1
  have h2 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 24) :: msg48 :: fs' :: msgRem :: clBase, ip := 2 }
    24 msg48 (fs' :: msgRem :: clBase) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by rw [hmsgSz]; decide)
  rw [hmsgSz] at h2
  have h3 := step1_smallInt { st0 with stack := b2 :: b0 :: fs' :: msgRem :: clBase, ip := 3 } 6 rfl hact (by dsimp [st0]; decide) rfl
  rw [h6b] at h3
  have h4 := invoke_spec_fn cert_fn6_UNP_EF
    { st0 with stack := ByteArray.mk #[0x06] :: b2 :: b0 :: fs' :: msgRem :: clBase, ip := 4 }
    (ByteArray.mk #[0x06]) fnBody_6 (b2 :: b0 :: fs' :: msgRem :: clBase)
    (encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase)
    st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_6) decode_fnBody_6 ⟨hcfg, rfl, rfl, rfl, b2, b0 :: fs' :: msgRem :: clBase, hb2Sz, hp2C, rfl, rfl⟩
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase, ip := 5 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase, ip := 6 }
    3 b0 _ (encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf3 rfl rfl
  have h7 := step1_smallInt { st0 with stack := b0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase, ip := 7 } 6 rfl hact (by dsimp [st0]; decide) rfl
  rw [h6b] at h7
  let p0p2Cl := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase
  have h8 := invoke_spec_fn cert_fn6_UNP_EF
    { st0 with stack := ByteArray.mk #[0x06] :: b0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase, ip := 8 }
    (ByteArray.mk #[0x06]) fnBody_6 _ p0p2Cl st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_6) decode_fnBody_6 ⟨hcfg, rfl, rfl, rfl, b0, _, hb0Sz, hp0C, rfl, rfl⟩
  -- 9..14: 10 ROLL ×3 (bring claim to top)
  let p0p2Base := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                  encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: baseR
  have h9 := step1_smallInt { st0 with stack := p0p2Cl, ip := 9 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h10 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: p0p2Cl, ip := 10 }
    10 (encodeScriptNum claim.c0) p0p2Cl
    (encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem ::
     encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  have h11 := step1_smallInt { st0 with stack := encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest, ip := 11 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h12 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest, ip := 12 }
    10 (encodeScriptNum claim.c1) _
    (encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem ::
     encodeScriptNum claim.c2 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  have h13 := step1_smallInt { st0 with stack := encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: rest, ip := 13 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h14 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: rest, ip := 14 }
    10 (encodeScriptNum claim.c2) _ (encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: p0p2Base)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  -- 15..30: 5 PICK ×3, 2 PICK ×3, ADDE (2), SUBE (5) -> t1 = claim - 2*p0
  let clStk := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: p0p2Base
  have h15 := step1_smallInt { st0 with stack := clStk, ip := 15 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h16 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: clStk, ip := 16 } 5 (encodeScriptNum p0.c0) clStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h17 := step1_smallInt { st0 with stack := encodeScriptNum p0.c0 :: clStk, ip := 17 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h18 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum p0.c0 :: clStk, ip := 18 } 5 (encodeScriptNum p0.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h19 := step1_smallInt { st0 with stack := encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk, ip := 19 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h20 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk, ip := 20 } 5 (encodeScriptNum p0.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  let p0ClStk := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk
  have h21 := step1_smallInt { st0 with stack := p0ClStk, ip := 21 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h22 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: p0ClStk, ip := 22 } 2 (encodeScriptNum p0.c0) p0ClStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h23 := step1_smallInt { st0 with stack := encodeScriptNum p0.c0 :: p0ClStk, ip := 23 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h24 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum p0.c0 :: p0ClStk, ip := 24 } 2 (encodeScriptNum p0.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h25 := step1_smallInt { st0 with stack := encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 25 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 26 } 2 (encodeScriptNum p0.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h27 := step1_smallInt { st0 with stack := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 27 } 2 rfl hact (by dsimp [st0]; decide) rfl
  rw [h2b] at h27
  have h28 := invoke_spec_fn cert_fn2_ADDE
    { st0 with stack := ByteArray.mk #[0x02] :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 28 }
    (ByteArray.mk #[0x02]) fnBody_2 _ (encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk)
    st0.altStack fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_2) decode_fnBody_2 ⟨hcfg, rfl, rfl, rfl, p0, p0, clStk, hp0C, hp0C, rfl, rfl⟩
  have h29 := step1_smallInt { st0 with stack := encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk, ip := 29 } 5 rfl hact (by dsimp [st0]; decide) rfl
  rw [h5b] at h29
  let t1Stk := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: p0p2Base
  have h30 := invoke_spec_fn cert_fn5_SUBE
    { st0 with stack := ByteArray.mk #[0x05] :: encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk, ip := 30 }
    (ByteArray.mk #[0x05]) fnBody_5 _ t1Stk st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_5) decode_fnBody_5 ⟨hcfg, rfl, rfl, rfl, claim, twoP0, p0p2Base, hclaimC, htwoP0C, rfl, rfl⟩
  -- 31..38: 8 PICK ×3 (copy p2), SUBE (5) -> p1
  have h31 := step1_smallInt { st0 with stack := t1Stk, ip := 31 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h32 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: t1Stk, ip := 32 } 8 (encodeScriptNum p2.c0) t1Stk rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h33 := step1_smallInt { st0 with stack := encodeScriptNum p2.c0 :: t1Stk, ip := 33 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h34 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum p2.c0 :: t1Stk, ip := 34 } 8 (encodeScriptNum p2.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h35 := step1_smallInt { st0 with stack := encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 35 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h36 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 36 } 8 (encodeScriptNum p2.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h37 := step1_smallInt { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 37 } 5 rfl hact (by dsimp [st0]; decide) rfl
  rw [h5b] at h37
  let p1Stk := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: p0p2Base
  have h38 := invoke_spec_fn cert_fn5_SUBE
    { st0 with stack := ByteArray.mk #[0x05] :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 38 }
    (ByteArray.mk #[0x05]) fnBody_5 _ p1Stk st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_5) decode_fnBody_5 ⟨hcfg, rfl, rfl, rfl, t1, p2, p0p2Base, ht1C, hp2C, rfl, rfl⟩
  -- 39..50: FROMALT ×3, 2 PICK ×3, TOALT ×3 (r on main + r saved back on alt)
  have h39 := step1_fromAltStack { st0 with stack := p1Stk, ip := 39 } (encodeScriptNum r.c0) (encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h40 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c0 :: p1Stk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 40 } (encodeScriptNum r.c1) (encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h41 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1Stk, altStack := encodeScriptNum r.c2 :: altOut, ip := 41 } (encodeScriptNum r.c2) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  let rP1Stk := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1Stk
  have h42 := step1_smallInt { st0 with stack := rP1Stk, altStack := altOut, ip := 42 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h43 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: rP1Stk, altStack := altOut, ip := 43 } 2 (encodeScriptNum r.c0) rP1Stk rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h44 := step1_smallInt { st0 with stack := encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 44 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h45 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 45 } 2 (encodeScriptNum r.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h46 := step1_smallInt { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 46 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h47 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 47 } 2 (encodeScriptNum r.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h48 := step1_toAltStack { st0 with stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 48 } (encodeScriptNum r.c2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h49 := step1_toAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := encodeScriptNum r.c2 :: altOut, ip := 49 } (encodeScriptNum r.c1) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h50 := step1_toAltStack { st0 with stack := encodeScriptNum r.c0 :: rP1Stk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 50 } (encodeScriptNum r.c0) rP1Stk rfl hact (by dsimp [st0]; decide) rfl rfl
  -- 51..67: 11 ROLL ×3 (p2), MULE (0), ADDE (2), FROMALT ×3 (r), MULE (0), ADDE (2) -> claim'
  let p1p0Base := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
                  encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: baseR
  have h51 := step1_smallInt { st0 with stack := rP1Stk, ip := 51 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h52 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: rP1Stk, ip := 52 }
    11 (encodeScriptNum p2.c0) rP1Stk
    (encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
     encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
     encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR) rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h53 := step1_smallInt { st0 with stack := encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR, ip := 53 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h54 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR, ip := 54 }
    11 (encodeScriptNum p2.c1) _
    (encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
     encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
     encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: baseR) rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h55 := step1_smallInt { st0 with stack := encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: baseR, ip := 55 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h56 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: baseR, ip := 56 }
    11 (encodeScriptNum p2.c2) _
    (encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base)
    rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h57 := step1_push { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base, ip := 57 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h58 := invoke_spec_fn cert_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base, ip := 58 }
    ByteArray.empty fnBody_0 _ (encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base)
    st0.altStack fnOut 46 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, r, p2, p1p0Base, hrC, hp2C, rfl, rfl⟩
  have h59 := step1_smallInt { st0 with stack := encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base, ip := 59 } 2 rfl hact (by dsimp [st0]; decide) rfl
  rw [h2b] at h59
  let p0Base := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: baseR
  let midStk := encodeScriptNum mid.c2 :: encodeScriptNum mid.c1 :: encodeScriptNum mid.c0 :: p0Base
  have h60 := invoke_spec_fn cert_fn2_ADDE
    { st0 with stack := ByteArray.mk #[0x02] :: encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base, ip := 60 }
    (ByteArray.mk #[0x02]) fnBody_2 _ midStk st0.altStack fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_2) decode_fnBody_2 ⟨hcfg, rfl, rfl, rfl, p1, rp2, p0Base, hp1C, hrp2C, rfl, rfl⟩
  have h61 := step1_fromAltStack { st0 with stack := midStk, ip := 61 } (encodeScriptNum r.c0) (encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h62 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c0 :: midStk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 62 } (encodeScriptNum r.c1) (encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h63 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := encodeScriptNum r.c2 :: altOut, ip := 63 } (encodeScriptNum r.c2) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have h64 := step1_push { st0 with stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := altOut, ip := 64 }
    .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h65 := invoke_spec_fn cert_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := altOut, ip := 65 }
    ByteArray.empty fnBody_0 _ (encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base)
    altOut fnOut 46 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_0) decode_fnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, mid, r, p0Base, hmidC, hrC, rfl, rfl⟩
  have h66 := step1_smallInt { st0 with stack := encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base, altStack := altOut, ip := 66 } 2 rfl hact (by dsimp [st0]; decide) rfl
  rw [h2b] at h66
  have h67 := invoke_spec_fn cert_fn2_ADDE
    { st0 with stack := ByteArray.mk #[0x02] :: encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base, altStack := altOut, ip := 67 }
    (ByteArray.mk #[0x02]) fnBody_2 _ (encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 :: baseR)
    altOut fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl
    (fnLookup_of_hasTable htbl fnLookup_2) decode_fnBody_2 ⟨hcfg, rfl, rfl, rfl, p0, midr, baseR, hp0C, hmidrC, rfl, rfl⟩
  rw [hclaimEq] at h67
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h9 h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28) h29) h30
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h31 h32) h33) h34) h35) h36) h37) h38
  have g4 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h39 h40) h41) h42) h43) h44) h45) h46) h47) h48) h49) h50
  have g5 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h51 h52) h53) h54) h55) h56) h57) h58) h59) h60
  have g6 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h61 h62) h63) h64) h65) h66) h67
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3) g4) g5) g6

/-! ## 6. Master End-to-End Frontier 1 Certification Summary -/

/-- **Master Frontier 1 Certification Summary Theorem:**
    Bundles the pure-kernel cryptographic & decoding proofs on the exact shipped bytes of
    `whir-m1-d13` (`R.hex`, 70 B; `blob1.hex`, 9,877 B):
    1. `SHA256(whirD13_blob1) = whirD13_codeHash` (exact 32-byte hash pinned inside `R.hex`).
    2. `decodeBytecode whirD13_R = some whirD13_R_ops` (exact 70 B AST).
    3. `decodeBytecode whirD13_blob1 = some whirD13_blob1_ops` (exact 9,877 B AST, 90 `OP_DEFINE`s + dispatch).
    4. All 4 extracted sub-kernels decode bit-for-bit from `whirD13_blob1`.
    5. `whirD13_R_e2e_pinning`, `whirD13_blob1_install_table`, `whirD13_R_e2e_dispatch`,
       41 full `OP_DEFINE` function certifications, and all 4 extracted loop/round sub-kernel proofs
       all hold with ZERO `sorry`, ZERO custom axioms, and ZERO `native_decide`. -/
theorem whirD13_shipped_certification_summary :
    Sha256.sha256 whirD13_blob1 = whirD13_codeHash ∧
    decodeBytecode whirD13_R = some whirD13_R_ops ∧
    decodeBytecode whirD13_blob1 = some whirD13_blob1_ops ∧
    decodeBytecode roleT0_zeroPad_bytes = some roleT0_zeroPad_ops ∧
    decodeBytecode roleHead_ctx_bytes = some roleHead_ctx_ops ∧
    decodeBytecode merklePruned_climb_bytes = some merklePruned_climb_ops ∧
    decodeBytecode scDeg2_round_bytes = some scDeg2_round_ops :=
  ⟨whirD13_sha256_blob1, whirD13_decode_R, whirD13_decode_blob1,
   decode_roleT0_zeroPad, decode_roleHead_ctx, decode_merklePruned_climb, decode_scDeg2_round⟩

end CashVM.WhirD13Cert
