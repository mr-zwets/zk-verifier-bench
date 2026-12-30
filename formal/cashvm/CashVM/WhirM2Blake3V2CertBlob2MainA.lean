import CashVM.WhirM2Blake3V2CertBlob2MainBase

/-!
# CashVM.WhirM2Blake3V2CertBlob2MainA

Part A of the 100% separate-specification CashVM certification of `b2Fn71`
(`EVAL_AIR_AND_LEAF_V2`, 2,776 ops): covers `ip = 0 .. 1050` (column split,
selectors, BLAKE3-v2 word reconstructions, carry witnesses, all 29 AIR constraints,
Horner accumulation `airV`, and `PK_EF17` + `OP_TOALTSTACK`).

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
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

/-! ## Section 1: Bundled Context `B2Ctx` & Foundational Helpers -/

structure B2Ctx where
  rZc : ByteArray
  colBytes : ByteArray
  nfBytes : ByteArray
  alphaAirB : ByteArray
  gammaB : ByteArray
  betaB : ByteArray
  rGroupB : ByteArray
  lamB : ByteArray
  hRzc : rZc.size = 264
  hCol : colBytes.size = 1536
  hNf  : nfBytes.size = 32
  hAlp : alphaAirB.size = 24
  hGam : gammaB.size = 24
  hBet : betaB.size = 24
  hRgr : rGroupB.size = 72
  hLam : lamB.size = 24
  hRzcC : ∀ i < 11, (decodeEF3_24 (rZc.extract (24 * i) (24 * i + 24))).canonical
  hColC : ∀ i < 64, (decodeEF3_24 (colBytes.extract (24 * i) (24 * i + 24))).canonical
  hAlpC : (decodeEF3_24 alphaAirB).canonical
  hGamC : (decodeEF3_24 gammaB).canonical
  hBetC : (decodeEF3_24 betaB).canonical
  hRgrC : ∀ i < 3, (decodeEF3_24 (rGroupB.extract (24 * i) (24 * i + 24))).canonical
  hLamC : (decodeEF3_24 lamB).canonical

def B2Ctx.colLo (c : B2Ctx) : ByteArray := c.colBytes.extract 0 768
def B2Ctx.colHi (c : B2Ctx) : ByteArray := c.colBytes.extract 768 1536
def B2Ctx.x (c : B2Ctx) : List EF3 := m2v2DecodeEF3Slice c.rZc 0 11
def B2Ctx.col (c : B2Ctx) : List EF3 := m2v2DecodeEF3Slice c.colBytes 0 64
def B2Ctx.rGroup (c : B2Ctx) : List EF3 := m2v2DecodeEF3Slice c.rGroupB 0 3
def B2Ctx.gx (c : B2Ctx) (i : Nat) : EF3 := c.x.getD i EF3.zero
def B2Ctx.gc (c : B2Ctx) (i : Nat) : EF3 := c.col.getD i EF3.zero
def B2Ctx.grg (c : B2Ctx) (i : Nat) : EF3 := c.rGroup.getD i EF3.zero
def B2Ctx.alphaAir (c : B2Ctx) : EF3 := decodeEF3_24 c.alphaAirB
def B2Ctx.gamma (c : B2Ctx) : EF3 := decodeEF3_24 c.gammaB
def B2Ctx.beta (c : B2Ctx) : EF3 := decodeEF3_24 c.betaB
def B2Ctx.lam (c : B2Ctx) : EF3 := decodeEF3_24 c.lamB

theorem B2Ctx.alphaAir_canon (c : B2Ctx) : c.alphaAir.canonical := c.hAlpC
theorem B2Ctx.gamma_canon (c : B2Ctx) : c.gamma.canonical := c.hGamC
theorem B2Ctx.beta_canon (c : B2Ctx) : c.beta.canonical := c.hBetC
theorem B2Ctx.lam_canon (c : B2Ctx) : c.lam.canonical := c.hLamC

theorem B2Ctx.hColLo (c : B2Ctx) : c.colLo.size = 768 := by
  unfold B2Ctx.colLo; rw [ba_size_extract c.colBytes 0 768 (by decide), c.hCol]; decide

theorem B2Ctx.hColHi (c : B2Ctx) : c.colHi.size = 768 := by
  unfold B2Ctx.colHi; rw [ba_size_extract c.colBytes 768 1536 (by decide), c.hCol]; decide

private theorem b2_decodeSlice_getD (blob : ByteArray) (n i : Nat) (hi : i < n) :
    (m2v2DecodeEF3Slice blob 0 n).getD i EF3.zero =
    decodeEF3_24 (blob.extract (24 * i) (24 * i + 24)) := by
  unfold m2v2DecodeEF3Slice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Nat.zero_add]
  rw [show 24 * (i + 1) = 24 * i + 24 by omega]

theorem b2_rzc_slice (c : B2Ctx) (i : Nat) (hi : i < 11) :
    decodeEF3_24 (c.rZc.extract (24 * i) (24 * i + 24)) = c.gx i :=
  (b2_decodeSlice_getD c.rZc 11 i hi).symm

theorem b2_col_slice (c : B2Ctx) (i : Nat) (hi : i < 64) :
    decodeEF3_24 (c.colBytes.extract (24 * i) (24 * i + 24)) = c.gc i :=
  (b2_decodeSlice_getD c.colBytes 64 i hi).symm

theorem b2_rgr_slice (c : B2Ctx) (i : Nat) (hi : i < 3) :
    decodeEF3_24 (c.rGroupB.extract (24 * i) (24 * i + 24)) = c.grg i :=
  (b2_decodeSlice_getD c.rGroupB 3 i hi).symm

theorem b2_colLo_extract (c : B2Ctx) (a b : Nat) (hab : a ≤ b) (hb : b ≤ 768) :
    c.colLo.extract a b = c.colBytes.extract a b := by
  unfold B2Ctx.colLo
  have h := m2v2_ba_extract_shift c.colBytes 0 768 a b (by rw [c.hCol]; omega) hab hb
  simpa only [Nat.zero_add] using h

theorem b2_colHi_extract (c : B2Ctx) (a b : Nat) (hab : a ≤ b) (hb : b ≤ 768) :
    c.colHi.extract a b = c.colBytes.extract (768 + a) (768 + b) := by
  unfold B2Ctx.colHi
  exact m2v2_ba_extract_shift c.colBytes 768 768 a b (by rw [c.hCol]; omega) hab hb

theorem b2_colLo_slice (c : B2Ctx) (i : Nat) (hi : i < 32) :
    decodeEF3_24 (c.colLo.extract (24 * i) (24 * i + 24)) = c.gc i := by
  rw [b2_colLo_extract c _ _ (by omega) (by omega)]; exact b2_col_slice c i (by omega)

theorem b2_colHi_slice (c : B2Ctx) (i : Nat) (hi : i < 32) :
    decodeEF3_24 (c.colHi.extract (24 * i) (24 * i + 24)) = c.gc (32 + i) := by
  rw [b2_colHi_extract c _ _ (by omega) (by omega)]
  have h1 : 768 + 24 * i = 24 * (32 + i) := by omega
  have h2 : 768 + (24 * i + 24) = 24 * (32 + i) + 24 := by omega
  rw [h1, h2]; exact b2_col_slice c (32 + i) (by omega)

theorem b2_op_rw {arr : Array Opcode} {ip1 ip2 : Nat} {op : Opcode}
    (h1 : ip1 < arr.size) (h2 : ip2 < arr.size)
    (heq : ip1 = ip2) (hop : arr[ip2]'h2 = op) :
    arr[ip1]'h1 = op := by subst heq; exact hop

theorem b2_rt_refl {ops : Array Opcode} {ip1 ip2 cs : Nat} {st alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hip : ip1 = ip2) :
    RunsTo 0
      { ops, ip := ip1, codeSep := cs, stack := st, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops, ip := ip2, codeSep := cs, stack := st, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  subst hip; exact runsTo_refl _

theorem m2v2MulUnredPk_packedBound {ma mb : Nat} {wa wb : Int} (hmab : ma * mb ≤ 8)
    (hwa : PackedBound (ma * PNat) wa) (hwb : PackedBound (mb * PNat) wb) :
    PackedBound (15 * (ma * mb) * PNat ^ 2) (m2v2MulUnredPk wa wb) := by
  have hma0 : 0 < ma := Nat.pos_of_ne_zero fun h => by rcases hwa with ⟨a0, _, _, ha0, _⟩; subst h; simp at ha0
  have hmb0 : 0 < mb := Nat.pos_of_ne_zero fun h => by rcases hwb with ⟨b0, _, _, hb0, _⟩; subst h; simp at hb0
  have hma8 : ma ≤ 8 := Nat.le_trans (Nat.le_mul_of_pos_right ma hmb0) hmab
  have hmb8 : mb ≤ 8 := Nat.le_trans (Nat.le_mul_of_pos_left mb hma0) hmab
  exact (m2v2MulUnredPk_props hmab hma8 hmb8 hwa hwb).1

theorem m2v2MulUnredPk_unpack {ma mb : Nat} {wa wb : Int} (hmab : ma * mb ≤ 8)
    (hwa : PackedBound (ma * PNat) wa) (hwb : PackedBound (mb * PNat) wb) :
    unpack17 (m2v2MulUnredPk wa wb) = EF3.mul (unpack17 wa) (unpack17 wb) := by
  have hma0 : 0 < ma := Nat.pos_of_ne_zero fun h => by rcases hwa with ⟨a0, _, _, ha0, _⟩; subst h; simp at ha0
  have hmb0 : 0 < mb := Nat.pos_of_ne_zero fun h => by rcases hwb with ⟨b0, _, _, hb0, _⟩; subst h; simp at hb0
  have hma8 : ma ≤ 8 := Nat.le_trans (Nat.le_mul_of_pos_right ma hmb0) hmab
  have hmb8 : mb ≤ 8 := Nat.le_trans (Nat.le_mul_of_pos_left mb hma0) hmab
  exact (m2v2MulUnredPk_props hmab hma8 hmb8 hwa hwb).2

theorem B2Ctx.gx_canon (c : B2Ctx) (i : Nat) (hi : i < 11) : (c.gx i).canonical := by
  rw [← b2_rzc_slice c i hi]; exact c.hRzcC i hi

theorem B2Ctx.gc_canon (c : B2Ctx) (i : Nat) (hi : i < 64) : (c.gc i).canonical := by
  rw [← b2_col_slice c i hi]; exact c.hColC i hi

theorem B2Ctx.grg_canon (c : B2Ctx) (i : Nat) (hi : i < 3) : (c.grg i).canonical := by
  rw [← b2_rgr_slice c i hi]; exact c.hRgrC i hi

theorem b2_fold_0 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_1 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_2 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a b x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_3 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a b c0 x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_4 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a b c0 d x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_5 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a b c0 d e x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: e :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: e :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_fold_7 {n : Nat} {ops : Array Opcode} {ip cs : Nat} {a b c0 d e f g x y : ByteArray} {tl alt : List ByteArray}
    {ctrl : List ControlEntry} {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig} {s2 : VmState}
    (h : x = y)
    (hr : RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: e :: f :: g :: y :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2) :
    RunsTo n { ops, ip, codeSep := cs, stack := a :: b :: c0 :: d :: e :: f :: g :: x :: tl, altStack := alt, controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } s2 := h ▸ hr

theorem b2_enc_u8_n (b : UInt8) (n : Nat) (hn : b.toNat = n) (hlo : 1 ≤ n) (hhi : n ≤ 127) :
    ByteArray.mk #[b] = encodeScriptNum (Int.ofNat n) := hn ▸ b2_enc_u8 b (by omega) (by omega)

theorem b2_enc_u8_hi_n (b : UInt8) (n : Nat) (hn : b.toNat = n) (hlo : 128 ≤ n) (hhi : n ≤ 255) :
    ByteArray.mk #[b, 0x00] = encodeScriptNum (Int.ofNat n) := hn ▸ b2_enc_u8_hi b (by omega) (by omega)

theorem b2_enc_u16 (b0 b1 : UInt8) (hlo : 1 ≤ b1.toNat) (hhi : b1.toNat ≤ 127) :
    ByteArray.mk #[b0, b1] = encodeScriptNum (Int.ofNat (b0.toNat + 256 * b1.toNat)) := by
  have hne : ([b0, b1] : List UInt8) ≠ [] := List.cons_ne_nil _ _
  have hlast : ([b0, b1] : List UInt8).getLast? ≠ some 0x00 := by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro heq; rw [heq] at hlo; exact absurd hlo (by decide)
  have hval : decodeNatLE [b0, b1] = b0.toNat + 256 * b1.toNat := by simp [decodeNatLE]
  have hout : ByteArray.mk (attachSign false [b0, b1]).toArray = ByteArray.mk #[b0, b1] := by
    have hlt : ¬ (b1.toNat ≥ 128) := by omega
    simp [attachSign, hlt]
  exact (encodeScriptNum_of_pos_bytes (b0.toNat + 256 * b1.toNat) [b0, b1] _ hne hlast hval (by omega) hout).symm

theorem b2_enc_u16_n (b0 b1 : UInt8) (n : Nat) (hn : b0.toNat + 256 * b1.toNat = n)
    (hlo : 1 ≤ b1.toNat) (hhi : b1.toNat ≤ 127) :
    ByteArray.mk #[b0, b1] = encodeScriptNum (Int.ofNat n) := hn ▸ b2_enc_u16 b0 b1 hlo hhi

theorem b2_enc_rt2 : ByteArray.mk #[0x23, 0x16, 0x82, 0x51] = encodeScriptNum (Int.ofNat 1367479843) :=
  (encodeScriptNum_of_pos_bytes 1367479843 [0x23, 0x16, 0x82, 0x51] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt0 : ByteArray.mk #[0x35, 0x06, 0x84, 0x24] = encodeScriptNum (Int.ofNat 612632117) :=
  (encodeScriptNum_of_pos_bytes 612632117 [0x35, 0x06, 0x84, 0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv0 : ByteArray.mk #[0x67, 0xe6, 0x09, 0x6a] = encodeScriptNum (Int.ofNat 1779033703) :=
  (encodeScriptNum_of_pos_bytes 1779033703 [0x67, 0xe6, 0x09, 0x6a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv1 : ByteArray.mk #[0x85, 0xae, 0x67, 0xbb, 0x00] = encodeScriptNum (Int.ofNat 3144134277) :=
  (encodeScriptNum_of_pos_bytes 3144134277 [0x85, 0xae, 0x67, 0xbb] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv2 : ByteArray.mk #[0x72, 0xf3, 0x6e, 0x3c] = encodeScriptNum (Int.ofNat 1013904242) :=
  (encodeScriptNum_of_pos_bytes 1013904242 [0x72, 0xf3, 0x6e, 0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv3 : ByteArray.mk #[0x3a, 0xf5, 0x4f, 0xa5, 0x00] = encodeScriptNum (Int.ofNat 2773480762) :=
  (encodeScriptNum_of_pos_bytes 2773480762 [0x3a, 0xf5, 0x4f, 0xa5] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv4 : ByteArray.mk #[0x7f, 0x52, 0x0e, 0x51] = encodeScriptNum (Int.ofNat 1359893119) :=
  (encodeScriptNum_of_pos_bytes 1359893119 [0x7f, 0x52, 0x0e, 0x51] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv5 : ByteArray.mk #[0x8c, 0x68, 0x05, 0x9b, 0x00] = encodeScriptNum (Int.ofNat 2600822924) :=
  (encodeScriptNum_of_pos_bytes 2600822924 [0x8c, 0x68, 0x05, 0x9b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv6 : ByteArray.mk #[0xab, 0xd9, 0x83, 0x1f] = encodeScriptNum (Int.ofNat 528734635) :=
  (encodeScriptNum_of_pos_bytes 528734635 [0xab, 0xd9, 0x83, 0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_iv7 : ByteArray.mk #[0x19, 0xcd, 0xe0, 0x5b] = encodeScriptNum (Int.ofNat 1541459225) :=
  (encodeScriptNum_of_pos_bytes 1541459225 [0x19, 0xcd, 0xe0, 0x5b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt1 : ByteArray.mk #[0xa2, 0x22, 0x99, 0x70] = encodeScriptNum (Int.ofNat 1889084066) :=
  (encodeScriptNum_of_pos_bytes 1889084066 [0xa2, 0x22, 0x99, 0x70] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt3 : ByteArray.mk #[0xcd, 0x42, 0xfa, 0x87, 0x00] = encodeScriptNum (Int.ofNat 2281325261) :=
  (encodeScriptNum_of_pos_bytes 2281325261 [0xcd, 0x42, 0xfa, 0x87] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt4 : ByteArray.mk #[0x22, 0xd8, 0xf3, 0x7e] = encodeScriptNum (Int.ofNat 2129909794) :=
  (encodeScriptNum_of_pos_bytes 2129909794 [0x22, 0xd8, 0xf3, 0x7e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt5 : ByteArray.mk #[0xa8, 0x40, 0x51, 0x94, 0x00] = encodeScriptNum (Int.ofNat 2488352936) :=
  (encodeScriptNum_of_pos_bytes 2488352936 [0xa8, 0x40, 0x51, 0x94] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt6 : ByteArray.mk #[0x63, 0x66, 0xb5, 0xa7, 0x00] = encodeScriptNum (Int.ofNat 2813683299) :=
  (encodeScriptNum_of_pos_bytes 2813683299 [0x63, 0x66, 0xb5, 0xa7] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b2_enc_rt7 : ByteArray.mk #[0xa6, 0xff, 0x29, 0xab, 0x00] = encodeScriptNum (Int.ofNat 2871656358) :=
  (encodeScriptNum_of_pos_bytes 2871656358 [0xa6, 0xff, 0x29, 0xab] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem b2_ef3_zero_canon : EF3.zero.canonical := by
  unfold EF3.zero EF3.canonical FpCanon P; decide

theorem b2_ef3_nat_canon (k : Nat) (hk : k < PNat) : (⟨Int.ofNat k, 0, 0⟩ : EF3).canonical := by
  unfold EF3.canonical FpCanon; dsimp only
  have hP : Int.ofNat PNat = P := by unfold PNat P; rfl
  have hlt : Int.ofNat k < P := by rw [← hP]; exact Int.ofNat_lt.mpr hk
  have hP0 : 0 < P := by unfold P; decide
  exact ⟨⟨Int.natCast_nonneg k, hlt⟩, ⟨by decide, hP0⟩, ⟨by decide, hP0⟩⟩

theorem b2_ef3Neg_canon (a : EF3) : (ef3Neg a).canonical := by
  unfold ef3Neg EF3.canonical FpCanon
  have hP : 0 < P := by unfold P; decide
  exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩,
         ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hP⟩⟩

theorem b2_pack17_zero : pack17 EF3.zero = 0 := by
  unfold pack17 EF3.zero B136 B272; decide

theorem b2_enc_pack17_zero : ByteArray.empty = encodeScriptNum (pack17 EF3.zero) := by
  rw [b2_pack17_zero]; rfl

theorem b2_pack17_nat (k : Nat) (_hk : k < PNat) : pack17 ⟨Int.ofNat k, 0, 0⟩ = Int.ofNat k := by
  unfold pack17 B136 B272; dsimp only; omega

theorem b2_enc_pack17_nat (k : Nat) (hk : k < PNat) :
    encodeScriptNum (Int.ofNat k) = encodeScriptNum (pack17 ⟨Int.ofNat k, 0, 0⟩) := by
  rw [b2_pack17_nat k hk]

theorem b2_pb_zero : PackedBound 1 0 := ⟨0, 0, 0, by decide, by decide, by decide, rfl⟩

theorem b2_unpack_zero : unpack17 0 = EF3.zero := by
  rw [← b2_pack17_zero, unpack17_pack17 EF3.zero b2_ef3_zero_canon]

theorem b2_pb_nat (k : Nat) (_hk : k < PNat) : PackedBound (k + 1) (Int.ofNat k) :=
  ⟨k, 0, 0, by omega, by omega, by omega, by simp⟩

theorem b2_unpack_nat (k : Nat) (hk : k < PNat) : unpack17 (Int.ofNat k) = ⟨Int.ofNat k, 0, 0⟩ := by
  have h1 := b2_pack17_nat k hk
  have h2 := unpack17_pack17 ⟨Int.ofNat k, 0, 0⟩ (b2_ef3_nat_canon k hk)
  rwa [h1] at h2

theorem b2_p_packed_unpack : unpack17 P_PACKED = EF3.zero := by
  have h := (b2_packedBound_kP 1 (by unfold PNat; decide)).2
  simpa only [show Int.ofNat 1 = 1 from rfl, Int.mul_one] using h

theorem b2_packedBound_add_nat (k : Nat) (hk : k < PNat) {M : Nat} {w : Int} (hw : PackedBound M w) :
    PackedBound (M + (k + 1)) (w + Int.ofNat k) ∧
    (M + (k + 1) ≤ 256 ^ 17 → unpack17 (w + Int.ofNat k) = EF3.add (unpack17 w) ⟨Int.ofNat k, 0, 0⟩) := by
  have h1 := b2_pb_nat k hk
  refine ⟨sc_packedBound_add hw h1, fun hle => ?_⟩
  rw [sc_unpack17_add hw h1 hle, b2_unpack_nat k hk]

private theorem b2_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => simp [decodeNatLE]
  | cons b tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toFin.isLt
    have h1 : b.toNat + 256 * decodeNatLE tl < 256 * (decodeNatLE tl + 1) := by omega
    have h2 : 256 * (decodeNatLE tl + 1) ≤ 256 * 256 ^ tl.length := Nat.mul_le_mul_left 256 ih
    rw [Nat.mul_comm 256 (256 ^ tl.length)] at h2
    exact Nat.lt_of_lt_of_le h1 h2

private theorem b2_readU32LE_lt (blob : ByteArray) (off : Nat) :
    m2v2ReadU32LE blob off < 2 ^ 32 := by
  unfold m2v2ReadU32LE
  have h1 := b2_decodeNatLE_lt (blob.extract off (off + 4)).data.toList
  have hlen : (blob.extract off (off + 4)).data.toList.length ≤ 4 := by
    rw [Array.length_toList]
    change (blob.extract off (off + 4)).size ≤ 4
    rw [ba_size_extract blob off (off + 4) (by omega)]; omega
  have h2 : 256 ^ (blob.extract off (off + 4)).data.toList.length ≤ 256 ^ 4 :=
    Nat.pow_le_pow_right (by decide) hlen
  have h3 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
  exact Nat.lt_of_lt_of_le h1 (h3 ▸ h2)

theorem b2_packedBound_mul_u32 {M : Nat} {w : Int} (hM : M * 2 ^ 32 ≤ 256 ^ 17)
    (hw : PackedBound M w) (blob : ByteArray) (off : Nat) :
    PackedBound (M * 2 ^ 32) (w * Int.ofNat (m2v2ReadU32LE blob off)) ∧
    unpack17 (w * Int.ofNat (m2v2ReadU32LE blob off)) =
      EF3.scale (unpack17 w) (Int.ofNat (m2v2ReadU32LE blob off)) := by
  have hlt := b2_readU32LE_lt blob off
  have hmax : max (m2v2ReadU32LE blob off) 1 ≤ 2 ^ 32 := by omega
  have hle : M * max (m2v2ReadU32LE blob off) 1 ≤ M * 2 ^ 32 := Nat.mul_le_mul_left M hmax
  have h := b2_packedBound_mul_nat_ge1 (Nat.le_trans hle hM) hw
  exact ⟨sc_packedBound_mono hle h.1, h.2⟩

theorem b2_reconA_canon (col : List EF3) (off : Nat) : (m2v2ReconA col off).canonical := by
  unfold m2v2ReconA; exact sc_ef3_add_canon _ _

theorem b2_reconB_canon (col : List EF3) (off : Nat) : (m2v2ReconB col off).canonical := by
  unfold m2v2ReconB; exact sc_ef3_add_canon _ _

theorem b2_reconA_colLo (c : B2Ctx) (off : Nat) (hoff : off + 5 ≤ 32) :
    m2v2ReconA (m2v2DecodeEF3Slice c.colLo 0 32) off = m2v2ReconA c.col off := by
  unfold m2v2ReconA B2Ctx.col; dsimp only
  have hg : ∀ j < 5, (m2v2DecodeEF3Slice c.colLo 0 32).getD (off + j) EF3.zero =
      (m2v2DecodeEF3Slice c.colBytes 0 64).getD (off + j) EF3.zero := fun j hj => by
    rw [b2_decodeSlice_getD c.colLo 32 (off + j) (by omega), b2_colLo_slice c (off + j) (by omega)]; rfl
  rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]

theorem b2_reconB_colHi (c : B2Ctx) (off : Nat) (hoff : off + 5 ≤ 32) :
    m2v2ReconB (m2v2DecodeEF3Slice c.colHi 0 32) off = m2v2ReconB c.col (32 + off) := by
  unfold m2v2ReconB B2Ctx.col; dsimp only
  have hg : ∀ j < 5, (m2v2DecodeEF3Slice c.colHi 0 32).getD (off + j) EF3.zero =
      (m2v2DecodeEF3Slice c.colBytes 0 64).getD (32 + off + j) EF3.zero := fun j hj => by
    rw [b2_decodeSlice_getD c.colHi 32 (off + j) (by omega), b2_colHi_slice c (off + j) (by omega)]
    rw [show 32 + (off + j) = 32 + off + j by omega]; rfl
  rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide), hg 4 (by decide)]

theorem b2_eq3Tab_getD_canon {x0 x1 x2 : EF3} (_h0 : x0.canonical) (_h1 : x1.canonical) (_h2 : x2.canonical)
    (j : Nat) (hj : j < 8) : ((m2v2Eq3Tab x0 x1 x2).getD j EF3.zero).canonical := by
  unfold m2v2Eq3Tab
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact sc_ef3_mul_canon _ _

private theorem b2a_ofNat_pack3_sub (a0 a1 a2 b0 b1 b2 : Nat)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
    Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
    Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) := by
  have hNat : (a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) +
      (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) = a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) := by
    have s0 : a0 - b0 + b0 = a0 := Nat.sub_add_cancel h0
    have s1 : a1 - b1 + b1 = a1 := Nat.sub_add_cancel h1
    have s2 : a2 - b2 + b2 = a2 := Nat.sub_add_cancel h2
    have hinner : ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2) = a1 + 256 ^ 17 * a2 := by
      calc ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2)
          = ((a1 - b1) + b1) + (256 ^ 17 * (a2 - b2) + 256 ^ 17 * b2) := by omega
        _ = a1 + 256 ^ 17 * ((a2 - b2) + b2) := by rw [s1, ← Nat.mul_add]
        _ = a1 + 256 ^ 17 * a2 := by rw [s2]
    calc (a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))
        = ((a0 - b0) + b0) + (256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2)) + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) := by omega
      _ = a0 + 256 ^ 17 * (((a1 - b1) + 256 ^ 17 * (a2 - b2)) + (b1 + 256 ^ 17 * b2)) := by rw [s0, ← Nat.mul_add]
      _ = a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) := by rw [hinner]
  have hI : Int.ofNat ((a0 - b0) + 256 ^ 17 * ((a1 - b1) + 256 ^ 17 * (a2 - b2))) +
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) := congrArg Int.ofNat hNat
  omega

private theorem b2a_ofNat_pack3_add (a0 a1 a2 b0 b1 b2 : Nat) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
    Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
    Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2))) := by
  have hNat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) =
      (a0 + b0) + B * ((a1 + b1) + B * (a2 + b2)) := fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hNat (256 ^ 17))

theorem b2_sub_3p_b8_2z {a b z : EF3} (ha : a.canonical) (hb : b.canonical) (hz : z.canonical) :
    FitsNum ((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) ∧
    PackedBound (4 * PNat) (((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) - pack17 z * Int.ofNat (2 ^ 1)) ∧
    unpack17 (((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) - pack17 z * Int.ofNat (2 ^ 1)) =
      EF3.sub (EF3.sub a b) (EF3.scale z 2) := by
  rcases pack17_packedBound a ha with ⟨a0, a1, a2, ha0, ha1, ha2, hpa⟩
  rcases pack17_packedBound b hb with ⟨b0, b1, b2, hb0, hb1, hb2, hpb⟩
  rcases pack17_packedBound z hz with ⟨z0, z1, z2, hz0, hz1, hz2, hpz⟩
  have h3P : P_PACKED * Int.ofNat 3 =
      Int.ofNat (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) := by
    unfold P_PACKED PNat B136 B272 P; decide
  have h2z : pack17 z * Int.ofNat (2 ^ 1) =
      Int.ofNat ((z0 * 2) + 256 ^ 17 * ((z1 * 2) + 256 ^ 17 * (z2 * 2))) := by
    rw [hpz]; change Int.ofNat ((z0 + 256 ^ 17 * (z1 + 256 ^ 17 * z2)) * 2) = _
    congr 1; simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (256 ^ 17) 2]
  have hStep1 : (pack17 a + P_PACKED * Int.ofNat 3) - pack17 b =
      Int.ofNat ((a0 + 3 * PNat - b0) + 256 ^ 17 * ((a1 + 3 * PNat - b1) + 256 ^ 17 * (a2 + 3 * PNat - b2))) := by
    rw [hpa, h3P, b2a_ofNat_pack3_add, hpb, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hStep2 : ((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) - pack17 z * Int.ofNat (2 ^ 1) =
      Int.ofNat ((a0 + 3 * PNat - b0 - z0 * 2) + 256 ^ 17 * ((a1 + 3 * PNat - b1 - z1 * 2) + 256 ^ 17 * (a2 + 3 * PNat - b2 - z2 * 2))) := by
    rw [hStep1, h2z, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hPB1 : PackedBound (4 * PNat) ((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) := by
    rw [hStep1]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB2 : PackedBound (4 * PNat) (((pack17 a + P_PACKED * Int.ofNat 3) - pack17 b) - pack17 z * Int.ofNat (2 ^ 1)) := by
    rw [hStep2]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  refine ⟨packedBound_fitsNum (by unfold PNat; decide) hPB1, hPB2, ?_⟩
  have h4lt : 4 * PNat < 256 ^ 17 := by unfold PNat; decide
  have hUa := unpack17_pack17 a ha; rw [hpa, unpack17_of_packed (by omega) (by omega) (by omega)] at hUa
  have hUb := unpack17_pack17 b hb; rw [hpb, unpack17_of_packed (by omega) (by omega) (by omega)] at hUb
  have hUz := unpack17_pack17 z hz; rw [hpz, unpack17_of_packed (by omega) (by omega) (by omega)] at hUz
  rw [hStep2, unpack17_of_packed (by omega) (by omega) (by omega), ← hUa, ← hUb, ← hUz]
  unfold EF3.sub EF3.scale fSub fMul; simp only [EF3.mk.injEq]
  have hLane : ∀ x y w : Nat, x < PNat → y < PNat → w < PNat →
      Int.ofNat (x + 3 * PNat - y - w * 2) % P =
      ((Int.ofNat x % P - Int.ofNat y % P + P) % P - Int.ofNat w % P * 2 % P + P) % P := fun x y w hx hy hw => by
    have hP : Int.ofNat PNat = P := by unfold PNat P; rfl
    have hxP : Int.ofNat x % P = Int.ofNat x := Int.emod_eq_of_lt (Int.natCast_nonneg x) (by rw [← hP]; exact Int.ofNat_lt.mpr hx)
    have hyP : Int.ofNat y % P = Int.ofNat y := Int.emod_eq_of_lt (Int.natCast_nonneg y) (by rw [← hP]; exact Int.ofNat_lt.mpr hy)
    have hwP : Int.ofNat w % P = Int.ofNat w := Int.emod_eq_of_lt (Int.natCast_nonneg w) (by rw [← hP]; exact Int.ofNat_lt.mpr hw)
    rw [hxP, hyP, hwP]
    have hL : Int.ofNat (x + 3 * PNat - y - w * 2) = Int.ofNat x - Int.ofNat y - Int.ofNat w * 2 + 3 * P := by
      have hNat : (x + 3 * PNat - y - w * 2) + y + w * 2 = x + 3 * PNat := by omega
      have hI : Int.ofNat (x + 3 * PNat - y - w * 2) + Int.ofNat y + Int.ofNat w * 2 = Int.ofNat x + 3 * Int.ofNat PNat := by
        simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl] using congrArg Int.ofNat hNat
      rw [hP] at hI; omega
    have h1 : (Int.ofNat x - Int.ofNat y + P) % P - Int.ofNat w * 2 % P + P =
        (Int.ofNat x - Int.ofNat y - Int.ofNat w * 2 + 3 * P) +
        (Int.ofNat w * 2 / P - (Int.ofNat x - Int.ofNat y + P) / P - 1) * P := by
      have d1 := Int.mul_ediv_add_emod (Int.ofNat x - Int.ofNat y + P) P
      have d2 := Int.mul_ediv_add_emod (Int.ofNat w * 2) P
      have hm : ∀ u v : Int, (u - v - 1) * P = P * u - P * v - P := fun u v => by
        rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_comm u P, Int.mul_comm v P]
      rw [hm]; omega
    simp only [hL, h1, Int.add_mul_emod_self_right]
  exact ⟨hLane a0 b0 z0 ha0 hb0 hz0, hLane a1 b1 z1 ha1 hb1 hz1, hLane a2 b2 z2 ha2 hb2 hz2⟩

theorem b2_sub7_all {e0 e1 e2 e3 e4 e5 e6 : EF3}
    (h0 : e0.canonical) (h1 : e1.canonical) (h2 : e2.canonical) (h3 : e3.canonical)
    (h4 : e4.canonical) (h5 : e5.canonical) (h6 : e6.canonical) :
    let w0 := P_PACKED * Int.ofNat 7
    let w1 := w0 - pack17 e0
    let w2 := w1 - pack17 e1
    let w3 := w2 - pack17 e2
    let w4 := w3 - pack17 e3
    let w5 := w4 - pack17 e4
    let w6 := w5 - pack17 e5
    let w7 := w6 - pack17 e6
    FitsNum w0 ∧ FitsNum w1 ∧ FitsNum w2 ∧ FitsNum w3 ∧ FitsNum w4 ∧ FitsNum w5 ∧ FitsNum w6 ∧
    PackedBound (7 * PNat + 1) w7 ∧
    unpack17 w7 = ef3Neg (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add e0 e1) e2) e3) e4) e5) e6) := by
  intro w0 w1 w2 w3 w4 w5 w6 w7
  rcases pack17_packedBound e0 h0 with ⟨a0, b0, c0, ha0, hb0, hc0, hp0⟩
  rcases pack17_packedBound e1 h1 with ⟨a1, b1, c1, ha1, hb1, hc1, hp1⟩
  rcases pack17_packedBound e2 h2 with ⟨a2, b2, c2, ha2, hb2, hc2, hp2⟩
  rcases pack17_packedBound e3 h3 with ⟨a3, b3, c3, ha3, hb3, hc3, hp3⟩
  rcases pack17_packedBound e4 h4 with ⟨a4, b4, c4, ha4, hb4, hc4, hp4⟩
  rcases pack17_packedBound e5 h5 with ⟨a5, b5, c5, ha5, hb5, hc5, hp5⟩
  rcases pack17_packedBound e6 h6 with ⟨a6, b6, c6, ha6, hb6, hc6, hp6⟩
  have h7P : w0 = Int.ofNat (7 * PNat + 256 ^ 17 * (7 * PNat + 256 ^ 17 * (7 * PNat))) := by
    change P_PACKED * Int.ofNat 7 = _; unfold P_PACKED PNat B136 B272 P; decide
  have hw1 : w1 = Int.ofNat ((7 * PNat - a0) + 256 ^ 17 * ((7 * PNat - b0) + 256 ^ 17 * (7 * PNat - c0))) := by
    change w0 - pack17 e0 = _; rw [h7P, hp0, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw2 : w2 = Int.ofNat ((7 * PNat - a0 - a1) + 256 ^ 17 * ((7 * PNat - b0 - b1) + 256 ^ 17 * (7 * PNat - c0 - c1))) := by
    change w1 - pack17 e1 = _; rw [hw1, hp1, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw3 : w3 = Int.ofNat ((7 * PNat - a0 - a1 - a2) + 256 ^ 17 * ((7 * PNat - b0 - b1 - b2) + 256 ^ 17 * (7 * PNat - c0 - c1 - c2))) := by
    change w2 - pack17 e2 = _; rw [hw2, hp2, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw4 : w4 = Int.ofNat ((7 * PNat - a0 - a1 - a2 - a3) + 256 ^ 17 * ((7 * PNat - b0 - b1 - b2 - b3) + 256 ^ 17 * (7 * PNat - c0 - c1 - c2 - c3))) := by
    change w3 - pack17 e3 = _; rw [hw3, hp3, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw5 : w5 = Int.ofNat ((7 * PNat - a0 - a1 - a2 - a3 - a4) + 256 ^ 17 * ((7 * PNat - b0 - b1 - b2 - b3 - b4) + 256 ^ 17 * (7 * PNat - c0 - c1 - c2 - c3 - c4))) := by
    change w4 - pack17 e4 = _; rw [hw4, hp4, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw6 : w6 = Int.ofNat ((7 * PNat - a0 - a1 - a2 - a3 - a4 - a5) + 256 ^ 17 * ((7 * PNat - b0 - b1 - b2 - b3 - b4 - b5) + 256 ^ 17 * (7 * PNat - c0 - c1 - c2 - c3 - c4 - c5))) := by
    change w5 - pack17 e5 = _; rw [hw5, hp5, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hw7 : w7 = Int.ofNat ((7 * PNat - a0 - a1 - a2 - a3 - a4 - a5 - a6) + 256 ^ 17 * ((7 * PNat - b0 - b1 - b2 - b3 - b4 - b5 - b6) + 256 ^ 17 * (7 * PNat - c0 - c1 - c2 - c3 - c4 - c5 - c6))) := by
    change w6 - pack17 e6 = _; rw [hw6, hp6, b2a_ofNat_pack3_sub _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  have h7le : 7 * PNat + 1 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hPB0 : PackedBound (7 * PNat + 1) w0 := by rw [h7P]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB1 : PackedBound (7 * PNat + 1) w1 := by rw [hw1]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB2 : PackedBound (7 * PNat + 1) w2 := by rw [hw2]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB3 : PackedBound (7 * PNat + 1) w3 := by rw [hw3]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB4 : PackedBound (7 * PNat + 1) w4 := by rw [hw4]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB5 : PackedBound (7 * PNat + 1) w5 := by rw [hw5]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB6 : PackedBound (7 * PNat + 1) w6 := by rw [hw6]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  have hPB7 : PackedBound (7 * PNat + 1) w7 := by rw [hw7]; exact ⟨_, _, _, by omega, by omega, by omega, rfl⟩
  refine ⟨packedBound_fitsNum h7le hPB0, packedBound_fitsNum h7le hPB1, packedBound_fitsNum h7le hPB2,
          packedBound_fitsNum h7le hPB3, packedBound_fitsNum h7le hPB4, packedBound_fitsNum h7le hPB5,
          packedBound_fitsNum h7le hPB6, hPB7, ?_⟩
  have h7lt : 7 * PNat + 1 < 256 ^ 17 := by unfold PNat; decide
  have hS : w7 = P_PACKED * Int.ofNat 7 - (pack17 e0 + pack17 e1 + pack17 e2 + pack17 e3 + pack17 e4 + pack17 e5 + pack17 e6) := by
    change w6 - pack17 e6 = _; change w5 - pack17 e5 - pack17 e6 = _; change w4 - pack17 e4 - pack17 e5 - pack17 e6 = _
    change w3 - pack17 e3 - pack17 e4 - pack17 e5 - pack17 e6 = _
    change w2 - pack17 e2 - pack17 e3 - pack17 e4 - pack17 e5 - pack17 e6 = _
    change w1 - pack17 e1 - pack17 e2 - pack17 e3 - pack17 e4 - pack17 e5 - pack17 e6 = _
    change P_PACKED * Int.ofNat 7 - pack17 e0 - pack17 e1 - pack17 e2 - pack17 e3 - pack17 e4 - pack17 e5 - pack17 e6 = _
    omega
  have hP0 := pack17_packedBound e0 h0; have hP1 := pack17_packedBound e1 h1
  have hP2 := pack17_packedBound e2 h2; have hP3 := pack17_packedBound e3 h3
  have hP4 := pack17_packedBound e4 h4; have hP5 := pack17_packedBound e5 h5
  have hP6 := pack17_packedBound e6 h6
  have hA1 := sc_packedBound_add hP0 hP1; have hA2 := sc_packedBound_add hA1 hP2
  have hA3 := sc_packedBound_add hA2 hP3; have hA4 := sc_packedBound_add hA3 hP4
  have hA5 := sc_packedBound_add hA4 hP5; have hA6 := sc_packedBound_add hA5 hP6
  have hSub := (b2_packedBound_sub_from_kP (k := 7) (by unfold PNat; decide) (by omega) hA6).2
  rw [hS, hSub,
      sc_unpack17_add hA5 hP6 (by unfold PNat; decide),
      sc_unpack17_add hA4 hP5 (by unfold PNat; decide),
      sc_unpack17_add hA3 hP4 (by unfold PNat; decide),
      sc_unpack17_add hA2 hP3 (by unfold PNat; decide),
      sc_unpack17_add hA1 hP2 (by unfold PNat; decide),
      sc_unpack17_add hP0 hP1 (by unfold PNat; decide),
      unpack17_pack17 e0 h0, unpack17_pack17 e1 h1, unpack17_pack17 e2 h2,
      unpack17_pack17 e3 h3, unpack17_pack17 e4 h4, unpack17_pack17 e5 h5, unpack17_pack17 e6 h6]

/-! ## Section 2: Semantic Value & Incremental Stack Definitions (`ip = 0 .. 1050`) -/

def b2v_0 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 2)
theorem b2v_0_canon (c : B2Ctx) : (b2v_0 c).canonical := sc_ef3_sub_canon _ _

def b2v_1 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 6)
theorem b2v_1_canon (c : B2Ctx) : (b2v_1 c).canonical := sc_ef3_sub_canon _ _

def b2v_2 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 7)
theorem b2v_2_canon (c : B2Ctx) : (b2v_2 c).canonical := sc_ef3_sub_canon _ _

def b2v_3 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 8)
theorem b2v_3_canon (c : B2Ctx) : (b2v_3 c).canonical := sc_ef3_sub_canon _ _

def b2v_4 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 9)
theorem b2v_4_canon (c : B2Ctx) : (b2v_4 c).canonical := sc_ef3_sub_canon _ _

def b2v_5 (c : B2Ctx) : EF3 := ef3OneMinus (c.gx 10)
theorem b2v_5_canon (c : B2Ctx) : (b2v_5 c).canonical := sc_ef3_sub_canon _ _

def b2v_6 (c : B2Ctx) : EF3 := EF3.add ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero) ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)
theorem b2v_6_canon (c : B2Ctx) : (b2v_6 c).canonical := sc_ef3_add_canon _ _

def b2v_7 (c : B2Ctx) : EF3 := EF3.add ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero) ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)
theorem b2v_7_canon (c : B2Ctx) : (b2v_7 c).canonical := sc_ef3_add_canon _ _

def b2v_8 (c : B2Ctx) : EF3 := EF3.add ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero) ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)
theorem b2v_8_canon (c : B2Ctx) : (b2v_8 c).canonical := sc_ef3_add_canon _ _

def b2v_9 (c : B2Ctx) : EF3 := EF3.add ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero) ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)
theorem b2v_9_canon (c : B2Ctx) : (b2v_9 c).canonical := sc_ef3_add_canon _ _

def b2v_10 (c : B2Ctx) : EF3 := EF3.mul (c.gx 10) (c.gx 9)
theorem b2v_10_canon (c : B2Ctx) : (b2v_10 c).canonical := sc_ef3_mul_canon _ _

def b2v_11 (c : B2Ctx) : EF3 := EF3.mul (c.gx 10) (b2v_4 c)
theorem b2v_11_canon (c : B2Ctx) : (b2v_11 c).canonical := sc_ef3_mul_canon _ _

def b2v_12 (c : B2Ctx) : EF3 := EF3.mul (b2v_11 c) (c.gx 8)
theorem b2v_12_canon (c : B2Ctx) : (b2v_12 c).canonical := sc_ef3_mul_canon _ _

def b2v_13 (c : B2Ctx) : EF3 := EF3.mul (b2v_12 c) (c.gx 7)
theorem b2v_13_canon (c : B2Ctx) : (b2v_13 c).canonical := sc_ef3_mul_canon _ _

def b2v_14 (c : B2Ctx) : EF3 := EF3.add (b2v_10 c) (b2v_13 c)
theorem b2v_14_canon (c : B2Ctx) : (b2v_14 c).canonical := sc_ef3_add_canon _ _

def b2v_15 (c : B2Ctx) : EF3 := ef3OneMinus (b2v_14 c)
theorem b2v_15_canon (c : B2Ctx) : (b2v_15 c).canonical := sc_ef3_sub_canon _ _

def b2v_16 (c : B2Ctx) : EF3 := EF3.mul (b2v_4 c) (b2v_5 c)
theorem b2v_16_canon (c : B2Ctx) : (b2v_16 c).canonical := sc_ef3_mul_canon _ _

def b2v_17 (c : B2Ctx) : EF3 := EF3.mul (b2v_2 c) (b2v_3 c)
theorem b2v_17_canon (c : B2Ctx) : (b2v_17 c).canonical := sc_ef3_mul_canon _ _

def b2v_18 (c : B2Ctx) : EF3 := EF3.mul (b2v_17 c) (b2v_16 c)
theorem b2v_18_canon (c : B2Ctx) : (b2v_18 c).canonical := sc_ef3_mul_canon _ _

def b2v_19 (c : B2Ctx) : EF3 := EF3.mul (b2v_1 c) (b2v_18 c)
theorem b2v_19_canon (c : B2Ctx) : (b2v_19 c).canonical := sc_ef3_mul_canon _ _

def b2v_20 (c : B2Ctx) : EF3 := EF3.mul (c.gx 6) (b2v_18 c)
theorem b2v_20_canon (c : B2Ctx) : (b2v_20 c).canonical := sc_ef3_mul_canon _ _

def b2v_21 (c : B2Ctx) : EF3 := EF3.mul (c.gx 6) (b2v_2 c)
theorem b2v_21_canon (c : B2Ctx) : (b2v_21 c).canonical := sc_ef3_mul_canon _ _

def b2v_22 (c : B2Ctx) : EF3 := EF3.mul (b2v_21 c) (c.gx 8)
theorem b2v_22_canon (c : B2Ctx) : (b2v_22 c).canonical := sc_ef3_mul_canon _ _

def b2v_23 (c : B2Ctx) : EF3 := EF3.mul (b2v_22 c) (b2v_4 c)
theorem b2v_23_canon (c : B2Ctx) : (b2v_23 c).canonical := sc_ef3_mul_canon _ _

def b2v_24 (c : B2Ctx) : EF3 := EF3.mul (b2v_23 c) (c.gx 10)
theorem b2v_24_canon (c : B2Ctx) : (b2v_24 c).canonical := sc_ef3_mul_canon _ _

def b2v_25 (c : B2Ctx) : EF3 := EF3.mul (b2v_16 c) (c.gx 8)
theorem b2v_25_canon (c : B2Ctx) : (b2v_25 c).canonical := sc_ef3_mul_canon _ _

def b2v_26 (c : B2Ctx) : EF3 := EF3.sub (b2v_15 c) (b2v_20 c)
theorem b2v_26_canon (c : B2Ctx) : (b2v_26 c).canonical := sc_ef3_sub_canon _ _

def b2v_27 (c : B2Ctx) : EF3 := EF3.sub (b2v_26 c) (b2v_24 c)
theorem b2v_27_canon (c : B2Ctx) : (b2v_27 c).canonical := sc_ef3_sub_canon _ _

def b2v_28 (c : B2Ctx) : EF3 := ef3OneMinus ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)
theorem b2v_28_canon (c : B2Ctx) : (b2v_28 c).canonical := sc_ef3_sub_canon _ _

def b2v_29 (c : B2Ctx) : EF3 := EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero) (b2v_0 c)
theorem b2v_29_canon (c : B2Ctx) : (b2v_29 c).canonical := sc_ef3_mul_canon _ _

def b2v_30 (c : B2Ctx) : EF3 := EF3.sub (b2v_28 c) (b2v_29 c)
theorem b2v_30_canon (c : B2Ctx) : (b2v_30 c).canonical := sc_ef3_sub_canon _ _

def b2v_31 (c : B2Ctx) : EF3 := EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2v_0 c)
theorem b2v_31_canon (c : B2Ctx) : (b2v_31 c).canonical := sc_ef3_mul_canon _ _

def b2v_32 (c : B2Ctx) : EF3 := EF3.mul (b2v_31 c) (b2v_6 c)
theorem b2v_32_canon (c : B2Ctx) : (b2v_32 c).canonical := sc_ef3_mul_canon _ _

def b2v_33 (c : B2Ctx) : EF3 := EF3.mul ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (c.gx 2)
theorem b2v_33_canon (c : B2Ctx) : (b2v_33 c).canonical := sc_ef3_mul_canon _ _

def b2v_34 (c : B2Ctx) : EF3 := EF3.mul (b2v_15 c) (b2v_28 c)
theorem b2v_34_canon (c : B2Ctx) : (b2v_34 c).canonical := sc_ef3_mul_canon _ _

def b2v_35 (c : B2Ctx) : EF3 := EF3.mul (b2v_15 c) (b2v_29 c)
theorem b2v_35_canon (c : B2Ctx) : (b2v_35 c).canonical := sc_ef3_mul_canon _ _

def b2v_36 (c : B2Ctx) : EF3 := EF3.mul (b2v_15 c) (b2v_31 c)
theorem b2v_36_canon (c : B2Ctx) : (b2v_36 c).canonical := sc_ef3_mul_canon _ _

def b2v_37 (c : B2Ctx) : EF3 := EF3.mul (b2v_27 c) (b2v_31 c)
theorem b2v_37_canon (c : B2Ctx) : (b2v_37 c).canonical := sc_ef3_mul_canon _ _

def b2v_38 (c : B2Ctx) : EF3 := EF3.mul (b2v_19 c) (b2v_31 c)
theorem b2v_38_canon (c : B2Ctx) : (b2v_38 c).canonical := sc_ef3_mul_canon _ _

def b2v_39 (c : B2Ctx) : EF3 := EF3.mul (b2v_19 c) (b2v_33 c)
theorem b2v_39_canon (c : B2Ctx) : (b2v_39 c).canonical := sc_ef3_mul_canon _ _

def b2v_40 (c : B2Ctx) : EF3 := EF3.mul (b2v_20 c) (b2v_31 c)
theorem b2v_40_canon (c : B2Ctx) : (b2v_40 c).canonical := sc_ef3_mul_canon _ _

def b2v_41 (c : B2Ctx) : EF3 := EF3.mul (b2v_24 c) (b2v_31 c)
theorem b2v_41_canon (c : B2Ctx) : (b2v_41 c).canonical := sc_ef3_mul_canon _ _

def b2v_42 (c : B2Ctx) : EF3 := m2v2ReconA c.col 0
theorem b2v_42_canon (c : B2Ctx) : (b2v_42 c).canonical := b2_reconA_canon c.col 0

def b2v_43 (c : B2Ctx) : EF3 := m2v2ReconA c.col 5
theorem b2v_43_canon (c : B2Ctx) : (b2v_43 c).canonical := b2_reconA_canon c.col 5

def b2v_44 (c : B2Ctx) : EF3 := m2v2ReconA c.col 10
theorem b2v_44_canon (c : B2Ctx) : (b2v_44 c).canonical := b2_reconA_canon c.col 10

def b2v_45 (c : B2Ctx) : EF3 := m2v2ReconA c.col 15
theorem b2v_45_canon (c : B2Ctx) : (b2v_45 c).canonical := b2_reconA_canon c.col 15

def b2v_46 (c : B2Ctx) : EF3 := m2v2ReconA c.col 20
theorem b2v_46_canon (c : B2Ctx) : (b2v_46 c).canonical := b2_reconA_canon c.col 20

def b2v_47 (c : B2Ctx) : EF3 := m2v2ReconA c.col 25
theorem b2v_47_canon (c : B2Ctx) : (b2v_47 c).canonical := b2_reconA_canon c.col 25

def b2v_48 (c : B2Ctx) : EF3 := m2v2ReconB c.col 30
theorem b2v_48_canon (c : B2Ctx) : (b2v_48 c).canonical := b2_reconB_canon c.col 30

def b2v_49 (c : B2Ctx) : EF3 := m2v2ReconB c.col 35
theorem b2v_49_canon (c : B2Ctx) : (b2v_49 c).canonical := b2_reconB_canon c.col 35

def b2v_50 (c : B2Ctx) : EF3 := m2v2ReconB c.col 45
theorem b2v_50_canon (c : B2Ctx) : (b2v_50 c).canonical := b2_reconB_canon c.col 45

def b2v_51 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29)) (Int.ofNat (2 ^ 7))) (c.gc 28)) (Int.ofNat (2 ^ 7))) (c.gc 27)
theorem b2v_51_canon (c : B2Ctx) : (b2v_51 c).canonical := sc_ef3_add_canon _ _

def b2v_52 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 61) (Int.ofNat (2 ^ 1))) (c.gc 60)) (Int.ofNat (2 ^ 1))) (c.gc 59)
theorem b2v_52_canon (c : B2Ctx) : (b2v_52 c).canonical := sc_ef3_add_canon _ _

def b2v_53 (c : B2Ctx) : EF3 := EF3.scale (b2v_52 c) (Int.ofNat (2 ^ 4))
theorem b2v_53_canon (c : B2Ctx) : (b2v_53 c).canonical := b2_ef3_scale_canon _ _

def b2v_54 (c : B2Ctx) : EF3 := EF3.sub (c.gc 12) (b2v_53 c)
theorem b2v_54_canon (c : B2Ctx) : (b2v_54 c).canonical := sc_ef3_sub_canon _ _

def b2v_55 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6))) (c.gc 14)) (Int.ofNat (2 ^ 7))) (c.gc 13)) (Int.ofNat (2 ^ 3))) (b2v_52 c)
theorem b2v_55_canon (c : B2Ctx) : (b2v_55 c).canonical := sc_ef3_add_canon _ _

def b2v_56 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7))) (c.gc 40)) (Int.ofNat (2 ^ 6))) (c.gc 44)) (Int.ofNat (2 ^ 6))) (c.gc 43)) (Int.ofNat (2 ^ 6))) (c.gc 42)) (Int.ofNat (2 ^ 6))) (c.gc 63)
theorem b2v_56_canon (c : B2Ctx) : (b2v_56 c).canonical := sc_ef3_add_canon _ _

def b2v_57 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6))) (c.gc 53)) (Int.ofNat (2 ^ 6))) (c.gc 52)) (Int.ofNat (2 ^ 7))) (c.gc 51)
theorem b2v_57_canon (c : B2Ctx) : (b2v_57 c).canonical := sc_ef3_add_canon _ _

def b2v_58 (c : B2Ctx) : EF3 := EF3.scale (EF3.sub (EF3.add (EF3.add (c.gc 55) (b2v_45 c)) (c.gc 57)) (b2v_43 c)) M2V2_INV_2_32
theorem b2v_58_canon (c : B2Ctx) : (b2v_58 c).canonical := b2_ef3_scale_canon _ _

def b2v_59 (c : B2Ctx) : EF3 := EF3.scale (EF3.sub (EF3.add (c.gc 56) (b2v_48 c)) (b2v_46 c)) M2V2_INV_2_32
theorem b2v_59_canon (c : B2Ctx) : (b2v_59 c).canonical := b2_ef3_scale_canon _ _

def b2v_60 (c : B2Ctx) : EF3 := EF3.scale (EF3.sub (EF3.add (EF3.add (b2v_43 c) (b2v_51 c)) (c.gc 58)) (b2v_49 c)) M2V2_INV_2_32
theorem b2v_60_canon (c : B2Ctx) : (b2v_60 c).canonical := b2_ef3_scale_canon _ _

def b2v_61 (c : B2Ctx) : EF3 := EF3.scale (EF3.sub (EF3.add (b2v_46 c) (b2v_56 c)) (b2v_50 c)) M2V2_INV_2_32
theorem b2v_61_canon (c : B2Ctx) : (b2v_61 c).canonical := b2_ef3_scale_canon _ _

def b2v_62 (c : B2Ctx) : EF3 := EF3.mul (c.gc 62) (EF3.sub (c.gc 30) (b2v_44 c))
theorem b2v_62_canon (c : B2Ctx) : (b2v_62 c).canonical := sc_ef3_mul_canon _ _

def b2v_63 (c : B2Ctx) : EF3 := EF3.mul (c.gc 62) (EF3.sub (c.gc 31) (b2v_47 c))
theorem b2v_63_canon (c : B2Ctx) : (b2v_63 c).canonical := sc_ef3_mul_canon _ _

def b2v_64 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1779033703)) (EF3.scale (b2v_7 c) (Int.ofNat 3144134277))) (EF3.scale (b2v_8 c) (Int.ofNat 1013904242))) (EF3.scale (b2v_9 c) (Int.ofNat 2773480762))
theorem b2v_64_canon (c : B2Ctx) : (b2v_64 c).canonical := sc_ef3_add_canon _ _

def b2v_65 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1359893119)) (EF3.scale (b2v_7 c) (Int.ofNat 2600822924))) (EF3.scale (b2v_8 c) (Int.ofNat 528734635))) (EF3.scale (b2v_9 c) (Int.ofNat 1541459225))
theorem b2v_65_canon (c : B2Ctx) : (b2v_65 c).canonical := sc_ef3_add_canon _ _

def b2v_66 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (b2v_8 c) (Int.ofNat (2 ^ 6))) (EF3.scale (b2v_9 c) (Int.ofNat 11))
theorem b2v_66_canon (c : B2Ctx) : (b2v_66 c).canonical := sc_ef3_add_canon _ _

def b2v_67 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 0))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 8)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 16)))) (EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 24)))
theorem b2v_67_canon (c : B2Ctx) : (b2v_67 c).canonical := sc_ef3_add_canon _ _

def b2v_68 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 4))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 12)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 20)))) (EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 28)))
theorem b2v_68_canon (c : B2Ctx) : (b2v_68 c).canonical := sc_ef3_add_canon _ _

def b2v_69 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 612632117)) (EF3.scale (b2v_7 c) (Int.ofNat 1889084066))) (EF3.scale (b2v_8 c) (Int.ofNat 1367479843))) (EF3.scale (b2v_9 c) (Int.ofNat 2281325261))
theorem b2v_69_canon (c : B2Ctx) : (b2v_69 c).canonical := sc_ef3_add_canon _ _

def b2v_70 (c : B2Ctx) : EF3 := EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 2129909794)) (EF3.scale (b2v_7 c) (Int.ofNat 2488352936))) (EF3.scale (b2v_8 c) (Int.ofNat 2813683299))) (EF3.scale (b2v_9 c) (Int.ofNat 2871656358))
theorem b2v_70_canon (c : B2Ctx) : (b2v_70 c).canonical := sc_ef3_add_canon _ _

def b2v_71 (c : B2Ctx) : EF3 := EF3.mul (b2v_41 c) (EF3.sub (b2v_47 c) (b2v_70 c))
theorem b2v_71_canon (c : B2Ctx) : (b2v_71 c).canonical := sc_ef3_mul_canon _ _

def b2v_72 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_71 c) (c.alphaAir)) (EF3.mul (b2v_41 c) (EF3.sub (b2v_44 c) (b2v_69 c)))
theorem b2v_72_canon (c : B2Ctx) : (b2v_72 c).canonical := sc_ef3_add_canon _ _

def b2v_73 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_72 c) (c.alphaAir)) (EF3.mul (b2v_40 c) (EF3.sub (b2v_47 c) (b2v_68 c)))
theorem b2v_73_canon (c : B2Ctx) : (b2v_73 c).canonical := sc_ef3_add_canon _ _

def b2v_74 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_73 c) (c.alphaAir)) (EF3.mul (b2v_40 c) (EF3.sub (b2v_44 c) (b2v_67 c)))
theorem b2v_74_canon (c : B2Ctx) : (b2v_74 c).canonical := sc_ef3_add_canon _ _

def b2v_75 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_74 c) (c.alphaAir)) (EF3.mul (b2v_39 c) (EF3.sub (c.gc 52) (c.gc 42)))
theorem b2v_75_canon (c : B2Ctx) : (b2v_75 c).canonical := sc_ef3_add_canon _ _

def b2v_76 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_75 c) (c.alphaAir)) (EF3.mul (b2v_39 c) (EF3.sub (c.gc 44) (c.gc 57)))
theorem b2v_76_canon (c : B2Ctx) : (b2v_76 c).canonical := sc_ef3_add_canon _ _

def b2v_77 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_76 c) (c.alphaAir)) (EF3.mul (b2v_38 c) (EF3.sub (c.gc 52) (b2v_47 c)))
theorem b2v_77_canon (c : B2Ctx) : (b2v_77 c).canonical := sc_ef3_add_canon _ _

def b2v_78 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_77 c) (c.alphaAir)) (EF3.mul (b2v_38 c) (EF3.sub (c.gc 44) (b2v_44 c)))
theorem b2v_78_canon (c : B2Ctx) : (b2v_78 c).canonical := sc_ef3_add_canon _ _

def b2v_79 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_78 c) (c.alphaAir)) (EF3.mul (b2v_37 c) (EF3.sub (EF3.add (c.gc 43) (b2v_63 c)) (c.gc 31)))
theorem b2v_79_canon (c : B2Ctx) : (b2v_79 c).canonical := sc_ef3_add_canon _ _

def b2v_80 (c : B2Ctx) : EF3 := EF3.add (b2v_47 c) (b2v_63 c)
theorem b2v_80_canon (c : B2Ctx) : (b2v_80 c).canonical := sc_ef3_add_canon _ _

def b2v_81 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_79 c) (c.alphaAir)) (EF3.mul (b2v_37 c) (EF3.sub (c.gc 42) (b2v_80 c)))
theorem b2v_81_canon (c : B2Ctx) : (b2v_81 c).canonical := sc_ef3_add_canon _ _

def b2v_82 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_81 c) (c.alphaAir)) (EF3.mul (b2v_37 c) (EF3.sub (EF3.add (c.gc 58) (b2v_62 c)) (c.gc 30)))
theorem b2v_82_canon (c : B2Ctx) : (b2v_82 c).canonical := sc_ef3_add_canon _ _

def b2v_83 (c : B2Ctx) : EF3 := EF3.add (b2v_44 c) (b2v_62 c)
theorem b2v_83_canon (c : B2Ctx) : (b2v_83 c).canonical := sc_ef3_add_canon _ _

def b2v_84 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_82 c) (c.alphaAir)) (EF3.mul (b2v_37 c) (EF3.sub (c.gc 57) (b2v_83 c)))
theorem b2v_84_canon (c : B2Ctx) : (b2v_84 c).canonical := sc_ef3_add_canon _ _

def b2v_85 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_84 c) (c.alphaAir)) (EF3.mul (b2v_36 c) (EF3.sub (b2v_49 c) (c.gc 62)))
theorem b2v_85_canon (c : B2Ctx) : (b2v_85 c).canonical := sc_ef3_add_canon _ _

def b2v_86 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_85 c) (c.alphaAir)) (EF3.mul (b2v_36 c) (EF3.sub (c.gc 56) (b2v_46 c)))
theorem b2v_86_canon (c : B2Ctx) : (b2v_86 c).canonical := sc_ef3_add_canon _ _

def b2v_87 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_86 c) (c.alphaAir)) (EF3.mul (b2v_36 c) (EF3.sub (c.gc 55) (b2v_43 c)))
theorem b2v_87_canon (c : B2Ctx) : (b2v_87 c).canonical := sc_ef3_add_canon _ _

def b2v_88 (c : B2Ctx) : EF3 := EF3.mul (b2v_15 c) (EF3.sub (b2v_42 c) (b2v_66 c))
theorem b2v_88_canon (c : B2Ctx) : (b2v_88 c).canonical := sc_ef3_mul_canon _ _

def b2v_89 (c : B2Ctx) : EF3 := EF3.add (EF3.scale (b2v_19 c) (Int.ofNat (2 ^ 5))) (EF3.scale (b2v_20 c) (Int.ofNat (2 ^ 6)))
theorem b2v_89_canon (c : B2Ctx) : (b2v_89 c).canonical := sc_ef3_add_canon _ _

def b2v_90 (c : B2Ctx) : EF3 := EF3.mul (b2v_9 c) (b2v_89 c)
theorem b2v_90_canon (c : B2Ctx) : (b2v_90 c).canonical := sc_ef3_mul_canon _ _

def b2v_91 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_87 c) (c.alphaAir)) (EF3.mul (b2v_29 c) (EF3.sub (b2v_88 c) (b2v_90 c)))
theorem b2v_91_canon (c : B2Ctx) : (b2v_91 c).canonical := sc_ef3_add_canon _ _

def b2v_92 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_91 c) (c.alphaAir)) (EF3.mul (b2v_35 c) (EF3.sub (c.gc 56) (b2v_64 c)))
theorem b2v_92_canon (c : B2Ctx) : (b2v_92 c).canonical := sc_ef3_add_canon _ _

def b2v_93 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_92 c) (c.alphaAir)) (EF3.mul (b2v_35 c) (EF3.sub (b2v_45 c) (b2v_65 c)))
theorem b2v_93_canon (c : B2Ctx) : (b2v_93 c).canonical := sc_ef3_add_canon _ _

def b2v_94 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_93 c) (c.alphaAir)) (EF3.mul (b2v_35 c) (EF3.sub (c.gc 55) (b2v_64 c)))
theorem b2v_94_canon (c : B2Ctx) : (b2v_94 c).canonical := sc_ef3_add_canon _ _

def b2v_95 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_94 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.sub (EF3.sub (c.gc 41) (c.gc 62)) (EF3.scale (c.gc 63) 2)))
theorem b2v_95_canon (c : B2Ctx) : (b2v_95 c).canonical := sc_ef3_add_canon _ _

def b2v_96 (c : B2Ctx) : EF3 := EF3.mul (b2v_15 c) (EF3.add (b2v_28 c) (b2v_31 c))
theorem b2v_96_canon (c : B2Ctx) : (b2v_96 c).canonical := sc_ef3_mul_canon _ _

def b2v_97 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_95 c) (c.alphaAir)) (EF3.mul (b2v_96 c) (EF3.mul (c.gc 62) (EF3.sub (c.gc 62) EF3.one)))
theorem b2v_97_canon (c : B2Ctx) : (b2v_97 c).canonical := sc_ef3_add_canon _ _

def b2v_98 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_97 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.sub (b2v_48 c) (b2v_55 c)))
theorem b2v_98_canon (c : B2Ctx) : (b2v_98 c).canonical := sc_ef3_add_canon _ _

def b2v_99 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_98 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.mul (c.gc 61) (EF3.sub (c.gc 61) EF3.one)))
theorem b2v_99_canon (c : B2Ctx) : (b2v_99 c).canonical := sc_ef3_add_canon _ _

def b2v_100 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_99 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.mul (c.gc 60) (EF3.sub (c.gc 60) EF3.one)))
theorem b2v_100_canon (c : B2Ctx) : (b2v_100 c).canonical := sc_ef3_add_canon _ _

def b2v_101 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_100 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.mul (c.gc 59) (EF3.sub (c.gc 59) EF3.one)))
theorem b2v_101_canon (c : B2Ctx) : (b2v_101 c).canonical := sc_ef3_add_canon _ _

def b2v_102 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_101 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.mul (b2v_61 c) (EF3.sub (b2v_61 c) EF3.one)))
theorem b2v_102_canon (c : B2Ctx) : (b2v_102 c).canonical := sc_ef3_add_canon _ _

def b2v_103 (c : B2Ctx) : EF3 := EF3.mul (b2v_60 c) (EF3.sub (b2v_60 c) (⟨Int.ofNat 1, 0, 0⟩))
theorem b2v_103_canon (c : B2Ctx) : (b2v_103 c).canonical := sc_ef3_mul_canon _ _

def b2v_104 (c : B2Ctx) : EF3 := EF3.mul (b2v_103 c) (EF3.sub (b2v_60 c) (⟨Int.ofNat 2, 0, 0⟩))
theorem b2v_104_canon (c : B2Ctx) : (b2v_104 c).canonical := sc_ef3_mul_canon _ _

def b2v_105 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_102 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (b2v_104 c))
theorem b2v_105_canon (c : B2Ctx) : (b2v_105 c).canonical := sc_ef3_add_canon _ _

def b2v_106 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_105 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (EF3.mul (b2v_59 c) (EF3.sub (b2v_59 c) EF3.one)))
theorem b2v_106_canon (c : B2Ctx) : (b2v_106 c).canonical := sc_ef3_add_canon _ _

def b2v_107 (c : B2Ctx) : EF3 := EF3.mul (b2v_58 c) (EF3.sub (b2v_58 c) (⟨Int.ofNat 1, 0, 0⟩))
theorem b2v_107_canon (c : B2Ctx) : (b2v_107 c).canonical := sc_ef3_mul_canon _ _

def b2v_108 (c : B2Ctx) : EF3 := EF3.mul (b2v_107 c) (EF3.sub (b2v_58 c) (⟨Int.ofNat 2, 0, 0⟩))
theorem b2v_108_canon (c : B2Ctx) : (b2v_108 c).canonical := sc_ef3_mul_canon _ _

def b2v_109 (c : B2Ctx) : EF3 := EF3.add (EF3.mul (b2v_106 c) (c.alphaAir)) (EF3.mul (b2v_34 c) (b2v_108 c))
theorem b2v_109_canon (c : B2Ctx) : (b2v_109 c).canonical := sc_ef3_add_canon _ _

def b2St_30 (c : B2Ctx) (rest : List ByteArray) : List ByteArray :=
  encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 (b2v_5 c)) :: encodeScriptNum (pack17 (b2v_4 c)) :: encodeScriptNum (pack17 (b2v_3 c)) :: encodeScriptNum (pack17 (b2v_2 c)) :: encodeScriptNum (pack17 (b2v_1 c)) :: encodeScriptNum (pack17 (b2v_0 c)) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest

def b2St_60 (c : B2Ctx) (rest : List ByteArray) : List ByteArray :=
  encodeScriptNum (pack17 (b2v_28 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 (b2v_27 c)) :: encodeScriptNum (pack17 (b2v_25 c)) :: encodeScriptNum (pack17 (b2v_24 c)) :: encodeScriptNum (pack17 (b2v_20 c)) :: encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest

def b2St_90 (c : B2Ctx) (rest : List ByteArray) : List ByteArray :=
  encodeScriptNum (pack17 (c.gc 61)) :: encodeScriptNum (pack17 (c.gc 60)) :: encodeScriptNum (pack17 (c.gc 59)) :: encodeScriptNum (pack17 (c.gc 58)) :: encodeScriptNum (pack17 (c.gc 57)) :: encodeScriptNum (pack17 (c.gc 56)) :: encodeScriptNum (pack17 (c.gc 55)) :: encodeScriptNum (pack17 (b2v_51 c)) :: encodeScriptNum (pack17 (b2v_50 c)) :: encodeScriptNum (pack17 (b2v_49 c)) :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest

def b2St_113 (c : B2Ctx) (rest : List ByteArray) : List ByteArray :=
  encodeScriptNum (pack17 (c.alphaAir)) :: encodeScriptNum (pack17 (b2v_70 c)) :: encodeScriptNum (pack17 (b2v_69 c)) :: encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest

/-! ## Section 3: Phase Theorems (`ip = 0 .. 1050`) -/

theorem b2Fn71_phaseA0 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 2041
      { ops := m2v2B2FnOps_71, ip := 0, codeSep := cs,
        stack := c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 151, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_00 := m2v2B2_lk_fn46 htbl
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_61 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_61
  have hlk_b2_62 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_62
  have hlk_b2_67 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_67
  apply rt_cast_cost (show (62 + (106 + (106 + (133 + (111 + (1240 + (96 + (154 + 33)))))))) = 2041 by decide)
  have hch_0 : RunsTo 62
      { ops := m2v2B2FnOps_71, ip := 0, codeSep := cs,
        stack := c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 18, codeSep := cs,
        stack := ByteArray.mk #[8] :: encodeScriptNum (Int.ofNat 48) :: c.rZc :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + 0)))))))))))))))))) = 62 by decide)
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 0 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 1 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0, 3]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 2 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 768)) (b2_enc_u16_n 0 3 768 rfl (by decide) (by decide))
    apply rt_split hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 3 (by decide))) (fitsNum_small 768 (by decide)) (by rw [c.hCol]; decide)
    rw [show c.colBytes.extract 0 768 = c.colLo from rfl, show c.colBytes.extract 768 c.colBytes.size = c.colHi from by unfold B2Ctx.colHi; rw [c.hCol]]
    apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 4 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 5 (by decide))) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 6 (by decide))) (by decide) (by decide)
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 7 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 8 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 0, _, (by rw [c.hRzc]; decide), fitsNum_small 0 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 0 (by decide)]
    apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 9 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 10 (by decide))) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 12 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 13 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 24, _, (by rw [c.hRzc]; decide), fitsNum_small 24 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 1 (by decide)]
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 14 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 15 (by decide))) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 17 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 106
      { ops := m2v2B2FnOps_71, ip := 18, codeSep := cs,
        stack := ByteArray.mk #[8] :: encodeScriptNum (Int.ofNat 48) :: c.rZc :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 36, codeSep := cs,
        stack := c.rZc :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + 0)))))))))))))))))) = 106 by decide)
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 18 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 48, _, (by rw [c.hRzc]; decide), fitsNum_small 48 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 2 (by decide)]
    apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 19 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 20 (by decide))) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[72]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 72)) (b2_enc_u8_n 72 72 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 22 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 23 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 72, _, (by rw [c.hRzc]; decide), fitsNum_small 72 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 3 (by decide)]
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 24 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 25 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[96]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 96)) (b2_enc_u8_n 96 96 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 27 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 28 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 96, _, (by rw [c.hRzc]; decide), fitsNum_small 96 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 4 (by decide)]
    apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 29 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 30 (by decide))) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[120]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 31 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 120)) (b2_enc_u8_n 120 120 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 32 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 33 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 120, _, (by rw [c.hRzc]; decide), fitsNum_small 120 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 5 (by decide)]
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 34 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 35 (by decide))) (fitsNum_small 15 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_1
  have hch_2 : RunsTo 106
      { ops := m2v2B2FnOps_71, ip := 36, codeSep := cs,
        stack := c.rZc :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 54, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + 0)))))))))))))))))) = 106 by decide)
    apply rt_push (.direct 2) (ByteArray.mk #[144, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 36 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 144)) (b2_enc_u8_hi_n 144 144 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 37 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 38 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 144, _, (by rw [c.hRzc]; decide), fitsNum_small 144 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 6 (by decide)]
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c0 39 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 0 (by decide))) (fitsNum_small 16 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[168, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 168)) (b2_enc_u8_hi_n 168 168 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 2 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 3 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 168, _, (by rw [c.hRzc]; decide), fitsNum_small 168 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 7 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[17]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 4 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 17)) (b2_enc_u8_n 17 17 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 5 (by decide))) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[192, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 6 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 192)) (b2_enc_u8_hi_n 192 192 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 7 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 8 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 192, _, (by rw [c.hRzc]; decide), fitsNum_small 192 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 8 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[18]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 18)) (b2_enc_u8_n 18 18 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 10 (by decide))) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[216, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 216)) (b2_enc_u8_hi_n 216 216 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 12 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 13 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 216, _, (by rw [c.hRzc]; decide), fitsNum_small 216 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 9 (by decide)]
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_2
  have hch_3 : RunsTo 133
      { ops := m2v2B2FnOps_71, ip := 54, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 72, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (pack17 (b2v_2 c)) :: encodeScriptNum (pack17 (b2v_1 c)) :: encodeScriptNum (pack17 (b2v_0 c)) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + (1 + ((1 + 31) + (1 + 0)))))))))))))))))) = 133 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[19]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 19)) (b2_enc_u8_n 19 19 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 15 (by decide))) (fitsNum_small 19 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 17 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 18 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.rZc, 240, _, (by rw [c.hRzc]; decide), fitsNum_small 240 (by decide), rfl, rfl⟩
    rw [b2_rzc_slice c 10 (by decide)]
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 19 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 20 (by decide))) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 21 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 22 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 2, _, (c.gx_canon 2 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_0 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 23 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 24 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 25 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 26 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 6, _, (c.gx_canon 6 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_1 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 27 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 28 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 29 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 30 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 7, _, (c.gx_canon 7 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_2 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 31 (by decide)))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_3
  have hch_4 : RunsTo 111
      { ops := m2v2B2FnOps_71, ip := 72, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum (pack17 (b2v_2 c)) :: encodeScriptNum (pack17 (b2v_1 c)) :: encodeScriptNum (pack17 (b2v_0 c)) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 90, codeSep := cs,
        stack := ByteArray.mk #[112] :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (b2v_5 c)) :: encodeScriptNum (pack17 (b2v_4 c)) :: encodeScriptNum (pack17 (b2v_3 c)) :: encodeScriptNum (pack17 (b2v_2 c)) :: encodeScriptNum (pack17 (b2v_1 c)) :: encodeScriptNum (pack17 (b2v_0 c)) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 31) + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))) = 111 by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 32 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 33 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 34 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 8, _, (c.gx_canon 8 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_3 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 35 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 36 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 38 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 9, _, (c.gx_canon 9 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_4 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c1 39 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 0 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 1 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 2 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 10, _, (c.gx_canon 10 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_5 c))) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 3 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 4 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 5 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 6 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 7 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 8 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 9 (by decide))) (by decide) (by decide)
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_4
  have hch_5 : RunsTo 1240
      { ops := m2v2B2FnOps_71, ip := 90, codeSep := cs,
        stack := ByteArray.mk #[112] :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (b2v_5 c)) :: encodeScriptNum (pack17 (b2v_4 c)) :: encodeScriptNum (pack17 (b2v_3 c)) :: encodeScriptNum (pack17 (b2v_2 c)) :: encodeScriptNum (pack17 (b2v_1 c)) :: encodeScriptNum (pack17 (b2v_0 c)) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (c.gx 9)) :: encodeScriptNum (pack17 (c.gx 8)) :: encodeScriptNum (pack17 (c.gx 7)) :: encodeScriptNum (pack17 (c.gx 6)) :: encodeScriptNum (pack17 (c.gx 5)) :: encodeScriptNum (pack17 (c.gx 4)) :: encodeScriptNum (pack17 (c.gx 3)) :: encodeScriptNum (pack17 (c.gx 2)) :: encodeScriptNum (pack17 (c.gx 1)) :: encodeScriptNum (pack17 (c.gx 0)) :: c.colHi :: c.colLo :: c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 108, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 7) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show ((1 + 598) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 598) + (1 + (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + (1 + 0)))))))))))))))))) = 1240 by decide)
    apply rt_invoke cert_m2v2_b2Fn67_EQ3_TAB hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 10 (by decide))) hlk_b2_67 decode_m2v2B2FnBody_67 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 3, c.gx 4, c.gx 5, _, (c.gx_canon 3 (by decide)), (c.gx_canon 4 (by decide)), (c.gx_canon 5 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 12 (by decide))) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 13 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 14 (by decide))) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 15 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 16 (by decide))) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 17 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn67_EQ3_TAB hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 18 (by decide))) hlk_b2_67 decode_m2v2B2FnBody_67 ⟨hcfg, htbl, rfl, rfl, rfl, c.gx 0, c.gx 1, c.gx 2, _, (c.gx_canon 0 (by decide)), (c.gx_canon 1 (by decide)), (c.gx_canon 2 (by decide)), rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 19 (by decide))) (by decide) (by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 20 (by decide))) (fitsNum_small 0 (by decide)) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 21 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 22 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[82]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 23 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn61_ADD_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 24 (by decide))) hlk_b2_61 decode_m2v2B2FnBody_61 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, PNat, pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero), pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero), _, by unfold PNat; decide, (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 0 (by decide))), (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 4 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 0 (by decide))), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 4 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_6 c))) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 25 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 26 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 27 (by decide)))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_5
  have hch_6 : RunsTo 96
      { ops := m2v2B2FnOps_71, ip := 108, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 7) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 126, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 28) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 26) + (1 + (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + (1 + 0)))))))))))))))))) = 96 by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 28 (by decide))) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[82]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 29 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn61_ADD_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 30 (by decide))) hlk_b2_61 decode_m2v2B2FnBody_61 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, PNat, pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero), pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero), _, by unfold PNat; decide, (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 1 (by decide))), (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 5 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 1 (by decide))), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 5 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_7 c))) rfl
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 31 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 32 (by decide))) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 33 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 34 (by decide))) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[82]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 35 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn61_ADD_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 36 (by decide))) hlk_b2_61 decode_m2v2B2FnBody_61 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, PNat, pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero), pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero), _, by unfold PNat; decide, (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 2 (by decide))), (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 6 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 2 (by decide))), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 6 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_8 c))) rfl
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 37 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 38 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c2 39 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 0 (by decide))) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[82]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 1 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn61_ADD_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 2 (by decide))) hlk_b2_61 decode_m2v2B2FnBody_61 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, PNat, pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero), pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero), _, by unfold PNat; decide, (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 3 (by decide))), (pack17_packedBound ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 7 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 3 (by decide))), (unpack17_pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 0 (by decide)) (c.gx_canon 1 (by decide)) (c.gx_canon 2 (by decide)) 7 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_9 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 3 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 4 (by decide))) (fitsNum_small 26 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[28]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 5 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 28)) (b2_enc_u8_n 28 28 rfl (by decide) (by decide))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_6
  have hch_7 : RunsTo 154
      { ops := m2v2B2FnOps_71, ip := 126, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 28) :: encodeScriptNum (pack17 (c.gx 10)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 144, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + ((1 + 34) + (1 + 0)))))))))))))))))) = 154 by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 6 (by decide))) (fitsNum_small 28 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 7 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 8 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 10) (c.gx_canon 10 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 9) (c.gx_canon 9 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gx 10) (c.gx_canon 10 (by decide))), (unpack17_pack17 (c.gx 9) (c.gx_canon 9 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_10 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[27]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 27)) (b2_enc_u8_n 27 27 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 10 (by decide))) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 12 (by decide))) (fitsNum_small 23 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 13 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 14 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 10) (c.gx_canon 10 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_4 c) (b2v_4_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gx 10) (c.gx_canon 10 (by decide))), (unpack17_pack17 (b2v_4 c) (b2v_4_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_11 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 15 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 16 (by decide))) (fitsNum_small 30 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 17 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 18 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_11 c) (b2v_11_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 8) (c.gx_canon 8 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_11 c) (b2v_11_canon c)), (unpack17_pack17 (c.gx 8) (c.gx_canon 8 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_12 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[31]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 19 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 31)) (b2_enc_u8_n 31 31 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 20 (by decide))) (fitsNum_small 31 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 21 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 22 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_12 c) (b2v_12_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 7) (c.gx_canon 7 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_12 c) (b2v_12_canon c)), (unpack17_pack17 (c.gx 7) (c.gx_canon 7 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_13 c))) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 23 (by decide)))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_7
  have hch_8 : RunsTo 33
      { ops := m2v2B2FnOps_71, ip := 144, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 1) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 151, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + 0))))))) = 33 by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 24 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 25 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 26 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[82]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 27 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn61_ADD_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 28 (by decide))) hlk_b2_61 decode_m2v2B2FnBody_61 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, PNat, pack17 (b2v_10 c), pack17 (b2v_13 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_10 c) (b2v_10_canon c)), (pack17_packedBound (b2v_13 c) (b2v_13_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_10 c) (b2v_10_canon c)), (unpack17_pack17 (b2v_13 c) (b2v_13_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_14 c))) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 29 (by decide))) (by decide) (by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 30 (by decide))) (fitsNum_small 0 (by decide)) rfl
    exact b2_rt_refl (by omega)
  exact hch_8

theorem b2Fn71_phaseA1 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 1056
      { ops := m2v2B2FnOps_71, ip := 151, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 301, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_00 := m2v2B2_lk_fn46 htbl
  have hlk_b2_59 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_59
  have hlk_b2_62 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_62
  apply rt_cast_cost (show (151 + (120 + (154 + (113 + (118 + (120 + (120 + (120 + 40)))))))) = 1056 by decide)
  have hch_0 : RunsTo 151
      { ops := m2v2B2FnOps_71, ip := 151, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 169, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + ((1 + 31) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + ((1 + 34) + 0)))))))))))))))))) = 151 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 31 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 32 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, b2v_14 c, _, (b2v_14_canon c), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_15 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 33 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 34 (by decide))) (fitsNum_small 25 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 36 (by decide))) (fitsNum_small 25 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 38 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_4 c) (b2v_4_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_5 c) (b2v_5_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_4 c) (b2v_4_canon c)), (unpack17_pack17 (b2v_5 c) (b2v_5_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_16 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[28]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c3 39 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 28)) (b2_enc_u8_n 28 28 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 0 (by decide))) (fitsNum_small 28 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[28]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 28)) (b2_enc_u8_n 28 28 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 2 (by decide))) (fitsNum_small 28 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 3 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 4 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_2 c) (b2v_2_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_3 c) (b2v_3_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_2 c) (b2v_2_canon c)), (unpack17_pack17 (b2v_3 c) (b2v_3_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_17 c))) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 5 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 6 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 7 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 8 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_17 c) (b2v_17_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_16 c) (b2v_16_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_17 c) (b2v_17_canon c)), (unpack17_pack17 (b2v_16 c) (b2v_16_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_18 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 120
      { ops := m2v2B2FnOps_71, ip := 169, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 187, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_21 c)) :: encodeScriptNum (pack17 (b2v_20 c)) :: encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + 0)))))))))))))))))) = 120 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 10 (by decide))) (fitsNum_small 30 (by decide)) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 11 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 12 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 13 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 14 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_1 c) (b2v_1_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_18 c) (b2v_18_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_1 c) (b2v_1_canon c)), (unpack17_pack17 (b2v_18 c) (b2v_18_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_19 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[37]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 15 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 37)) (b2_enc_u8_n 37 37 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 16 (by decide))) (fitsNum_small 37 (by decide)) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 17 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 18 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 19 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 20 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 6) (c.gx_canon 6 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_18 c) (b2v_18_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gx 6) (c.gx_canon 6 (by decide))), (unpack17_pack17 (b2v_18 c) (b2v_18_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_20 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[38]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 38)) (b2_enc_u8_n 38 38 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 22 (by decide))) (fitsNum_small 38 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[32]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 32)) (b2_enc_u8_n 32 32 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 24 (by decide))) (fitsNum_small 32 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 25 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 26 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 6) (c.gx_canon 6 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_2 c) (b2v_2_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gx 6) (c.gx_canon 6 (by decide))), (unpack17_pack17 (b2v_2 c) (b2v_2_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_21 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_1
  have hch_2 : RunsTo 154
      { ops := m2v2B2FnOps_71, ip := 187, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_21 c)) :: encodeScriptNum (pack17 (b2v_20 c)) :: encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 205, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_25 c)) :: encodeScriptNum (pack17 (b2v_24 c)) :: encodeScriptNum (pack17 (b2v_20 c)) :: encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + 0)))))))))))))))))) = 154 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[37]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 27 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 37)) (b2_enc_u8_n 37 37 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 28 (by decide))) (fitsNum_small 37 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 29 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 30 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_21 c) (b2v_21_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 8) (c.gx_canon 8 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_21 c) (b2v_21_canon c)), (unpack17_pack17 (c.gx 8) (c.gx_canon 8 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_22 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 31 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 32 (by decide))) (fitsNum_small 30 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 33 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 34 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_22 c) (b2v_22_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_4 c) (b2v_4_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_22 c) (b2v_22_canon c)), (unpack17_pack17 (b2v_4 c) (b2v_4_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_23 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[35]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 35)) (b2_enc_u8_n 35 35 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 36 (by decide))) (fitsNum_small 35 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 38 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_23 c) (b2v_23_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 10) (c.gx_canon 10 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_23 c) (b2v_23_canon c)), (unpack17_pack17 (c.gx 10) (c.gx_canon 10 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_24 c))) rfl
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c4 39 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 0 (by decide))) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[38]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 38)) (b2_enc_u8_n 38 38 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 2 (by decide))) (fitsNum_small 38 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 3 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 4 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_16 c) (b2v_16_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 8) (c.gx_canon 8 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_16 c) (b2v_16_canon c)), (unpack17_pack17 (c.gx 8) (c.gx_canon 8 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_25 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_2
  have hch_3 : RunsTo 113
      { ops := m2v2B2FnOps_71, ip := 205, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_25 c)) :: encodeScriptNum (pack17 (b2v_24 c)) :: encodeScriptNum (pack17 (b2v_20 c)) :: encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_18 c)) :: encodeScriptNum (pack17 (b2v_16 c)) :: encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_14 c)) :: encodeScriptNum (pack17 (b2v_13 c)) :: encodeScriptNum (pack17 (b2v_10 c)) :: encodeScriptNum (pack17 (b2v_9 c)) :: encodeScriptNum (pack17 (b2v_8 c)) :: encodeScriptNum (pack17 (b2v_7 c)) :: encodeScriptNum (pack17 (b2v_6 c)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 4 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 5 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 6 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)).getD 7 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 1 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 2 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 3 EF3.zero)) :: encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 4 EF3.zero)) :: b2St_30 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 223, codeSep := cs,
        stack := encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + ((1 + 32) + (1 + (1 + (1 + ((1 + 32) + (1 + (1 + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + 0)))))))))))))))))) = 113 by decide)
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 5 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 6 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 7 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 8 (by decide))) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 9 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn59_SUB_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 10 (by decide))) hlk_b2_59 decode_m2v2B2FnBody_59 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (b2v_15 c), pack17 (b2v_20 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (pack17_packedBound (b2v_20 c) (b2v_20_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), (unpack17_pack17 (b2v_20 c) (b2v_20_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_26 c))) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 11 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 12 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 13 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn59_SUB_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 14 (by decide))) hlk_b2_59 decode_m2v2B2FnBody_59 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (b2v_26 c), pack17 (b2v_24 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_26 c) (b2v_26_canon c)), (pack17_packedBound (b2v_24 c) (b2v_24_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_26 c) (b2v_26_canon c)), (unpack17_pack17 (b2v_24 c) (b2v_24_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_27 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 15 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 16 (by decide))) (fitsNum_small 30 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 17 (by decide))) (by decide) (by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 18 (by decide))) (fitsNum_small 0 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 19 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn62_ONE_MINUS_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 20 (by decide))) hlk_b2_62 decode_m2v2B2FnBody_62 ⟨hcfg, htbl, rfl, rfl, rfl, (m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero, _, (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_28 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 22 (by decide))) (fitsNum_small 25 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_3
  have hch_4 : RunsTo 118
      { ops := m2v2B2FnOps_71, ip := 223, codeSep := cs,
        stack := encodeScriptNum (pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 241, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 32) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + 0)))))))))))))))))) = 118 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[39]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 39)) (b2_enc_u8_n 39 39 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 24 (by decide))) (fitsNum_small 39 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 25 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 26 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 0 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_0 c) (b2v_0_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 0 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 0 (by decide))), (unpack17_pack17 (b2v_0 c) (b2v_0_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_29 c))) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 27 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 28 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 29 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 30 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 31 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn59_SUB_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 32 (by decide))) hlk_b2_59 decode_m2v2B2FnBody_59 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (b2v_28 c), pack17 (b2v_29 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_28 c) (b2v_28_canon c)), (pack17_packedBound (b2v_29 c) (b2v_29_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_29 c) (b2v_29_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_30 c))) rfl
    apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 33 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 34 (by decide))) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[41]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 41)) (b2_enc_u8_n 41 41 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 36 (by decide))) (fitsNum_small 41 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 38 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_0 c) (b2v_0_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (unpack17_pack17 (b2v_0 c) (b2v_0_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_31 c))) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c5 39 (by decide))) (by decide) (by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 0 (by decide))) (fitsNum_small 0 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_4
  have hch_5 : RunsTo 120
      { ops := m2v2B2FnOps_71, ip := 241, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 259, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + 0)))))))))))))))))) = 120 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 2 (by decide))) (fitsNum_small 20 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 3 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 4 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_6 c) (b2v_6_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_31 c) (b2v_31_canon c)), (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_32 c))) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 5 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 6 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[52]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 52)) (b2_enc_u8_n 52 52 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 8 (by decide))) (fitsNum_small 52 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 9 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 10 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gx 2) (c.gx_canon 2 (by decide))), rfl, rfl⟩
    rw [(unpack17_pack17 ((m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)).getD 7 EF3.zero) (b2_eq3Tab_getD_canon (c.gx_canon 3 (by decide)) (c.gx_canon 4 (by decide)) (c.gx_canon 5 (by decide)) 7 (by decide))), (unpack17_pack17 (c.gx 2) (c.gx_canon 2 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_33 c))) rfl
    apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 11 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 12 (by decide))) (fitsNum_small 14 (by decide)) rfl
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 13 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 14 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 15 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 16 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_28 c) (b2v_28_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_34 c))) rfl
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 17 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 18 (by decide))) (fitsNum_small 15 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_5
  have hch_6 : RunsTo 120
      { ops := m2v2B2FnOps_71, ip := 259, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_15 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 277, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + 0)))))))))))))))))) = 120 by decide)
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 19 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 20 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 21 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 22 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_29 c) (b2v_29_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), (unpack17_pack17 (b2v_29 c) (b2v_29_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_35 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 23 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 24 (by decide))) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 25 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 26 (by decide))) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 27 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 28 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_36 c))) rfl
    apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 29 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 30 (by decide))) (fitsNum_small 10 (by decide)) rfl
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 31 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 32 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 33 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 34 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_27 c) (b2v_27_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_27 c) (b2v_27_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_37 c))) rfl
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 35 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 36 (by decide))) (fitsNum_small 15 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_6
  have hch_7 : RunsTo 120
      { ops := m2v2B2FnOps_71, ip := 277, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_19 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 295, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_24 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + 0)))))))))))))))))) = 120 by decide)
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 37 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 38 (by decide))) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c6 39 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 0 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_19 c) (b2v_19_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_19 c) (b2v_19_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_38 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 1 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 2 (by decide))) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 3 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 4 (by decide))) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 5 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 6 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_19 c) (b2v_19_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_33 c) (b2v_33_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_19 c) (b2v_19_canon c)), (unpack17_pack17 (b2v_33 c) (b2v_33_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_39 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 7 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 8 (by decide))) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 9 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 10 (by decide))) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 11 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 12 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_20 c) (b2v_20_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_20 c) (b2v_20_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_40 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 13 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 14 (by decide))) (fitsNum_small 16 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_7
  have hch_8 : RunsTo 40
      { ops := m2v2B2FnOps_71, ip := 295, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_24 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 301, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 34) + (1 + (1 + 0)))))) = 40 by decide)
    apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 15 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 16 (by decide))) (fitsNum_small 10 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 17 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 18 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_24 c) (b2v_24_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_31 c) (b2v_31_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_24 c) (b2v_24_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_41 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 19 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 20 (by decide))) (fitsNum_small 64 (by decide)) rfl
    exact b2_rt_refl (by omega)
  exact hch_8

theorem b2Fn71_phaseA2 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 1889
      { ops := m2v2B2FnOps_71, ip := 301, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 450, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_01 := m2v2B2_lk_fn47 htbl
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_1 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_1
  have hlk_b2_10 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_10
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_59 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_59
  have hlk_b2_65 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_65
  have hlk_b2_66 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_66
  apply rt_cast_cost (show (594 + (450 + (469 + (84 + (106 + (92 + 94)))))) = 1889 by decide)
  have hch_0 : RunsTo 594
      { ops := m2v2B2FnOps_71, ip := 301, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 319, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + 0)))))))))))))))))) = 594 by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 21 (by decide))) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 22 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 23 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 0, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (0 + j + 1) = 24 * (0 + j) + 24 by omega, b2_colLo_slice c (0 + j) (by omega)]; exact c.gc_canon (0 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 0 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_42 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 24 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 65)) (b2_enc_u8_n 65 65 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 25 (by decide))) (fitsNum_small 65 (by decide)) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 26 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 27 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 28 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 5, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (5 + j + 1) = 24 * (5 + j) + 24 by omega, b2_colLo_slice c (5 + j) (by omega)]; exact c.gc_canon (5 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 5 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_43 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 29 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 66)) (b2_enc_u8_n 66 66 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 30 (by decide))) (fitsNum_small 66 (by decide)) rfl
    apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 31 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 32 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 33 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 10, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (10 + j + 1) = 24 * (10 + j) + 24 by omega, b2_colLo_slice c (10 + j) (by omega)]; exact c.gc_canon (10 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 10 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_44 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 34 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 67)) (b2_enc_u8_n 67 67 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 35 (by decide))) (fitsNum_small 67 (by decide)) rfl
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 36 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 38 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 15, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (15 + j + 1) = 24 * (15 + j) + 24 by omega, b2_colLo_slice c (15 + j) (by omega)]; exact c.gc_canon (15 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 15 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_45 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 450
      { ops := m2v2B2FnOps_71, ip := 319, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 337, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: c.colHi :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + 0)))))))))))))))))) = 450 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[68]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c7 39 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 68)) (b2_enc_u8_n 68 68 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 0 (by decide))) (fitsNum_small 68 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 2 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 3 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 20, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (20 + j + 1) = 24 * (20 + j) + 24 by omega, b2_colLo_slice c (20 + j) (by omega)]; exact c.gc_canon (20 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 20 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_46 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[69]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 4 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 69)) (b2_enc_u8_n 69 69 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 5 (by decide))) (fitsNum_small 69 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 6 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[85]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 7 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn65_RECON_A hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 8 (by decide))) hlk_b2_65 decode_m2v2B2FnBody_65 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 32, 25, _, by decide, by decide, c.hColLo, (fun j hj => by rw [show 24 * (25 + j + 1) = 24 * (25 + j) + 24 by omega, b2_colLo_slice c (25 + j) (by omega)]; exact c.gc_canon (25 + j) (by omega)), rfl, rfl⟩
    rw [b2_reconA_colLo c 25 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_47 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 77)) (b2_enc_u8_n 77 77 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 10 (by decide))) (fitsNum_small 77 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 12 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn66_RECON_B hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 13 (by decide))) hlk_b2_66 decode_m2v2B2FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, c.colBytes, 64, 30, _, by decide, by decide, c.hCol, (fun j hj => by rw [show 24 * (30 + j + 1) = 24 * (30 + j) + 24 by omega, b2_col_slice c (30 + j) (by omega)]; exact c.gc_canon (30 + j) (by omega)), rfl, rfl⟩
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_48 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 70)) (b2_enc_u8_n 70 70 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 15 (by decide))) (fitsNum_small 70 (by decide)) rfl
    apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 16 (by decide)))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_1
  have hch_2 : RunsTo 469
      { ops := m2v2B2FnOps_71, ip := 337, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 3) :: c.colHi :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 380, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_51 c)) :: encodeScriptNum (pack17 (b2v_50 c)) :: encodeScriptNum (pack17 (b2v_49 c)) :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 144) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + ((1 + 23) + 0))))))))))))))))))))))))))))))))))))))))))) = 469 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 17 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn66_RECON_B hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 18 (by decide))) hlk_b2_66 decode_m2v2B2FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 32, 3, _, by decide, by decide, c.hColHi, (fun j hj => by rw [show 24 * (3 + j + 1) = 24 * (3 + j) + 24 by omega, b2_colHi_slice c (3 + j) (by omega)]; exact c.gc_canon (32 + (3 + j)) (by omega)), rfl, rfl⟩
    rw [b2_reconB_colHi c 3 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_49 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 19 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 71)) (b2_enc_u8_n 71 71 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 20 (by decide))) (fitsNum_small 71 (by decide)) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 21 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[111]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 22 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn66_RECON_B hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 23 (by decide))) hlk_b2_66 decode_m2v2B2FnBody_66 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 32, 13, _, by decide, by decide, c.hColHi, (fun j hj => by rw [show 24 * (13 + j + 1) = 24 * (13 + j) + 24 by omega, b2_colHi_slice c (13 + j) (by omega)]; exact c.gc_canon (32 + (13 + j)) (by omega)), rfl, rfl⟩
    rw [b2_reconB_colHi c 13 (by decide)]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_50 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 24 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 73)) (b2_enc_u8_n 73 73 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 25 (by decide))) (fitsNum_small 73 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[112, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 624)) (b2_enc_u16_n 112 2 624 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 27 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 28 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 624, _, (by rw [c.hColLo]; decide), fitsNum_small 624 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 26 (by decide)]
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 29 (by decide)))
    have hlsh_0 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) (pack17_packedBound (c.gc 26) (c.gc_canon 26 (by decide)))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 30 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 26) (c.gc_canon 26 (by decide)))) (fitsNum_small 6 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_0.1)
    have hulsh_1 : unpack17 ((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) = EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6)) := by rw [hlsh_0.2, (unpack17_pack17 (c.gc 26) (c.gc_canon 26 (by decide)))]
    apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 31 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 32 (by decide))) (fitsNum_small 74 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[88, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 33 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 600)) (b2_enc_u16_n 88 2 600 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[88]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 34 (by decide))) (by decide) (by decide)
    have hs1A_2 : PackedBound (((PNat) * 2 ^ 6) + PNat) (((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) := sc_packedBound_add hlsh_0.1 (pack17_packedBound (c.gc 25) (c.gc_canon 25 (by decide)))
    have hs1L_3 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_2
    have hus1_4 : unpack17 ((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_3.2, sc_unpack17_add hlsh_0.1 (pack17_packedBound _ (c.gc_canon 25 (by decide))) (by unfold PNat; decide), hulsh_1, unpack17_pack17 _ (c.gc_canon 25 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn1_SLICE_ADD_LSH6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 35 (by decide))) hlk_b2_1 decode_m2v2B2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, 600, (pack17 (c.gc 26)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColLo]; decide), fitsNum_small 600 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hlsh_0.1), by rw [b2_colLo_slice c 25 (by decide)]; exact (c.gc_canon 25 (by decide)), by rw [b2_colLo_slice c 25 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_2, by rw [b2_colLo_slice c 25 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_3.1, rfl, rfl⟩
    rw [b2_colLo_slice c 25 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 36 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 37 (by decide))) (fitsNum_small 74 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[184, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 38 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 696)) (b2_enc_u16_n 184 2 696 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c8 39 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 0 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 696, _, (by rw [c.hColLo]; decide), fitsNum_small 696 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 29 (by decide)]
    have haddp_5 : PackedBound (((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) (((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) := sc_packedBound_add hs1L_3.1 (pack17_packedBound (c.gc 29) (c.gc_canon 29 (by decide)))
    have huadd_6 : unpack17 (((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) = EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29) := by rw [sc_unpack17_add hs1L_3.1 (pack17_packedBound (c.gc 29) (c.gc_canon 29 (by decide))) (by unfold PNat; decide), hus1_4, (unpack17_pack17 (c.gc 29) (c.gc_canon 29 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 1 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hs1L_3.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 29) (c.gc_canon 29 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_5)
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 2 (by decide)))
    have hlsh_7 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 7) (by unfold PNat; decide) haddp_5
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 3 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_5) (fitsNum_small 7 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_7.1)
    have hulsh_8 : unpack17 ((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29)) (Int.ofNat (2 ^ 7)) := by rw [hlsh_7.2, huadd_6]
    apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 4 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 5 (by decide))) (fitsNum_small 74 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[160, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 6 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 672)) (b2_enc_u16_n 160 2 672 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 7 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 8 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 672, _, (by rw [c.hColLo]; decide), fitsNum_small 672 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 28 (by decide)]
    have haddp_9 : PackedBound (((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) * 2 ^ 7) + (PNat)) (((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 28))) := sc_packedBound_add hlsh_7.1 (pack17_packedBound (c.gc 28) (c.gc_canon 28 (by decide)))
    have huadd_10 : unpack17 (((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 28))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29)) (Int.ofNat (2 ^ 7))) (c.gc 28) := by rw [sc_unpack17_add hlsh_7.1 (pack17_packedBound (c.gc 28) (c.gc_canon 28 (by decide))) (by unfold PNat; decide), hulsh_8, (unpack17_pack17 (c.gc 28) (c.gc_canon 28 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 9 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hlsh_7.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 28) (c.gc_canon 28 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_9)
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 10 (by decide)))
    have hlsh_11 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 7) (by unfold PNat; decide) haddp_9
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 11 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_9) (fitsNum_small 7 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_11.1)
    have hulsh_12 : unpack17 ((((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 28))) * Int.ofNat (2 ^ 7)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29)) (Int.ofNat (2 ^ 7))) (c.gc 28)) (Int.ofNat (2 ^ 7)) := by rw [hlsh_11.2, huadd_10]
    apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 12 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 13 (by decide))) (fitsNum_small 74 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[136, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 648)) (b2_enc_u16_n 136 2 648 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 15 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 16 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 648, _, (by rw [c.hColLo]; decide), fitsNum_small 648 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 27 (by decide)]
    have haddp_13 : PackedBound (((((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) * 2 ^ 7) + (PNat)) * 2 ^ 7) + (PNat)) (((((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 28))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 27))) := sc_packedBound_add hlsh_11.1 (pack17_packedBound (c.gc 27) (c.gc_canon 27 (by decide)))
    have huadd_14 : unpack17 (((((((((pack17 (c.gc 26)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 25)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 29))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 28))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 27))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 26) (Int.ofNat (2 ^ 6))) (c.gc 25)) (Int.ofNat (2 ^ 6))) (c.gc 29)) (Int.ofNat (2 ^ 7))) (c.gc 28)) (Int.ofNat (2 ^ 7))) (c.gc 27) := by rw [sc_unpack17_add hlsh_11.1 (pack17_packedBound (c.gc 27) (c.gc_canon 27 (by decide))) (by unfold PNat; decide), hulsh_12, (unpack17_pack17 (c.gc 27) (c.gc_canon 27 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 17 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hlsh_11.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 27) (c.gc_canon 27 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_13)
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 18 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 19 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) haddp_13, rfl, rfl⟩
    rw [huadd_14]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_51 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_2
  have hch_3 : RunsTo 84
      { ops := m2v2B2FnOps_71, ip := 380, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_51 c)) :: encodeScriptNum (pack17 (b2v_50 c)) :: encodeScriptNum (pack17 (b2v_49 c)) :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 398, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 624) :: c.colHi :: encodeScriptNum (pack17 (c.gc 57)) :: encodeScriptNum (pack17 (c.gc 56)) :: encodeScriptNum (pack17 (c.gc 55)) :: encodeScriptNum (pack17 (b2v_51 c)) :: encodeScriptNum (pack17 (b2v_50 c)) :: encodeScriptNum (pack17 (b2v_49 c)) :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + 0)))))))))))))))))) = 84 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[73]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 20 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 73)) (b2_enc_u8_n 73 73 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 21 (by decide))) (fitsNum_small 73 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[40, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 22 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 552)) (b2_enc_u16_n 40 2 552 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 23 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 24 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 552, _, (by rw [c.hColHi]; decide), fitsNum_small 552 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 23 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[74]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 25 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 74)) (b2_enc_u8_n 74 74 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 26 (by decide))) (fitsNum_small 74 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[64, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 27 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 576)) (b2_enc_u16_n 64 2 576 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 28 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 29 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 576, _, (by rw [c.hColHi]; decide), fitsNum_small 576 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 24 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 30 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 75)) (b2_enc_u8_n 75 75 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 31 (by decide))) (fitsNum_small 75 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[88, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 32 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 600)) (b2_enc_u16_n 88 2 600 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 33 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 34 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 600, _, (by rw [c.hColHi]; decide), fitsNum_small 600 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 25 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[76]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 76)) (b2_enc_u8_n 76 76 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 36 (by decide))) (fitsNum_small 76 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[112, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 624)) (b2_enc_u16_n 112 2 624 rfl (by decide) (by decide))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_3
  have hch_4 : RunsTo 106
      { ops := m2v2B2FnOps_71, ip := 398, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 624) :: c.colHi :: encodeScriptNum (pack17 (c.gc 57)) :: encodeScriptNum (pack17 (c.gc 56)) :: encodeScriptNum (pack17 (c.gc 55)) :: encodeScriptNum (pack17 (b2v_51 c)) :: encodeScriptNum (pack17 (b2v_50 c)) :: encodeScriptNum (pack17 (b2v_49 c)) :: encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (b2v_47 c)) :: encodeScriptNum (pack17 (b2v_46 c)) :: encodeScriptNum (pack17 (b2v_45 c)) :: encodeScriptNum (pack17 (b2v_44 c)) :: encodeScriptNum (pack17 (b2v_43 c)) :: encodeScriptNum (pack17 (b2v_42 c)) :: encodeScriptNum (pack17 (b2v_41 c)) :: encodeScriptNum (pack17 (b2v_40 c)) :: encodeScriptNum (pack17 (b2v_39 c)) :: encodeScriptNum (pack17 (b2v_38 c)) :: encodeScriptNum (pack17 (b2v_37 c)) :: encodeScriptNum (pack17 (b2v_36 c)) :: encodeScriptNum (pack17 (b2v_35 c)) :: encodeScriptNum (pack17 (b2v_34 c)) :: encodeScriptNum (pack17 (b2v_33 c)) :: encodeScriptNum (pack17 (b2v_32 c)) :: encodeScriptNum (pack17 (b2v_31 c)) :: encodeScriptNum (pack17 (b2v_30 c)) :: encodeScriptNum (pack17 (b2v_29 c)) :: b2St_60 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 416, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 80) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + 0)))))))))))))))))) = 106 by decide)
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 38 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c9 39 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 624, _, (by rw [c.hColHi]; decide), fitsNum_small 624 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 26 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[77]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 0 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 77)) (b2_enc_u8_n 77 77 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 1 (by decide))) (fitsNum_small 77 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[136, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 2 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 648)) (b2_enc_u16_n 136 2 648 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 3 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 4 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 648, _, (by rw [c.hColHi]; decide), fitsNum_small 648 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 27 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[78]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 5 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 78)) (b2_enc_u8_n 78 78 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 6 (by decide))) (fitsNum_small 78 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[160, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 672)) (b2_enc_u16_n 160 2 672 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 8 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 9 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 672, _, (by rw [c.hColHi]; decide), fitsNum_small 672 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 28 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[79]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 10 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 79)) (b2_enc_u8_n 79 79 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 11 (by decide))) (fitsNum_small 79 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[184, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 12 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 696)) (b2_enc_u16_n 184 2 696 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 13 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 14 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 696, _, (by rw [c.hColHi]; decide), fitsNum_small 696 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 29 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[80]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 15 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 80)) (b2_enc_u8_n 80 80 rfl (by decide) (by decide))
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_4
  have hch_5 : RunsTo 92
      { ops := m2v2B2FnOps_71, ip := 416, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 80) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 437, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))))) = 92 by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 16 (by decide))) (fitsNum_small 80 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[208, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 17 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 720)) (b2_enc_u16_n 208 2 720 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 18 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 19 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 720, _, (by rw [c.hColHi]; decide), fitsNum_small 720 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 30 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 20 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 81)) (b2_enc_u8_n 81 81 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 21 (by decide))) (fitsNum_small 81 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[232, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 22 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 744)) (b2_enc_u16_n 232 2 744 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 23 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 24 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 744, _, (by rw [c.hColHi]; decide), fitsNum_small 744 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 31 (by decide)]
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 25 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 26 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 27 (by decide)))
    have hlsh_15 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 1) (by unfold PNat; decide) (pack17_packedBound (c.gc 61) (c.gc_canon 61 (by decide)))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 28 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 61) (c.gc_canon 61 (by decide)))) (fitsNum_small 1 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_15.1)
    have hulsh_16 : unpack17 ((pack17 (c.gc 61)) * Int.ofNat (2 ^ 1)) = EF3.scale (c.gc 61) (Int.ofNat (2 ^ 1)) := by rw [hlsh_15.2, (unpack17_pack17 (c.gc 61) (c.gc_canon 61 (by decide)))]
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 29 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 30 (by decide))) (fitsNum_small 4 (by decide)) rfl
    have haddp_17 : PackedBound (((PNat) * 2 ^ 1) + (PNat)) (((pack17 (c.gc 61)) * Int.ofNat (2 ^ 1)) + (pack17 (c.gc 60))) := sc_packedBound_add hlsh_15.1 (pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide)))
    have huadd_18 : unpack17 (((pack17 (c.gc 61)) * Int.ofNat (2 ^ 1)) + (pack17 (c.gc 60))) = EF3.add (EF3.scale (c.gc 61) (Int.ofNat (2 ^ 1))) (c.gc 60) := by rw [sc_unpack17_add hlsh_15.1 (pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide))) (by unfold PNat; decide), hulsh_16, (unpack17_pack17 (c.gc 60) (c.gc_canon 60 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 31 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hlsh_15.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 60) (c.gc_canon 60 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_17)
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 32 (by decide)))
    have hlsh_19 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 1) (by unfold PNat; decide) haddp_17
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 33 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_17) (fitsNum_small 1 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_19.1)
    have hulsh_20 : unpack17 ((((pack17 (c.gc 61)) * Int.ofNat (2 ^ 1)) + (pack17 (c.gc 60))) * Int.ofNat (2 ^ 1)) = EF3.scale (EF3.add (EF3.scale (c.gc 61) (Int.ofNat (2 ^ 1))) (c.gc 60)) (Int.ofNat (2 ^ 1)) := by rw [hlsh_19.2, huadd_18]
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 34 (by decide)))
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 35 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
    apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 36 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 5, (((PNat) * 2 ^ 1) + (PNat)) * 2 ^ 1, PNat, (((pack17 (c.gc 61)) * Int.ofNat (2 ^ 1)) + (pack17 (c.gc 60))) * Int.ofNat (2 ^ 1), pack17 (c.gc 59), _, fitsNum_small 5 (by decide), by unfold PNat; decide, hlsh_19.1, (pack17_packedBound (c.gc 59) (c.gc_canon 59 (by decide))), rfl, rfl, rfl⟩
    rw [hulsh_20, (unpack17_pack17 (c.gc 59) (c.gc_canon 59 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_52 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_5
  have hch_6 : RunsTo 94
      { ops := m2v2B2FnOps_71, ip := 437, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 450, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 26) + (1 + (1 + (1 + (1 + (1 + ((1 + 23) + (1 + ((1 + 32) + (1 + (1 + 0))))))))))))) = 94 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[84]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 84)) (b2_enc_u8_n 84 84 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 38 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn10_PICK_SLICE288 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c10 39 (by decide))) hlk_b2_10 decode_m2v2B2FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 84, c.colLo, _, fitsNum_small 84 (by decide), rfl, (by rw [c.hColLo]; decide), rfl, rfl⟩
    rw [b2_colLo_slice c 12 (by decide)]
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 0 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 1 (by decide))) (fitsNum_small 1 (by decide)) rfl
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 2 (by decide)))
    have hlsh_21 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 4) (by unfold PNat; decide) (pack17_packedBound (b2v_52 c) (b2v_52_canon c))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 3 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_52 c) (b2v_52_canon c))) (fitsNum_small 4 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_21.1)
    have hulsh_22 : unpack17 ((pack17 (b2v_52 c)) * Int.ofNat (2 ^ 4)) = EF3.scale (b2v_52 c) (Int.ofNat (2 ^ 4)) := by rw [hlsh_21.2, (unpack17_pack17 (b2v_52 c) (b2v_52_canon c))]
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 4 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 5 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hlsh_21.1, rfl, rfl⟩
    rw [hulsh_22]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_53 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 6 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn59_SUB_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 7 (by decide))) hlk_b2_59 decode_m2v2B2FnBody_59 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (c.gc 12), pack17 (b2v_53 c), _, by unfold PNat; decide, (pack17_packedBound (c.gc 12) (c.gc_canon 12 (by decide))), (pack17_packedBound (b2v_53 c) (b2v_53_canon c)), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gc 12) (c.gc_canon 12 (by decide))), (unpack17_pack17 (b2v_53 c) (b2v_53_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_54 c))) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 8 (by decide))) (by decide) (by decide)
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 9 (by decide))) (fitsNum_small 0 (by decide)) rfl
    exact b2_rt_refl (by omega)
  exact hch_6

theorem b2Fn71_phaseA3 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 783
      { ops := m2v2B2FnOps_71, ip := 450, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 601, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 62)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_01 := m2v2B2_lk_fn47 htbl
  have hlk_b1_02 := m2v2B2_lk_fn48 htbl
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_1 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_1
  have hlk_b2_13 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_13
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_27 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_27
  have hlk_b2_38 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_38
  apply rt_cast_cost (show (160 + (168 + (176 + (48 + (81 + (70 + 80)))))) = 783 by decide)
  have hch_0 : RunsTo 160
      { ops := m2v2B2FnOps_71, ip := 450, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 477, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))))))))))) = 160 by decide)
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 10 (by decide)))
    have hlsh_0 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) (pack17_packedBound (b2v_54 c) (b2v_54_canon c))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 11 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_54 c) (b2v_54_canon c))) (fitsNum_small 6 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_0.1)
    have hulsh_1 : unpack17 ((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) = EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6)) := by rw [hlsh_0.2, (unpack17_pack17 (b2v_54 c) (b2v_54_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 12 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 86)) (b2_enc_u8_n 86 86 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 13 (by decide))) (fitsNum_small 86 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[90]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 15 (by decide))) (by decide) (by decide)
    have hs1A_2 : PackedBound (((PNat) * 2 ^ 6) + PNat) (((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) := sc_packedBound_add hlsh_0.1 (pack17_packedBound (c.gc 11) (c.gc_canon 11 (by decide)))
    have hs1L_3 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_2
    have hus1_4 : unpack17 ((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_3.2, sc_unpack17_add hlsh_0.1 (pack17_packedBound _ (c.gc_canon 11 (by decide))) (by unfold PNat; decide), hulsh_1, unpack17_pack17 _ (c.gc_canon 11 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 16 (by decide))) hlk_b2_27 decode_m2v2B2FnBody_27 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 264, (pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColLo]; decide), fitsNum_small 264 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hlsh_0.1), by rw [b2_colLo_slice c 11 (by decide)]; exact (c.gc_canon 11 (by decide)), by rw [b2_colLo_slice c 11 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_2, by rw [b2_colLo_slice c 11 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_3.1, rfl, rfl, rfl⟩
    rw [b2_colLo_slice c 11 (by decide)]
    apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 17 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[90]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 18 (by decide))) (by decide) (by decide)
    have hs1A_5 : PackedBound (((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) (((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) := sc_packedBound_add hs1L_3.1 (pack17_packedBound (c.gc 10) (c.gc_canon 10 (by decide)))
    have hs1L_6 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_5
    have hus1_7 : unpack17 ((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_6.2, sc_unpack17_add hs1L_3.1 (pack17_packedBound _ (c.gc_canon 10 (by decide))) (by unfold PNat; decide), hus1_4, unpack17_pack17 _ (c.gc_canon 10 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 19 (by decide))) hlk_b2_27 decode_m2v2B2FnBody_27 ⟨hcfg, htbl, rfl, rfl, rfl, c.colLo, c.colLo, 240, (((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColLo]; decide), fitsNum_small 240 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hs1L_3.1), by rw [b2_colLo_slice c 10 (by decide)]; exact (c.gc_canon 10 (by decide)), by rw [b2_colLo_slice c 10 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_5, by rw [b2_colLo_slice c 10 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_6.1, rfl, rfl, rfl⟩
    rw [b2_colLo_slice c 10 (by decide)]
    apply rt_push (.direct 2) (ByteArray.mk #[80, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 20 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 336)) (b2_enc_u16_n 80 1 336 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 21 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 22 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 336, _, (by rw [c.hColLo]; decide), fitsNum_small 336 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 14 (by decide)]
    have haddp_8 : PackedBound (((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) (((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) := sc_packedBound_add hs1L_6.1 (pack17_packedBound (c.gc 14) (c.gc_canon 14 (by decide)))
    have huadd_9 : unpack17 (((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6))) (c.gc 14) := by rw [sc_unpack17_add hs1L_6.1 (pack17_packedBound (c.gc 14) (c.gc_canon 14 (by decide))) (by unfold PNat; decide), hus1_7, (unpack17_pack17 (c.gc 14) (c.gc_canon 14 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 23 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hs1L_6.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 14) (c.gc_canon 14 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_8)
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 24 (by decide)))
    have hlsh_10 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 7) (by unfold PNat; decide) haddp_8
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 25 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_8) (fitsNum_small 7 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_10.1)
    have hulsh_11 : unpack17 ((((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) * Int.ofNat (2 ^ 7)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6))) (c.gc 14)) (Int.ofNat (2 ^ 7)) := by rw [hlsh_10.2, huadd_9]
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 86)) (b2_enc_u8_n 86 86 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 27 (by decide))) (fitsNum_small 86 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[56, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 28 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 312)) (b2_enc_u16_n 56 1 312 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 29 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 30 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 312, _, (by rw [c.hColLo]; decide), fitsNum_small 312 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 13 (by decide)]
    have haddp_12 : PackedBound (((((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) * 2 ^ 7) + (PNat)) (((((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 13))) := sc_packedBound_add hlsh_10.1 (pack17_packedBound (c.gc 13) (c.gc_canon 13 (by decide)))
    have huadd_13 : unpack17 (((((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 13))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6))) (c.gc 14)) (Int.ofNat (2 ^ 7))) (c.gc 13) := by rw [sc_unpack17_add hlsh_10.1 (pack17_packedBound (c.gc 13) (c.gc_canon 13 (by decide))) (by unfold PNat; decide), hulsh_11, (unpack17_pack17 (c.gc 13) (c.gc_canon 13 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 31 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hlsh_10.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 13) (c.gc_canon 13 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_12)
    apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 32 (by decide)))
    have hlsh_14 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 3) (by unfold PNat; decide) haddp_12
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 33 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_12) (fitsNum_small 3 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_14.1)
    have hulsh_15 : unpack17 ((((((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 13))) * Int.ofNat (2 ^ 3)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (b2v_54 c) (Int.ofNat (2 ^ 6))) (c.gc 11)) (Int.ofNat (2 ^ 6))) (c.gc 10)) (Int.ofNat (2 ^ 6))) (c.gc 14)) (Int.ofNat (2 ^ 7))) (c.gc 13)) (Int.ofNat (2 ^ 3)) := by rw [hlsh_14.2, huadd_13]
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 34 (by decide)))
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 35 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
    apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 36 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 2, (((((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) * 2 ^ 7) + (PNat)) * 2 ^ 3, PNat, (((((((((pack17 (b2v_54 c)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 11)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 10)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 14))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 13))) * Int.ofNat (2 ^ 3), pack17 (b2v_52 c), _, fitsNum_small 2 (by decide), by unfold PNat; decide, hlsh_14.1, (pack17_packedBound (b2v_52 c) (b2v_52_canon c)), rfl, rfl, rfl⟩
    rw [hulsh_15, (unpack17_pack17 (b2v_52 c) (b2v_52_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_55 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 168
      { ops := m2v2B2FnOps_71, ip := 477, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 498, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 27) + (1 + (1 + ((1 + 27) + 0))))))))))))))))))))) = 168 by decide)
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 37 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 38 (by decide))) (fitsNum_small 4 (by decide)) rfl
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c11 39 (by decide)))
    have hlsh_16 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 7) (by unfold PNat; decide) (pack17_packedBound (c.gc 62) (c.gc_canon 62 (by decide)))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 0 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 62) (c.gc_canon 62 (by decide)))) (fitsNum_small 7 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_16.1)
    have hulsh_17 : unpack17 ((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) = EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7)) := by rw [hlsh_16.2, (unpack17_pack17 (c.gc 62) (c.gc_canon 62 (by decide)))]
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 86)) (b2_enc_u8_n 86 86 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 2 (by decide))) (fitsNum_small 86 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[192, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 3 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 192)) (b2_enc_u8_hi_n 192 192 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[90]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 4 (by decide))) (by decide) (by decide)
    have hs1A_18 : PackedBound (((PNat) * 2 ^ 7) + PNat) (((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) := sc_packedBound_add hlsh_16.1 (pack17_packedBound (c.gc 40) (c.gc_canon 40 (by decide)))
    have hs1L_19 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_18
    have hus1_20 : unpack17 ((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7))) (c.gc 40)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_19.2, sc_unpack17_add hlsh_16.1 (pack17_packedBound _ (c.gc_canon 40 (by decide))) (by unfold PNat; decide), hulsh_17, unpack17_pack17 _ (c.gc_canon 40 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 5 (by decide))) hlk_b2_27 decode_m2v2B2FnBody_27 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 192, (pack17 (c.gc 62)) * Int.ofNat (2 ^ 7), _, (by rw [c.hColHi]; decide), fitsNum_small 192 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hlsh_16.1), by rw [b2_colHi_slice c 8 (by decide)]; exact (c.gc_canon 40 (by decide)), by rw [b2_colHi_slice c 8 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_18, by rw [b2_colHi_slice c 8 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_19.1, rfl, rfl, rfl⟩
    rw [b2_colHi_slice c 8 (by decide)]
    apply rt_push (.direct 2) (ByteArray.mk #[32, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 6 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 288)) (b2_enc_u16_n 32 1 288 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[90]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 7 (by decide))) (by decide) (by decide)
    have hs1A_21 : PackedBound (((((PNat) * 2 ^ 7) + PNat) * 2 ^ 6) + PNat) (((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) := sc_packedBound_add hs1L_19.1 (pack17_packedBound (c.gc 44) (c.gc_canon 44 (by decide)))
    have hs1L_22 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_21
    have hus1_23 : unpack17 ((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7))) (c.gc 40)) (Int.ofNat (2 ^ 6))) (c.gc 44)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_22.2, sc_unpack17_add hs1L_19.1 (pack17_packedBound _ (c.gc_canon 44 (by decide))) (by unfold PNat; decide), hus1_20, unpack17_pack17 _ (c.gc_canon 44 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 8 (by decide))) hlk_b2_27 decode_m2v2B2FnBody_27 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 288, (((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColHi]; decide), fitsNum_small 288 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hs1L_19.1), by rw [b2_colHi_slice c 12 (by decide)]; exact (c.gc_canon 44 (by decide)), by rw [b2_colHi_slice c 12 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_21, by rw [b2_colHi_slice c 12 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_22.1, rfl, rfl, rfl⟩
    rw [b2_colHi_slice c 12 (by decide)]
    apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[90]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 10 (by decide))) (by decide) (by decide)
    have hs1A_24 : PackedBound (((((((PNat) * 2 ^ 7) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) (((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) := sc_packedBound_add hs1L_22.1 (pack17_packedBound (c.gc 43) (c.gc_canon 43 (by decide)))
    have hs1L_25 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_24
    have hus1_26 : unpack17 ((((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7))) (c.gc 40)) (Int.ofNat (2 ^ 6))) (c.gc 44)) (Int.ofNat (2 ^ 6))) (c.gc 43)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_25.2, sc_unpack17_add hs1L_22.1 (pack17_packedBound _ (c.gc_canon 43 (by decide))) (by unfold PNat; decide), hus1_23, unpack17_pack17 _ (c.gc_canon 43 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn27_SLICE_ADD_LSH6_PICK56 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 11 (by decide))) hlk_b2_27 decode_m2v2B2FnBody_27 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, c.colHi, 264, (((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColHi]; decide), fitsNum_small 264 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hs1L_22.1), by rw [b2_colHi_slice c 11 (by decide)]; exact (c.gc_canon 43 (by decide)), by rw [b2_colHi_slice c 11 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_24, by rw [b2_colHi_slice c 11 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_25.1, rfl, rfl, rfl⟩
    rw [b2_colHi_slice c 11 (by decide)]
    apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 12 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[88]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 13 (by decide))) (by decide) (by decide)
    have hs1A_27 : PackedBound (((((((((PNat) * 2 ^ 7) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) (((((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 42)) := sc_packedBound_add hs1L_25.1 (pack17_packedBound (c.gc 42) (c.gc_canon 42 (by decide)))
    have hs1L_28 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_27
    have hus1_29 : unpack17 ((((((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 42)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 62) (Int.ofNat (2 ^ 7))) (c.gc 40)) (Int.ofNat (2 ^ 6))) (c.gc 44)) (Int.ofNat (2 ^ 6))) (c.gc 43)) (Int.ofNat (2 ^ 6))) (c.gc 42)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_28.2, sc_unpack17_add hs1L_25.1 (pack17_packedBound _ (c.gc_canon 42 (by decide))) (by unfold PNat; decide), hus1_26, unpack17_pack17 _ (c.gc_canon 42 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn1_SLICE_ADD_LSH6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 14 (by decide))) hlk_b2_1 decode_m2v2B2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 240, (((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColHi]; decide), fitsNum_small 240 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hs1L_25.1), by rw [b2_colHi_slice c 10 (by decide)]; exact (c.gc_canon 42 (by decide)), by rw [b2_colHi_slice c 10 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_27, by rw [b2_colHi_slice c 10 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_28.1, rfl, rfl⟩
    rw [b2_colHi_slice c 10 (by decide)]
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 15 (by decide)))
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 16 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
    apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 17 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 4, (((((((((PNat) * 2 ^ 7) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6, PNat, (((((((((pack17 (c.gc 62)) * Int.ofNat (2 ^ 7)) + pack17 (c.gc 40)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 44)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 43)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 42)) * Int.ofNat (2 ^ 6), pack17 (c.gc 63), _, fitsNum_small 4 (by decide), by unfold PNat; decide, hs1L_28.1, (pack17_packedBound (c.gc 63) (c.gc_canon 63 (by decide))), rfl, rfl, rfl⟩
    rw [hus1_29, (unpack17_pack17 (c.gc 63) (c.gc_canon 63 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_56 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_1
  have hch_2 : RunsTo 176
      { ops := m2v2B2FnOps_71, ip := 498, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 531, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + ((1 + 23) + 0))))))))))))))))))))))))))))))))) = 176 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 18 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 86)) (b2_enc_u8_n 86 86 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 19 (by decide))) (fitsNum_small 86 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[176, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 20 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 432)) (b2_enc_u16_n 176 1 432 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 21 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 22 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 432, _, (by rw [c.hColHi]; decide), fitsNum_small 432 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 18 (by decide)]
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 23 (by decide)))
    have hlsh_30 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) (pack17_packedBound (c.gc 50) (c.gc_canon 50 (by decide)))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 24 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 50) (c.gc_canon 50 (by decide)))) (fitsNum_small 6 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_30.1)
    have hulsh_31 : unpack17 ((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) = EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6)) := by rw [hlsh_30.2, (unpack17_pack17 (c.gc 50) (c.gc_canon 50 (by decide)))]
    apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 25 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 87)) (b2_enc_u8_n 87 87 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 26 (by decide))) (fitsNum_small 87 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[16, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 27 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 528)) (b2_enc_u16_n 16 2 528 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[88]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 28 (by decide))) (by decide) (by decide)
    have hs1A_32 : PackedBound (((PNat) * 2 ^ 6) + PNat) (((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) := sc_packedBound_add hlsh_30.1 (pack17_packedBound (c.gc 54) (c.gc_canon 54 (by decide)))
    have hs1L_33 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_32
    have hus1_34 : unpack17 ((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_33.2, sc_unpack17_add hlsh_30.1 (pack17_packedBound _ (c.gc_canon 54 (by decide))) (by unfold PNat; decide), hulsh_31, unpack17_pack17 _ (c.gc_canon 54 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn1_SLICE_ADD_LSH6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 29 (by decide))) hlk_b2_1 decode_m2v2B2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 528, (pack17 (c.gc 50)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColHi]; decide), fitsNum_small 528 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hlsh_30.1), by rw [b2_colHi_slice c 22 (by decide)]; exact (c.gc_canon 54 (by decide)), by rw [b2_colHi_slice c 22 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_32, by rw [b2_colHi_slice c 22 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_33.1, rfl, rfl⟩
    rw [b2_colHi_slice c 22 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 30 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 87)) (b2_enc_u8_n 87 87 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 31 (by decide))) (fitsNum_small 87 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[248, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 32 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 504)) (b2_enc_u16_n 248 1 504 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[88]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 33 (by decide))) (by decide) (by decide)
    have hs1A_35 : PackedBound (((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) (((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) := sc_packedBound_add hs1L_33.1 (pack17_packedBound (c.gc 53) (c.gc_canon 53 (by decide)))
    have hs1L_36 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) hs1A_35
    have hus1_37 : unpack17 ((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6))) (c.gc 53)) (Int.ofNat (2 ^ 6)) := by rw [hs1L_36.2, sc_unpack17_add hs1L_33.1 (pack17_packedBound _ (c.gc_canon 53 (by decide))) (by unfold PNat; decide), hus1_34, unpack17_pack17 _ (c.gc_canon 53 (by decide))]
    apply rt_invoke cert_m2v2_b2Fn1_SLICE_ADD_LSH6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 34 (by decide))) hlk_b2_1 decode_m2v2B2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, c.colHi, 504, (((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6), _, (by rw [c.hColHi]; decide), fitsNum_small 504 (by decide), (packedBound_fitsNum (by unfold PNat; decide) hs1L_33.1), by rw [b2_colHi_slice c 21 (by decide)]; exact (c.gc_canon 53 (by decide)), by rw [b2_colHi_slice c 21 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1A_35, by rw [b2_colHi_slice c 21 (by decide)]; exact packedBound_fitsNum (by unfold PNat; decide) hs1L_36.1, rfl, rfl⟩
    rw [b2_colHi_slice c 21 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 87)) (b2_enc_u8_n 87 87 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 36 (by decide))) (fitsNum_small 87 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 38 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c12 39 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 480, _, (by rw [c.hColHi]; decide), fitsNum_small 480 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 20 (by decide)]
    have haddp_38 : PackedBound (((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) (((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 52))) := sc_packedBound_add hs1L_36.1 (pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide)))
    have huadd_39 : unpack17 (((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 52))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6))) (c.gc 53)) (Int.ofNat (2 ^ 6))) (c.gc 52) := by rw [sc_unpack17_add hs1L_36.1 (pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide))) (by unfold PNat; decide), hus1_37, (unpack17_pack17 (c.gc 52) (c.gc_canon 52 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 0 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hs1L_36.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_38)
    apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 1 (by decide)))
    have hlsh_40 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 7) (by unfold PNat; decide) haddp_38
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 2 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_38) (fitsNum_small 7 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_40.1)
    have hulsh_41 : unpack17 ((((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 52))) * Int.ofNat (2 ^ 7)) = EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6))) (c.gc 53)) (Int.ofNat (2 ^ 6))) (c.gc 52)) (Int.ofNat (2 ^ 7)) := by rw [hlsh_40.2, huadd_39]
    apply rt_push (.direct 1) (ByteArray.mk #[87]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 3 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 87)) (b2_enc_u8_n 87 87 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 4 (by decide))) (fitsNum_small 87 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[200, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 5 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 456)) (b2_enc_u16_n 200 1 456 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 6 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 7 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 456, _, (by rw [c.hColHi]; decide), fitsNum_small 456 (by decide), rfl, rfl⟩
    rw [b2_colHi_slice c 19 (by decide)]
    have haddp_42 : PackedBound (((((((((PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + PNat) * 2 ^ 6) + (PNat)) * 2 ^ 7) + (PNat)) (((((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 52))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 51))) := sc_packedBound_add hlsh_40.1 (pack17_packedBound (c.gc 51) (c.gc_canon 51 (by decide)))
    have huadd_43 : unpack17 (((((((((pack17 (c.gc 50)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 54)) * Int.ofNat (2 ^ 6)) + pack17 (c.gc 53)) * Int.ofNat (2 ^ 6)) + (pack17 (c.gc 52))) * Int.ofNat (2 ^ 7)) + (pack17 (c.gc 51))) = EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (c.gc 50) (Int.ofNat (2 ^ 6))) (c.gc 54)) (Int.ofNat (2 ^ 6))) (c.gc 53)) (Int.ofNat (2 ^ 6))) (c.gc 52)) (Int.ofNat (2 ^ 7))) (c.gc 51) := by rw [sc_unpack17_add hlsh_40.1 (pack17_packedBound (c.gc 51) (c.gc_canon 51 (by decide))) (by unfold PNat; decide), hulsh_41, (unpack17_pack17 (c.gc 51) (c.gc_canon 51 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 8 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hlsh_40.1) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 51) (c.gc_canon 51 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_42)
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 9 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 10 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) haddp_42, rfl, rfl⟩
    rw [huadd_43]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_57 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_2
  have hch_3 : RunsTo 48
      { ops := m2v2B2FnOps_71, ip := 531, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 549, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (c.gc 56)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 1) + (1 + (1 + (1 + ((1 + 29) + (1 + (1 + (1 + (1 + 0)))))))))))))))))) = 48 by decide)
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 11 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 12 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 13 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 14 (by decide))) (fitsNum_small 21 (by decide)) rfl
    have haddp_44 : PackedBound ((PNat) + (PNat)) ((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) := sc_packedBound_add (pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))) (pack17_packedBound (b2v_45 c) (b2v_45_canon c))
    have huadd_45 : unpack17 ((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) = EF3.add (c.gc 55) (b2v_45 c) := by rw [sc_unpack17_add (pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))) (pack17_packedBound (b2v_45 c) (b2v_45_canon c)) (by unfold PNat; decide), (unpack17_pack17 (c.gc 55) (c.gc_canon 55 (by decide))), (unpack17_pack17 (b2v_45 c) (b2v_45_canon c))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 15 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_45 c) (b2v_45_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_44)
    apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 16 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 17 (by decide))) (fitsNum_small 12 (by decide)) rfl
    have haddp_46 : PackedBound (((PNat) + (PNat)) + (PNat)) (((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) + (pack17 (c.gc 57))) := sc_packedBound_add haddp_44 (pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide)))
    have huadd_47 : unpack17 (((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) + (pack17 (c.gc 57))) = EF3.add (EF3.add (c.gc 55) (b2v_45 c)) (c.gc 57) := by rw [sc_unpack17_add haddp_44 (pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide))) (by unfold PNat; decide), huadd_45, (unpack17_pack17 (c.gc 57) (c.gc_canon 57 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 18 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_44) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_46)
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 19 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[2]) (m2v2_enc_small 2 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn48_P_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 20 (by decide))) hlk_b1_02 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    have haddp_48 : PackedBound ((((PNat) + (PNat)) + (PNat)) + (PNat + 1)) ((((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) + (pack17 (c.gc 57))) + (P_PACKED)) := sc_packedBound_add haddp_46 b2_p_packed_pb
    have huadd_49 : unpack17 ((((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) + (pack17 (c.gc 57))) + (P_PACKED)) = EF3.add (EF3.add (EF3.add (c.gc 55) (b2v_45 c)) (c.gc 57)) (EF3.zero) := by rw [sc_unpack17_add haddp_46 b2_p_packed_pb (by unfold PNat; decide), huadd_47, b2_p_packed_unpack]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 21 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_46) (packedBound_fitsNum (by unfold PNat; decide) b2_p_packed_pb) (packedBound_fitsNum (by unfold PNat; decide) haddp_48)
    apply rt_push (.direct 1) (ByteArray.mk #[23]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 22 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 23)) (b2_enc_u8_n 23 23 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[104]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 23 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn38_CARRY_SCALE_INV2_32 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 24 (by decide))) hlk_b2_38 decode_m2v2B2FnBody_38 ⟨hcfg, htbl, rfl, rfl, rfl, 23, ((PNat) + (PNat)) + (PNat), ((pack17 (c.gc 55)) + (pack17 (b2v_45 c))) + (pack17 (c.gc 57)), b2v_43 c, _, fitsNum_small 23 (by decide), by unfold PNat; decide, haddp_46, (b2v_43_canon c), rfl, rfl, rfl⟩
    rw [huadd_47]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_58 c))) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 25 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 26 (by decide))) (fitsNum_small 13 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[19]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 27 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 19)) (b2_enc_u8_n 19 19 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 28 (by decide))) (fitsNum_small 19 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_3
  have hch_4 : RunsTo 81
      { ops := m2v2B2FnOps_71, ip := 549, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_48 c)) :: encodeScriptNum (pack17 (c.gc 56)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 570, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 1) + (1 + (1 + (1 + ((1 + 29) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 1) + (1 + (1 + (1 + ((1 + 29) + 0))))))))))))))))))))) = 81 by decide)
    have haddp_50 : PackedBound ((PNat) + (PNat)) ((pack17 (c.gc 56)) + (pack17 (b2v_48 c))) := sc_packedBound_add (pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))) (pack17_packedBound (b2v_48 c) (b2v_48_canon c))
    have huadd_51 : unpack17 ((pack17 (c.gc 56)) + (pack17 (b2v_48 c))) = EF3.add (c.gc 56) (b2v_48 c) := by rw [sc_unpack17_add (pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))) (pack17_packedBound (b2v_48 c) (b2v_48_canon c)) (by unfold PNat; decide), (unpack17_pack17 (c.gc 56) (c.gc_canon 56 (by decide))), (unpack17_pack17 (b2v_48 c) (b2v_48_canon c))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 29 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_48 c) (b2v_48_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_50)
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 30 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[2]) (m2v2_enc_small 2 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn48_P_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 31 (by decide))) hlk_b1_02 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    have haddp_52 : PackedBound (((PNat) + (PNat)) + (PNat + 1)) (((pack17 (c.gc 56)) + (pack17 (b2v_48 c))) + (P_PACKED)) := sc_packedBound_add haddp_50 b2_p_packed_pb
    have huadd_53 : unpack17 (((pack17 (c.gc 56)) + (pack17 (b2v_48 c))) + (P_PACKED)) = EF3.add (EF3.add (c.gc 56) (b2v_48 c)) (EF3.zero) := by rw [sc_unpack17_add haddp_50 b2_p_packed_pb (by unfold PNat; decide), huadd_51, b2_p_packed_unpack]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 32 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_50) (packedBound_fitsNum (by unfold PNat; decide) b2_p_packed_pb) (packedBound_fitsNum (by unfold PNat; decide) haddp_52)
    apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 33 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[104]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 34 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn38_CARRY_SCALE_INV2_32 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 35 (by decide))) hlk_b2_38 decode_m2v2B2FnBody_38 ⟨hcfg, htbl, rfl, rfl, rfl, 21, (PNat) + (PNat), (pack17 (c.gc 56)) + (pack17 (b2v_48 c)), b2v_46 c, _, fitsNum_small 21 (by decide), by unfold PNat; decide, haddp_50, (b2v_46_canon c), rfl, rfl, rfl⟩
    rw [huadd_51]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_59 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 36 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 37 (by decide))) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[17]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 38 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 17)) (b2_enc_u8_n 17 17 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c13 39 (by decide))) (fitsNum_small 17 (by decide)) rfl
    have haddp_54 : PackedBound ((PNat) + (PNat)) ((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) := sc_packedBound_add (pack17_packedBound (b2v_43 c) (b2v_43_canon c)) (pack17_packedBound (b2v_51 c) (b2v_51_canon c))
    have huadd_55 : unpack17 ((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) = EF3.add (b2v_43 c) (b2v_51 c) := by rw [sc_unpack17_add (pack17_packedBound (b2v_43 c) (b2v_43_canon c)) (pack17_packedBound (b2v_51 c) (b2v_51_canon c)) (by unfold PNat; decide), (unpack17_pack17 (b2v_43 c) (b2v_43_canon c)), (unpack17_pack17 (b2v_51 c) (b2v_51_canon c))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 0 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_43 c) (b2v_43_canon c))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_51 c) (b2v_51_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_54)
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 1 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 2 (by decide))) (fitsNum_small 13 (by decide)) rfl
    have haddp_56 : PackedBound (((PNat) + (PNat)) + (PNat)) (((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) + (pack17 (c.gc 58))) := sc_packedBound_add haddp_54 (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide)))
    have huadd_57 : unpack17 (((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) + (pack17 (c.gc 58))) = EF3.add (EF3.add (b2v_43 c) (b2v_51 c)) (c.gc 58) := by rw [sc_unpack17_add haddp_54 (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide))) (by unfold PNat; decide), huadd_55, (unpack17_pack17 (c.gc 58) (c.gc_canon 58 (by decide)))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 3 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_54) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) haddp_56)
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 4 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[2]) (m2v2_enc_small 2 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn48_P_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 5 (by decide))) hlk_b1_02 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    have haddp_58 : PackedBound ((((PNat) + (PNat)) + (PNat)) + (PNat + 1)) ((((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) + (pack17 (c.gc 58))) + (P_PACKED)) := sc_packedBound_add haddp_56 b2_p_packed_pb
    have huadd_59 : unpack17 ((((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) + (pack17 (c.gc 58))) + (P_PACKED)) = EF3.add (EF3.add (EF3.add (b2v_43 c) (b2v_51 c)) (c.gc 58)) (EF3.zero) := by rw [sc_unpack17_add haddp_56 b2_p_packed_pb (by unfold PNat; decide), huadd_57, b2_p_packed_unpack]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 6 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_56) (packedBound_fitsNum (by unfold PNat; decide) b2_p_packed_pb) (packedBound_fitsNum (by unfold PNat; decide) haddp_58)
    apply rt_push (.direct 1) (ByteArray.mk #[19]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 19)) (b2_enc_u8_n 19 19 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[104]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 8 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn38_CARRY_SCALE_INV2_32 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 9 (by decide))) hlk_b2_38 decode_m2v2B2FnBody_38 ⟨hcfg, htbl, rfl, rfl, rfl, 19, ((PNat) + (PNat)) + (PNat), ((pack17 (b2v_43 c)) + (pack17 (b2v_51 c))) + (pack17 (c.gc 58)), b2v_49 c, _, fitsNum_small 19 (by decide), by unfold PNat; decide, haddp_56, (b2v_49_canon c), rfl, rfl, rfl⟩
    rw [huadd_57]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_60 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_4
  have hch_5 : RunsTo 70
      { ops := m2v2B2FnOps_71, ip := 570, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 588, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 1) + (1 + (1 + (1 + ((1 + 29) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + 0)))))))))))))))))) = 70 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[22]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 10 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 22)) (b2_enc_u8_n 22 22 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 11 (by decide))) (fitsNum_small 22 (by decide)) rfl
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 12 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 13 (by decide))) (fitsNum_small 5 (by decide)) rfl
    have haddp_60 : PackedBound ((PNat) + (PNat)) ((pack17 (b2v_46 c)) + (pack17 (b2v_56 c))) := sc_packedBound_add (pack17_packedBound (b2v_46 c) (b2v_46_canon c)) (pack17_packedBound (b2v_56 c) (b2v_56_canon c))
    have huadd_61 : unpack17 ((pack17 (b2v_46 c)) + (pack17 (b2v_56 c))) = EF3.add (b2v_46 c) (b2v_56 c) := by rw [sc_unpack17_add (pack17_packedBound (b2v_46 c) (b2v_46_canon c)) (pack17_packedBound (b2v_56 c) (b2v_56_canon c)) (by unfold PNat; decide), (unpack17_pack17 (b2v_46 c) (b2v_46_canon c)), (unpack17_pack17 (b2v_56 c) (b2v_56_canon c))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 14 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_46 c) (b2v_46_canon c))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_56 c) (b2v_56_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_60)
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 15 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[2]) (m2v2_enc_small 2 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn48_P_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 16 (by decide))) hlk_b1_02 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    have haddp_62 : PackedBound (((PNat) + (PNat)) + (PNat + 1)) (((pack17 (b2v_46 c)) + (pack17 (b2v_56 c))) + (P_PACKED)) := sc_packedBound_add haddp_60 b2_p_packed_pb
    have huadd_63 : unpack17 (((pack17 (b2v_46 c)) + (pack17 (b2v_56 c))) + (P_PACKED)) = EF3.add (EF3.add (b2v_46 c) (b2v_56 c)) (EF3.zero) := by rw [sc_unpack17_add haddp_60 b2_p_packed_pb (by unfold PNat; decide), huadd_61, b2_p_packed_unpack]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 17 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_60) (packedBound_fitsNum (by unfold PNat; decide) b2_p_packed_pb) (packedBound_fitsNum (by unfold PNat; decide) haddp_62)
    apply rt_push (.direct 1) (ByteArray.mk #[19]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 18 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 19)) (b2_enc_u8_n 19 19 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[104]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 19 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn38_CARRY_SCALE_INV2_32 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 20 (by decide))) hlk_b2_38 decode_m2v2B2FnBody_38 ⟨hcfg, htbl, rfl, rfl, rfl, 19, (PNat) + (PNat), (pack17 (b2v_46 c)) + (pack17 (b2v_56 c)), b2v_50 c, _, fitsNum_small 19 (by decide), by unfold PNat; decide, haddp_60, (b2v_50_canon c), rfl, rfl, rfl⟩
    rw [huadd_61]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_61 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[92]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 92)) (b2_enc_u8_n 92 92 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 22 (by decide))) (fitsNum_small 92 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[208, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 720)) (b2_enc_u16_n 208 2 720 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 24 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 25 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 720, _, (by rw [c.hColLo]; decide), fitsNum_small 720 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 30 (by decide)]
    apply rt_push (.direct 1) (ByteArray.mk #[93]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 93)) (b2_enc_u8_n 93 93 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 27 (by decide))) (fitsNum_small 93 (by decide)) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_5
  have hch_6 : RunsTo 80
      { ops := m2v2B2FnOps_71, ip := 588, codeSep := cs,
        stack := c.colLo :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 601, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 62)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + (1 + 0))))))))))))) = 80 by decide)
    apply rt_push (.direct 2) (ByteArray.mk #[232, 2]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 28 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 744)) (b2_enc_u16_n 232 2 744 rfl (by decide) (by decide))
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 29 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 30 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colLo, 744, _, (by rw [c.hColLo]; decide), fitsNum_small 744 (by decide), rfl, rfl⟩
    rw [b2_colLo_slice c 31 (by decide)]
    apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 31 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 32 (by decide))) (fitsNum_small 12 (by decide)) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 33 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 34 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[29]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 29)) (b2_enc_u8_n 29 29 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 36 (by decide))) (fitsNum_small 29 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 37 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 38 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (c.gc 30), pack17 (c.gc 62), b2v_44 c, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 30) (c.gc_canon 30 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 62) (c.gc_canon 62 (by decide))), (b2v_44_canon c), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gc 62) (c.gc_canon 62 (by decide))), (unpack17_pack17 (c.gc 30) (c.gc_canon 30 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_62 c))) rfl
    apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c14 39 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 0 (by decide))) (fitsNum_small 13 (by decide)) rfl
    exact b2_rt_refl (by omega)
  exact hch_6

theorem b2Fn71_phaseA4 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 480
      { ops := m2v2B2FnOps_71, ip := 601, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 62)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 761, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_01 := m2v2B2_lk_fn47 htbl
  have hlk_b2_13 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_13
  have hlk_b2_33 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_33
  have hlk_b2_47 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_47
  have hlk_b2_54 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_54
  apply rt_cast_cost (show (97 + (46 + (128 + (92 + (46 + (46 + 25)))))) = 480 by decide)
  have hch_0 : RunsTo 97
      { ops := m2v2B2FnOps_71, ip := 601, codeSep := cs,
        stack := encodeScriptNum (pack17 (c.gc 62)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 626, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))))))))) = 97 by decide)
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 1 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 2 (by decide))) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[27]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 3 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 27)) (b2_enc_u8_n 27 27 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 4 (by decide))) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 5 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 6 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (c.gc 31), pack17 (c.gc 62), b2v_47 c, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 31) (c.gc_canon 31 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 62) (c.gc_canon 62 (by decide))), (b2v_47_canon c), rfl, rfl⟩
    rw [(unpack17_pack17 (c.gc 62) (c.gc_canon 62 (by decide))), (unpack17_pack17 (c.gc 31) (c.gc_canon 31 (by decide)))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_63 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[61]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 61)) (b2_enc_u8_n 61 61 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 8 (by decide))) (fitsNum_small 61 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[103, 230, 9, 106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1779033703)) b2_enc_iv0
    have hmul_0 := b2_packedBound_mul_nat_pos (by decide : 0 < 1779033703) (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 10 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))) (fitsNum_small 1779033703 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_0.1)
    have humul_1 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat 1779033703) = EF3.scale (b2v_6 c) (Int.ofNat 1779033703) := by rw [hmul_0.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[61]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 61)) (b2_enc_u8_n 61 61 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 12 (by decide))) (fitsNum_small 61 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[133, 174, 103, 187, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 13 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 3144134277)) b2_enc_iv1
    have hmul_2 := b2_packedBound_mul_nat_pos (by decide : 0 < 3144134277) (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 14 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))) (fitsNum_small 3144134277 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_2.1)
    have humul_3 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat 3144134277) = EF3.scale (b2v_7 c) (Int.ofNat 3144134277) := by rw [hmul_2.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    have haddp_4 : PackedBound (((PNat) * 1779033703) + ((PNat) * 3144134277)) (((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) := sc_packedBound_add hmul_0.1 hmul_2.1
    have huadd_5 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1779033703)) (EF3.scale (b2v_7 c) (Int.ofNat 3144134277)) := by rw [sc_unpack17_add hmul_0.1 hmul_2.1 (by unfold PNat; decide), humul_1, humul_3]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 15 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hmul_0.1) (packedBound_fitsNum (by unfold PNat; decide) hmul_2.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_4)
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 60)) (b2_enc_u8_n 60 60 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 17 (by decide))) (fitsNum_small 60 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[114, 243, 110, 60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 18 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1013904242)) b2_enc_iv2
    have hmul_6 := b2_packedBound_mul_nat_pos (by decide : 0 < 1013904242) (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 19 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))) (fitsNum_small 1013904242 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_6.1)
    have humul_7 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat 1013904242) = EF3.scale (b2v_8 c) (Int.ofNat 1013904242) := by rw [hmul_6.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    have haddp_8 : PackedBound ((((PNat) * 1779033703) + ((PNat) * 3144134277)) + ((PNat) * 1013904242)) ((((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) + ((pack17 (b2v_8 c)) * Int.ofNat 1013904242)) := sc_packedBound_add haddp_4 hmul_6.1
    have huadd_9 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) + ((pack17 (b2v_8 c)) * Int.ofNat 1013904242)) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1779033703)) (EF3.scale (b2v_7 c) (Int.ofNat 3144134277))) (EF3.scale (b2v_8 c) (Int.ofNat 1013904242)) := by rw [sc_unpack17_add haddp_4 hmul_6.1 (by unfold PNat; decide), huadd_5, humul_7]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 20 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_4) (packedBound_fitsNum (by unfold PNat; decide) hmul_6.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_8)
    apply rt_push (.direct 1) (ByteArray.mk #[59]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 59)) (b2_enc_u8_n 59 59 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 22 (by decide))) (fitsNum_small 59 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[58, 245, 79, 165, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2773480762)) b2_enc_iv3
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 24 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[11]) (m2v2_enc_small 11 (by decide) (by decide))
    have hm33_10 := b2_packedBound_mul_nat_pos (by decide : 0 < 2773480762) (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))
    have ha33_11 : PackedBound (((((PNat) * 1779033703) + ((PNat) * 3144134277)) + ((PNat) * 1013904242)) + (PNat) * 2773480762) (((((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) + ((pack17 (b2v_8 c)) * Int.ofNat 1013904242)) + (pack17 (b2v_9 c)) * Int.ofNat 2773480762) := sc_packedBound_add haddp_8 hm33_10.1
    apply rt_invoke cert_m2v2_b2Fn33_MUL_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 25 (by decide))) hlk_b2_33 decode_m2v2B2FnBody_33 ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat 2773480762, pack17 (b2v_9 c), (((pack17 (b2v_6 c)) * Int.ofNat 1779033703) + ((pack17 (b2v_7 c)) * Int.ofNat 3144134277)) + ((pack17 (b2v_8 c)) * Int.ofNat 1013904242), _, fitsNum_small 2773480762 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), (packedBound_fitsNum (by unfold PNat; decide) haddp_8), packedBound_fitsNum (by unfold PNat; decide) hm33_10.1, sc_packedBound_mono (by unfold PNat; decide) ha33_11, rfl, rfl⟩
    rw [sc_unpack17_add haddp_8 hm33_10.1 (by unfold PNat; decide), huadd_9, hm33_10.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_64 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 46
      { ops := m2v2B2FnOps_71, ip := 626, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 645, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))) = 46 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[62]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 62)) (b2_enc_u8_n 62 62 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 27 (by decide))) (fitsNum_small 62 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[127, 82, 14, 81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 28 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1359893119)) b2_enc_iv4
    have hmul_12 := b2_packedBound_mul_nat_pos (by decide : 0 < 1359893119) (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 29 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))) (fitsNum_small 1359893119 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_12.1)
    have humul_13 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat 1359893119) = EF3.scale (b2v_6 c) (Int.ofNat 1359893119) := by rw [hmul_12.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[62]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 30 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 62)) (b2_enc_u8_n 62 62 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 31 (by decide))) (fitsNum_small 62 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[140, 104, 5, 155, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 32 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2600822924)) b2_enc_iv5
    have hmul_14 := b2_packedBound_mul_nat_pos (by decide : 0 < 2600822924) (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 33 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))) (fitsNum_small 2600822924 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_14.1)
    have humul_15 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat 2600822924) = EF3.scale (b2v_7 c) (Int.ofNat 2600822924) := by rw [hmul_14.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    have haddp_16 : PackedBound (((PNat) * 1359893119) + ((PNat) * 2600822924)) (((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) := sc_packedBound_add hmul_12.1 hmul_14.1
    have huadd_17 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1359893119)) (EF3.scale (b2v_7 c) (Int.ofNat 2600822924)) := by rw [sc_unpack17_add hmul_12.1 hmul_14.1 (by unfold PNat; decide), humul_13, humul_15]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 34 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hmul_12.1) (packedBound_fitsNum (by unfold PNat; decide) hmul_14.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_16)
    apply rt_push (.direct 1) (ByteArray.mk #[61]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 61)) (b2_enc_u8_n 61 61 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 36 (by decide))) (fitsNum_small 61 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[171, 217, 131, 31]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 528734635)) b2_enc_iv6
    have hmul_18 := b2_packedBound_mul_nat_pos (by decide : 0 < 528734635) (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 38 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))) (fitsNum_small 528734635 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_18.1)
    have humul_19 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat 528734635) = EF3.scale (b2v_8 c) (Int.ofNat 528734635) := by rw [hmul_18.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    have haddp_20 : PackedBound ((((PNat) * 1359893119) + ((PNat) * 2600822924)) + ((PNat) * 528734635)) ((((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) + ((pack17 (b2v_8 c)) * Int.ofNat 528734635)) := sc_packedBound_add haddp_16 hmul_18.1
    have huadd_21 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) + ((pack17 (b2v_8 c)) * Int.ofNat 528734635)) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 1359893119)) (EF3.scale (b2v_7 c) (Int.ofNat 2600822924))) (EF3.scale (b2v_8 c) (Int.ofNat 528734635)) := by rw [sc_unpack17_add haddp_16 hmul_18.1 (by unfold PNat; decide), huadd_17, humul_19]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c15 39 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_16) (packedBound_fitsNum (by unfold PNat; decide) hmul_18.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_20)
    apply rt_push (.direct 1) (ByteArray.mk #[60]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 0 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 60)) (b2_enc_u8_n 60 60 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 1 (by decide))) (fitsNum_small 60 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[25, 205, 224, 91]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 2 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1541459225)) b2_enc_iv7
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 3 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[11]) (m2v2_enc_small 11 (by decide) (by decide))
    have hm33_22 := b2_packedBound_mul_nat_pos (by decide : 0 < 1541459225) (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))
    have ha33_23 : PackedBound (((((PNat) * 1359893119) + ((PNat) * 2600822924)) + ((PNat) * 528734635)) + (PNat) * 1541459225) (((((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) + ((pack17 (b2v_8 c)) * Int.ofNat 528734635)) + (pack17 (b2v_9 c)) * Int.ofNat 1541459225) := sc_packedBound_add haddp_20 hm33_22.1
    apply rt_invoke cert_m2v2_b2Fn33_MUL_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 4 (by decide))) hlk_b2_33 decode_m2v2B2FnBody_33 ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat 1541459225, pack17 (b2v_9 c), (((pack17 (b2v_6 c)) * Int.ofNat 1359893119) + ((pack17 (b2v_7 c)) * Int.ofNat 2600822924)) + ((pack17 (b2v_8 c)) * Int.ofNat 528734635), _, fitsNum_small 1541459225 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), (packedBound_fitsNum (by unfold PNat; decide) haddp_20), packedBound_fitsNum (by unfold PNat; decide) hm33_22.1, sc_packedBound_mono (by unfold PNat; decide) ha33_23, rfl, rfl⟩
    rw [sc_unpack17_add haddp_20 hm33_22.1 (by unfold PNat; decide), huadd_21, hm33_22.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_65 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_1
  have hch_2 : RunsTo 128
      { ops := m2v2B2FnOps_71, ip := 645, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 687, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + ((1 + 23) + 0)))))))))))))))))))))))))))))))))))))))))) = 128 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[61]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 5 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 61)) (b2_enc_u8_n 61 61 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 6 (by decide))) (fitsNum_small 61 (by decide)) rfl
    apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 7 (by decide)))
    have hlsh_24 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))
    apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 8 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))) (fitsNum_small 6 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_24.1)
    have hulsh_25 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat (2 ^ 6)) = EF3.scale (b2v_8 c) (Int.ofNat (2 ^ 6)) := by rw [hlsh_24.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[61]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 61)) (b2_enc_u8_n 61 61 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 10 (by decide))) (fitsNum_small 61 (by decide)) rfl
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 11 (by decide)))
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 12 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[11]) (m2v2_enc_small 11 (by decide) (by decide))
    have hm33_26 := b2_packedBound_mul_nat_pos (by decide : 0 < 11) (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))
    have ha33_27 : PackedBound (((PNat) * 2 ^ 6) + (PNat) * 11) (((pack17 (b2v_8 c)) * Int.ofNat (2 ^ 6)) + (pack17 (b2v_9 c)) * Int.ofNat 11) := sc_packedBound_add hlsh_24.1 hm33_26.1
    apply rt_invoke cert_m2v2_b2Fn33_MUL_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 13 (by decide))) hlk_b2_33 decode_m2v2B2FnBody_33 ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat 11, pack17 (b2v_9 c), (pack17 (b2v_8 c)) * Int.ofNat (2 ^ 6), _, fitsNum_small 11 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), (packedBound_fitsNum (by unfold PNat; decide) hlsh_24.1), packedBound_fitsNum (by unfold PNat; decide) hm33_26.1, sc_packedBound_mono (by unfold PNat; decide) ha33_27, rfl, rfl⟩
    rw [sc_unpack17_add hlsh_24.1 hm33_26.1 (by unfold PNat; decide), hulsh_25, hm33_26.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_66 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 15 (by decide))) (fitsNum_small 64 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 106)) (b2_enc_u8_n 106 106 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 17 (by decide))) (fitsNum_small 106 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 18 (by decide))) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 19 (by decide))) (by decide) (by decide)
    have h47_28 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c)) c.nfBytes 0
    have hu47_29 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) = EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) := by rw [h47_28.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 20 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 0, pack17 (b2v_6 c), _, by rw [c.hNf]; decide, fitsNum_small 0 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_28.1, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 22 (by decide))) (fitsNum_small 64 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[107]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 107)) (b2_enc_u8_n 107 107 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 24 (by decide))) (fitsNum_small 107 (by decide)) rfl
    apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 25 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 26 (by decide))) (by decide) (by decide)
    have h47_30 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c)) c.nfBytes 8
    have hu47_31 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8)) = EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 8)) := by rw [h47_30.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 27 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 8, pack17 (b2v_7 c), _, by rw [c.hNf]; decide, fitsNum_small 8 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_30.1, rfl, rfl⟩
    have haddp_32 : PackedBound (((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) (((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) := sc_packedBound_add h47_28.1 h47_30.1
    have huadd_33 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 0))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) := by rw [sc_unpack17_add h47_28.1 h47_30.1 (by unfold PNat; decide), hu47_29, hu47_31]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 28 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) h47_28.1) (packedBound_fitsNum (by unfold PNat; decide) h47_30.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_32)
    apply rt_push (.direct 1) (ByteArray.mk #[63]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 29 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 63)) (b2_enc_u8_n 63 63 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 30 (by decide))) (fitsNum_small 63 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[107]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 31 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 107)) (b2_enc_u8_n 107 107 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 32 (by decide))) (fitsNum_small 107 (by decide)) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 33 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 34 (by decide))) (by decide) (by decide)
    have h47_34 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c)) c.nfBytes 16
    have hu47_35 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 16)) = EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 16)) := by rw [h47_34.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 35 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 16, pack17 (b2v_8 c), _, by rw [c.hNf]; decide, fitsNum_small 16 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_34.1, rfl, rfl⟩
    have haddp_36 : PackedBound ((((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) ((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 16))) := sc_packedBound_add haddp_32 h47_34.1
    have huadd_37 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 16))) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 0))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 8)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 16))) := by rw [sc_unpack17_add haddp_32 h47_34.1 (by unfold PNat; decide), huadd_33, hu47_35]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 36 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_32) (packedBound_fitsNum (by unfold PNat; decide) h47_34.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_36)
    apply rt_push (.direct 1) (ByteArray.mk #[62]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 62)) (b2_enc_u8_n 62 62 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 38 (by decide))) (fitsNum_small 62 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[107]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c16 39 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 107)) (b2_enc_u8_n 107 107 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 0 (by decide))) (fitsNum_small 107 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 1 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 2 (by decide))) (by decide) (by decide)
    have h47_38 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c)) c.nfBytes 24
    have hu47_39 : unpack17 ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 24)) = EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 24)) := by rw [h47_38.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 3 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 24, pack17 (b2v_9 c), _, by rw [c.hNf]; decide, fitsNum_small 24 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_38.1, rfl, rfl⟩
    have haddp_40 : PackedBound (((((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) (((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 16))) + ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 24))) := sc_packedBound_add haddp_36 h47_38.1
    have huadd_41 : unpack17 (((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 0)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 8))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 16))) + ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 24))) = EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 0))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 8)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 16)))) (EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 24))) := by rw [sc_unpack17_add haddp_36 h47_38.1 (by unfold PNat; decide), huadd_37, hu47_39]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 4 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_36) (packedBound_fitsNum (by unfold PNat; decide) h47_38.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_40)
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 5 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 6 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) haddp_40, rfl, rfl⟩
    rw [huadd_41]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_67 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_2
  have hch_3 : RunsTo 92
      { ops := m2v2B2FnOps_71, ip := 687, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 720, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 9) + (1 + (1 + ((1 + 23) + 0))))))))))))))))))))))))))))))))) = 92 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 65)) (b2_enc_u8_n 65 65 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 8 (by decide))) (fitsNum_small 65 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[107]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 107)) (b2_enc_u8_n 107 107 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 10 (by decide))) (fitsNum_small 107 (by decide)) rfl
    apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 11 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 12 (by decide))) (by decide) (by decide)
    have h47_42 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c)) c.nfBytes 4
    have hu47_43 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) = EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) := by rw [h47_42.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 13 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 4, pack17 (b2v_6 c), _, by rw [c.hNf]; decide, fitsNum_small 4 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_42.1, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 65)) (b2_enc_u8_n 65 65 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 15 (by decide))) (fitsNum_small 65 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[108]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 108)) (b2_enc_u8_n 108 108 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 17 (by decide))) (fitsNum_small 108 (by decide)) rfl
    apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 18 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 19 (by decide))) (by decide) (by decide)
    have h47_44 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c)) c.nfBytes 12
    have hu47_45 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12)) = EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 12)) := by rw [h47_44.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 20 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 12, pack17 (b2v_7 c), _, by rw [c.hNf]; decide, fitsNum_small 12 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_44.1, rfl, rfl⟩
    have haddp_46 : PackedBound (((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) (((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) := sc_packedBound_add h47_42.1 h47_44.1
    have huadd_47 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 4))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) := by rw [sc_unpack17_add h47_42.1 h47_44.1 (by unfold PNat; decide), hu47_43, hu47_45]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 21 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) h47_42.1) (packedBound_fitsNum (by unfold PNat; decide) h47_44.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_46)
    apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 22 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 23 (by decide))) (fitsNum_small 64 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[108]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 24 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 108)) (b2_enc_u8_n 108 108 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 25 (by decide))) (fitsNum_small 108 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[20]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 26 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 20)) (b2_enc_u8_n 20 20 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 27 (by decide))) (by decide) (by decide)
    have h47_48 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c)) c.nfBytes 20
    have hu47_49 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 20)) = EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 20)) := by rw [h47_48.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 28 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 20, pack17 (b2v_8 c), _, by rw [c.hNf]; decide, fitsNum_small 20 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_48.1, rfl, rfl⟩
    have haddp_50 : PackedBound ((((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) ((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 20))) := sc_packedBound_add haddp_46 h47_48.1
    have huadd_51 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 20))) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 4))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 12)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 20))) := by rw [sc_unpack17_add haddp_46 h47_48.1 (by unfold PNat; decide), huadd_47, hu47_49]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 29 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_46) (packedBound_fitsNum (by unfold PNat; decide) h47_48.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_50)
    apply rt_push (.direct 1) (ByteArray.mk #[63]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 30 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 63)) (b2_enc_u8_n 63 63 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 31 (by decide))) (fitsNum_small 63 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[108]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 32 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 108)) (b2_enc_u8_n 108 108 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 33 (by decide))) (fitsNum_small 108 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[28]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 34 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 28)) (b2_enc_u8_n 28 28 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[75]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 35 (by decide))) (by decide) (by decide)
    have h47_52 := b2_packedBound_mul_u32 (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c)) c.nfBytes 28
    have hu47_53 : unpack17 ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 28)) = EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 28)) := by rw [h47_52.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply rt_invoke cert_m2v2_b2Fn47_READ_U32_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 36 (by decide))) hlk_b2_47 decode_m2v2B2FnBody_47 ⟨hcfg, rfl, rfl, rfl, c.nfBytes, 28, pack17 (b2v_9 c), _, by rw [c.hNf]; decide, fitsNum_small 28 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), packedBound_fitsNum (by unfold PNat; decide) h47_52.1, rfl, rfl⟩
    have haddp_54 : PackedBound (((((PNat) * 2 ^ 32) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) + ((PNat) * 2 ^ 32)) (((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 20))) + ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 28))) := sc_packedBound_add haddp_50 h47_52.1
    have huadd_55 : unpack17 (((((pack17 (b2v_6 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 4)) + ((pack17 (b2v_7 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 12))) + ((pack17 (b2v_8 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 20))) + ((pack17 (b2v_9 c)) * Int.ofNat (m2v2ReadU32LE c.nfBytes 28))) = EF3.add (EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 4))) (EF3.scale (b2v_7 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 12)))) (EF3.scale (b2v_8 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 20)))) (EF3.scale (b2v_9 c) (Int.ofNat (m2v2ReadU32LE c.nfBytes 28))) := by rw [sc_unpack17_add haddp_50 h47_52.1 (by unfold PNat; decide), huadd_51, hu47_53]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 37 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_50) (packedBound_fitsNum (by unfold PNat; decide) h47_52.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_54)
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 38 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c17 39 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) haddp_54, rfl, rfl⟩
    rw [huadd_55]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_68 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_3
  have hch_4 : RunsTo 46
      { ops := m2v2B2FnOps_71, ip := 720, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 739, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_69 c)) :: encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))) = 46 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 0 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 66)) (b2_enc_u8_n 66 66 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 1 (by decide))) (fitsNum_small 66 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[53, 6, 132, 36]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 2 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 612632117)) b2_enc_rt0
    have hmul_56 := b2_packedBound_mul_nat_pos (by decide : 0 < 612632117) (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 3 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))) (fitsNum_small 612632117 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_56.1)
    have humul_57 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat 612632117) = EF3.scale (b2v_6 c) (Int.ofNat 612632117) := by rw [hmul_56.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 4 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 66)) (b2_enc_u8_n 66 66 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 5 (by decide))) (fitsNum_small 66 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[162, 34, 153, 112]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 6 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1889084066)) b2_enc_rt1
    have hmul_58 := b2_packedBound_mul_nat_pos (by decide : 0 < 1889084066) (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 7 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))) (fitsNum_small 1889084066 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_58.1)
    have humul_59 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat 1889084066) = EF3.scale (b2v_7 c) (Int.ofNat 1889084066) := by rw [hmul_58.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    have haddp_60 : PackedBound (((PNat) * 612632117) + ((PNat) * 1889084066)) (((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) := sc_packedBound_add hmul_56.1 hmul_58.1
    have huadd_61 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 612632117)) (EF3.scale (b2v_7 c) (Int.ofNat 1889084066)) := by rw [sc_unpack17_add hmul_56.1 hmul_58.1 (by unfold PNat; decide), humul_57, humul_59]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 8 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hmul_56.1) (packedBound_fitsNum (by unfold PNat; decide) hmul_58.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_60)
    apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 9 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 65)) (b2_enc_u8_n 65 65 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 10 (by decide))) (fitsNum_small 65 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[35, 22, 130, 81]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 11 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 1367479843)) b2_enc_rt2
    have hmul_62 := b2_packedBound_mul_nat_pos (by decide : 0 < 1367479843) (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 12 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))) (fitsNum_small 1367479843 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_62.1)
    have humul_63 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat 1367479843) = EF3.scale (b2v_8 c) (Int.ofNat 1367479843) := by rw [hmul_62.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    have haddp_64 : PackedBound ((((PNat) * 612632117) + ((PNat) * 1889084066)) + ((PNat) * 1367479843)) ((((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) + ((pack17 (b2v_8 c)) * Int.ofNat 1367479843)) := sc_packedBound_add haddp_60 hmul_62.1
    have huadd_65 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) + ((pack17 (b2v_8 c)) * Int.ofNat 1367479843)) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 612632117)) (EF3.scale (b2v_7 c) (Int.ofNat 1889084066))) (EF3.scale (b2v_8 c) (Int.ofNat 1367479843)) := by rw [sc_unpack17_add haddp_60 hmul_62.1 (by unfold PNat; decide), huadd_61, humul_63]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 13 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_60) (packedBound_fitsNum (by unfold PNat; decide) hmul_62.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_64)
    apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 14 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 15 (by decide))) (fitsNum_small 64 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[205, 66, 250, 135, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 16 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2281325261)) b2_enc_rt3
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 17 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[11]) (m2v2_enc_small 11 (by decide) (by decide))
    have hm33_66 := b2_packedBound_mul_nat_pos (by decide : 0 < 2281325261) (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))
    have ha33_67 : PackedBound (((((PNat) * 612632117) + ((PNat) * 1889084066)) + ((PNat) * 1367479843)) + (PNat) * 2281325261) (((((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) + ((pack17 (b2v_8 c)) * Int.ofNat 1367479843)) + (pack17 (b2v_9 c)) * Int.ofNat 2281325261) := sc_packedBound_add haddp_64 hm33_66.1
    apply rt_invoke cert_m2v2_b2Fn33_MUL_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 18 (by decide))) hlk_b2_33 decode_m2v2B2FnBody_33 ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat 2281325261, pack17 (b2v_9 c), (((pack17 (b2v_6 c)) * Int.ofNat 612632117) + ((pack17 (b2v_7 c)) * Int.ofNat 1889084066)) + ((pack17 (b2v_8 c)) * Int.ofNat 1367479843), _, fitsNum_small 2281325261 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), (packedBound_fitsNum (by unfold PNat; decide) haddp_64), packedBound_fitsNum (by unfold PNat; decide) hm33_66.1, sc_packedBound_mono (by unfold PNat; decide) ha33_67, rfl, rfl⟩
    rw [sc_unpack17_add haddp_64 hm33_66.1 (by unfold PNat; decide), huadd_65, hm33_66.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_69 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_4
  have hch_5 : RunsTo 46
      { ops := m2v2B2FnOps_71, ip := 739, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_69 c)) :: encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 758, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_70 c)) :: encodeScriptNum (pack17 (b2v_69 c)) :: encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + 0))))))))))))))))))) = 46 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 19 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 67)) (b2_enc_u8_n 67 67 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 20 (by decide))) (fitsNum_small 67 (by decide)) rfl
    apply rt_push (.direct 4) (ByteArray.mk #[34, 216, 243, 126]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 21 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2129909794)) b2_enc_rt4
    have hmul_68 := b2_packedBound_mul_nat_pos (by decide : 0 < 2129909794) (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 22 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_6 c) (b2v_6_canon c))) (fitsNum_small 2129909794 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_68.1)
    have humul_69 : unpack17 ((pack17 (b2v_6 c)) * Int.ofNat 2129909794) = EF3.scale (b2v_6 c) (Int.ofNat 2129909794) := by rw [hmul_68.2, (unpack17_pack17 (b2v_6 c) (b2v_6_canon c))]
    apply rt_push (.direct 1) (ByteArray.mk #[67]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 23 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 67)) (b2_enc_u8_n 67 67 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 24 (by decide))) (fitsNum_small 67 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[168, 64, 81, 148, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 25 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2488352936)) b2_enc_rt5
    have hmul_70 := b2_packedBound_mul_nat_pos (by decide : 0 < 2488352936) (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 26 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_7 c) (b2v_7_canon c))) (fitsNum_small 2488352936 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_70.1)
    have humul_71 : unpack17 ((pack17 (b2v_7 c)) * Int.ofNat 2488352936) = EF3.scale (b2v_7 c) (Int.ofNat 2488352936) := by rw [hmul_70.2, (unpack17_pack17 (b2v_7 c) (b2v_7_canon c))]
    have haddp_72 : PackedBound (((PNat) * 2129909794) + ((PNat) * 2488352936)) (((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) := sc_packedBound_add hmul_68.1 hmul_70.1
    have huadd_73 : unpack17 (((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) = EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 2129909794)) (EF3.scale (b2v_7 c) (Int.ofNat 2488352936)) := by rw [sc_unpack17_add hmul_68.1 hmul_70.1 (by unfold PNat; decide), humul_69, humul_71]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 27 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hmul_68.1) (packedBound_fitsNum (by unfold PNat; decide) hmul_70.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_72)
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 28 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 66)) (b2_enc_u8_n 66 66 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 29 (by decide))) (fitsNum_small 66 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[99, 102, 181, 167, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 30 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2813683299)) b2_enc_rt6
    have hmul_74 := b2_packedBound_mul_nat_pos (by decide : 0 < 2813683299) (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))
    apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 31 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_8 c) (b2v_8_canon c))) (fitsNum_small 2813683299 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) hmul_74.1)
    have humul_75 : unpack17 ((pack17 (b2v_8 c)) * Int.ofNat 2813683299) = EF3.scale (b2v_8 c) (Int.ofNat 2813683299) := by rw [hmul_74.2, (unpack17_pack17 (b2v_8 c) (b2v_8_canon c))]
    have haddp_76 : PackedBound ((((PNat) * 2129909794) + ((PNat) * 2488352936)) + ((PNat) * 2813683299)) ((((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) + ((pack17 (b2v_8 c)) * Int.ofNat 2813683299)) := sc_packedBound_add haddp_72 hmul_74.1
    have huadd_77 : unpack17 ((((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) + ((pack17 (b2v_8 c)) * Int.ofNat 2813683299)) = EF3.add (EF3.add (EF3.scale (b2v_6 c) (Int.ofNat 2129909794)) (EF3.scale (b2v_7 c) (Int.ofNat 2488352936))) (EF3.scale (b2v_8 c) (Int.ofNat 2813683299)) := by rw [sc_unpack17_add haddp_72 hmul_74.1 (by unfold PNat; decide), huadd_73, humul_75]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 32 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) haddp_72) (packedBound_fitsNum (by unfold PNat; decide) hmul_74.1) (packedBound_fitsNum (by unfold PNat; decide) haddp_76)
    apply rt_push (.direct 1) (ByteArray.mk #[65]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 33 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 65)) (b2_enc_u8_n 65 65 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 34 (by decide))) (fitsNum_small 65 (by decide)) rfl
    apply rt_push (.direct 5) (ByteArray.mk #[166, 255, 41, 171, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 35 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 2871656358)) b2_enc_rt7
    apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 36 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[11]) (m2v2_enc_small 11 (by decide) (by decide))
    have hm33_78 := b2_packedBound_mul_nat_pos (by decide : 0 < 2871656358) (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))
    have ha33_79 : PackedBound (((((PNat) * 2129909794) + ((PNat) * 2488352936)) + ((PNat) * 2813683299)) + (PNat) * 2871656358) (((((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) + ((pack17 (b2v_8 c)) * Int.ofNat 2813683299)) + (pack17 (b2v_9 c)) * Int.ofNat 2871656358) := sc_packedBound_add haddp_76 hm33_78.1
    apply rt_invoke cert_m2v2_b2Fn33_MUL_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 37 (by decide))) hlk_b2_33 decode_m2v2B2FnBody_33 ⟨hcfg, htbl, rfl, rfl, rfl, Int.ofNat 2871656358, pack17 (b2v_9 c), (((pack17 (b2v_6 c)) * Int.ofNat 2129909794) + ((pack17 (b2v_7 c)) * Int.ofNat 2488352936)) + ((pack17 (b2v_8 c)) * Int.ofNat 2813683299), _, fitsNum_small 2871656358 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_9 c) (b2v_9_canon c))), (packedBound_fitsNum (by unfold PNat; decide) haddp_76), packedBound_fitsNum (by unfold PNat; decide) hm33_78.1, sc_packedBound_mono (by unfold PNat; decide) ha33_79, rfl, rfl⟩
    rw [sc_unpack17_add haddp_76 hm33_78.1 (by unfold PNat; decide), huadd_77, hm33_78.2, (unpack17_pack17 (b2v_9 c) (b2v_9_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_70 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_5
  have hch_6 : RunsTo 25
      { ops := m2v2B2FnOps_71, ip := 758, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_70 c)) :: encodeScriptNum (pack17 (b2v_69 c)) :: encodeScriptNum (pack17 (b2v_68 c)) :: encodeScriptNum (pack17 (b2v_67 c)) :: encodeScriptNum (pack17 (b2v_66 c)) :: encodeScriptNum (pack17 (b2v_65 c)) :: encodeScriptNum (pack17 (b2v_64 c)) :: encodeScriptNum (pack17 (b2v_63 c)) :: encodeScriptNum (pack17 (b2v_62 c)) :: encodeScriptNum (pack17 (c.gc 31)) :: encodeScriptNum (pack17 (c.gc 30)) :: encodeScriptNum (pack17 (b2v_61 c)) :: encodeScriptNum (pack17 (b2v_60 c)) :: encodeScriptNum (pack17 (b2v_59 c)) :: encodeScriptNum (pack17 (b2v_58 c)) :: encodeScriptNum (pack17 (b2v_57 c)) :: encodeScriptNum (pack17 (b2v_56 c)) :: encodeScriptNum (pack17 (b2v_55 c)) :: encodeScriptNum (pack17 (b2v_54 c)) :: encodeScriptNum (pack17 (b2v_52 c)) :: encodeScriptNum (pack17 (c.gc 63)) :: encodeScriptNum (pack17 (c.gc 62)) :: b2St_90 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 761, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + ((1 + 22) + 0))) = 25 by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[108]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 38 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 108)) (b2_enc_u8_n 108 108 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[103]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c18 39 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_b2Fn54_PICK_UNPACK24 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 0 (by decide))) hlk_b2_54 decode_m2v2B2FnBody_54 ⟨hcfg, htbl, rfl, rfl, rfl, 108, c.alphaAirB, _, fitsNum_small 108 (by decide), rfl, c.hAlp, rfl, rfl⟩
    exact b2_rt_refl (by omega)
  exact hch_6

theorem b2Fn71_phaseA5 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 1209
      { ops := m2v2B2FnOps_71, ip := 761, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 901, codeSep := cs,
        stack := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_01 := m2v2B2_lk_fn47 htbl
  have hlk_b1_03 := m2v2B2_lk_fn49 htbl
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_10 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_10
  have hlk_b2_19 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_19
  have hlk_b2_45 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_45
  have hlk_b2_55 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_55
  have hlk_b2_60 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_60
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 7) + (1 + ((1 + 11) + (1 + ((1 + 23) + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 7) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + ((1 + 26) + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + ((1 + 7) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + ((1 + 7) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1209 by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 1 (by decide))) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[41]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 41)) (b2_enc_u8_n 41 41 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 3 (by decide))) (fitsNum_small 41 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[36]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 36)) (b2_enc_u8_n 36 36 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 5 (by decide))) (fitsNum_small 36 (by decide)) rfl
  apply rt_smallInt 4 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 6 (by decide)))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 7 (by decide))) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 8 (by decide))) (by decide) (by decide)
  have h60_0 := b2_packedBound_sub_p (by unfold PNat; decide) (pack17_packedBound (b2v_47 c) (b2v_47_canon c)) (pack17_packedBound (b2v_70 c) (b2v_70_canon c))
  have hu60_1 : unpack17 ((pack17 (b2v_47 c)) + P_PACKED - (pack17 (b2v_70 c))) = EF3.sub (b2v_47 c) (b2v_70 c) := by rw [h60_0.2, (unpack17_pack17 (b2v_47 c) (b2v_47_canon c)), (unpack17_pack17 (b2v_70 c) (b2v_70_canon c))]
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 9 (by decide))) hlk_b2_60 decode_m2v2B2FnBody_60 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (b2v_47 c), pack17 (b2v_70 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_47 c) (b2v_47_canon c)), (pack17_packedBound (b2v_70 c) (b2v_70_canon c)), rfl, rfl⟩
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 10 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  have hmuPb_2 : PackedBound (15 * (1 * 3) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_41 c)) ((pack17 (b2v_47 c)) + P_PACKED - (pack17 (b2v_70 c)))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_41 c) (b2v_41_canon c)) (sc_packedBound_mono (by unfold PNat; decide) h60_0.1)
  have hmuU_3 : unpack17 (m2v2MulUnredPk (pack17 (b2v_41 c)) ((pack17 (b2v_47 c)) + P_PACKED - (pack17 (b2v_70 c)))) = EF3.mul (b2v_41 c) (EF3.sub (b2v_47 c) (b2v_70 c)) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 3) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_41 c) (b2v_41_canon c)) (sc_packedBound_mono (by unfold PNat; decide) h60_0.1), (unpack17_pack17 (b2v_41 c) (b2v_41_canon c)), hu60_1]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 11 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 3, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_41 c) (b2v_41_canon c)), (sc_packedBound_mono (by unfold PNat; decide) h60_0.1), rfl, rfl⟩
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 12 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[1]) (m2v2_enc_small 1 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 13 (by decide))) hlk_b1_01 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, _, _, sc_packedBound_mono (by unfold PNat; decide) hmuPb_2, rfl, rfl⟩
  rw [hmuU_3]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_71 c))) rfl
  apply rt_nip hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 14 (by decide)))
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 15 (by decide)))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 16 (by decide))) (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 17 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[3]) (m2v2_enc_small 3 (by decide) (by decide))
  have hmuPb_4 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_71 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_71 c) (b2v_71_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have hmuU_5 : unpack17 (m2v2MulUnredPk (pack17 (b2v_71 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_71 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_71 c) (b2v_71_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), (unpack17_pack17 (b2v_71 c) (b2v_71_canon c)), (unpack17_pack17 (c.alphaAir) c.alphaAir_canon)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 18 (by decide))) hlk_b1_03 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_71 c) (b2v_71_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[41]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 41)) (b2_enc_u8_n 41 41 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 20 (by decide))) (fitsNum_small 41 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[39]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 39)) (b2_enc_u8_n 39 39 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 22 (by decide))) (fitsNum_small 39 (by decide)) rfl
  apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 23 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 24 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_6 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_72 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_72 c) (b2v_72_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_7 : unpack17 (m2v2MulUnredPk (pack17 (b2v_72 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_72 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_72 c) (b2v_72_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_72_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 25 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 5, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_44 c), pack17 (b2v_41 c), m2v2MulUnredPk (pack17 (b2v_71 c)) (pack17 (c.alphaAir)), b2v_69 c, c.alphaAir, _, fitsNum_small 5 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_44 c) (b2v_44_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_41 c) (b2v_41_canon c)), hmuPb_4, (b2v_69_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [hmuU_5, (unpack17_pack17 (b2v_41 c) (b2v_41_canon c)), (unpack17_pack17 (b2v_44 c) (b2v_44_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_72 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 27 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[36]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 36)) (b2_enc_u8_n 36 36 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 29 (by decide))) (fitsNum_small 36 (by decide)) rfl
  apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 30 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 31 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_8 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_73 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_73 c) (b2v_73_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_9 : unpack17 (m2v2MulUnredPk (pack17 (b2v_73 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_73 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_73 c) (b2v_73_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_73_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 32 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 6, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_47 c), pack17 (b2v_40 c), m2v2MulUnredPk (pack17 (b2v_72 c)) (pack17 (c.alphaAir)), b2v_68 c, c.alphaAir, _, fitsNum_small 6 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_47 c) (b2v_47_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_40 c) (b2v_40_canon c)), h45Pb_6, (b2v_68_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_7, (unpack17_pack17 (b2v_40 c) (b2v_40_canon c)), (unpack17_pack17 (b2v_47 c) (b2v_47_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_73 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 34 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[39]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 39)) (b2_enc_u8_n 39 39 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 36 (by decide))) (fitsNum_small 39 (by decide)) rfl
  apply rt_smallInt 7 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 37 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 38 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_10 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_74 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_74 c) (b2v_74_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_11 : unpack17 (m2v2MulUnredPk (pack17 (b2v_74 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_74 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_74 c) (b2v_74_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_74_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c19 39 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 7, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_44 c), pack17 (b2v_40 c), m2v2MulUnredPk (pack17 (b2v_73 c)) (pack17 (c.alphaAir)), b2v_67 c, c.alphaAir, _, fitsNum_small 7 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_44 c) (b2v_44_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_40 c) (b2v_40_canon c)), h45Pb_8, (b2v_67_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_9, (unpack17_pack17 (b2v_40 c) (b2v_40_canon c)), (unpack17_pack17 (b2v_44 c) (b2v_44_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_74 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[43]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 0 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 43)) (b2_enc_u8_n 43 43 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 1 (by decide))) (fitsNum_small 43 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 3 (by decide))) (fitsNum_small 105 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 5 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 6 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 480, _, (by rw [c.hColHi]; decide), fitsNum_small 480 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 20 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 7 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 106)) (b2_enc_u8_n 106 106 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 8 (by decide))) (fitsNum_small 106 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 9 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 10 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 11 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 240, _, (by rw [c.hColHi]; decide), fitsNum_small 240 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 10 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 12 (by decide))) (by decide) (by decide)
  have h60_12 := b2_packedBound_sub_p (by unfold PNat; decide) (pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide))) (pack17_packedBound (c.gc 42) (c.gc_canon 42 (by decide)))
  have hu60_13 : unpack17 ((pack17 (c.gc 52)) + P_PACKED - (pack17 (c.gc 42))) = EF3.sub (c.gc 52) (c.gc 42) := by rw [h60_12.2, (unpack17_pack17 (c.gc 52) (c.gc_canon 52 (by decide))), (unpack17_pack17 (c.gc 42) (c.gc_canon 42 (by decide)))]
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 13 (by decide))) hlk_b2_60 decode_m2v2B2FnBody_60 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (c.gc 52), pack17 (c.gc 42), _, by unfold PNat; decide, (pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide))), (pack17_packedBound (c.gc 42) (c.gc_canon 42 (by decide))), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 14 (by decide))) (by decide) (by decide)
  have h55Pb_14 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_75 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_75 c) (b2v_75_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h55U_15 : unpack17 (m2v2MulUnredPk (pack17 (b2v_75 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_75 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_75 c) (b2v_75_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_75_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 15 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 3, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_39 c), (pack17 (c.gc 52)) + P_PACKED - (pack17 (c.gc 42)), m2v2MulUnredPk (pack17 (b2v_74 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_39 c) (b2v_39_canon c)), (sc_packedBound_mono (by unfold PNat; decide) h60_12.1), h45Pb_10, c.alphaAir_canon, rfl, rfl⟩
  rw [h45U_11, (unpack17_pack17 (b2v_39 c) (b2v_39_canon c)), hu60_13]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_75 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[43]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 43)) (b2_enc_u8_n 43 43 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 17 (by decide))) (fitsNum_small 43 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 19 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn10_PICK_SLICE288 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 20 (by decide))) hlk_b2_10 decode_m2v2B2FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 105, c.colHi, _, fitsNum_small 105 (by decide), rfl, (by rw [c.hColHi]; decide), rfl, rfl⟩
  rw [b2_colHi_slice c 12 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 22 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_16 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_76 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_76 c) (b2v_76_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_17 : unpack17 (m2v2MulUnredPk (pack17 (b2v_76 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_76 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_76 c) (b2v_76_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_76_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 23 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 30, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 44), pack17 (b2v_39 c), m2v2MulUnredPk (pack17 (b2v_75 c)) (pack17 (c.alphaAir)), c.gc 57, c.alphaAir, _, fitsNum_small 30 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 44) (c.gc_canon 44 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_39 c) (b2v_39_canon c)), h55Pb_14, (c.gc_canon 57 (by decide)), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h55U_15, (unpack17_pack17 (b2v_39 c) (b2v_39_canon c)), (unpack17_pack17 (c.gc 44) (c.gc_canon 44 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_76 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[44]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 24 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 44)) (b2_enc_u8_n 44 44 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 25 (by decide))) (fitsNum_small 44 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 26 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 27 (by decide))) (fitsNum_small 105 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[224, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 480)) (b2_enc_u16_n 224 1 480 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 29 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 30 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 480, _, (by rw [c.hColHi]; decide), fitsNum_small 480 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 20 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[37]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 37)) (b2_enc_u8_n 37 37 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 32 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_18 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_77 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_77 c) (b2v_77_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_19 : unpack17 (m2v2MulUnredPk (pack17 (b2v_77 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_77 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_77 c) (b2v_77_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_77_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 33 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 37, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 52), pack17 (b2v_38 c), m2v2MulUnredPk (pack17 (b2v_76 c)) (pack17 (c.alphaAir)), b2v_47 c, c.alphaAir, _, fitsNum_small 37 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 52) (c.gc_canon 52 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_38 c) (b2v_38_canon c)), h45Pb_16, (b2v_47_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_17, (unpack17_pack17 (b2v_38 c) (b2v_38_canon c)), (unpack17_pack17 (c.gc 52) (c.gc_canon 52 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_77 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[44]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 34 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 44)) (b2_enc_u8_n 44 44 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 35 (by decide))) (fitsNum_small 44 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[106]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 37 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn10_PICK_SLICE288 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 38 (by decide))) hlk_b2_10 decode_m2v2B2FnBody_10 ⟨hcfg, htbl, rfl, rfl, rfl, 105, c.colHi, _, fitsNum_small 105 (by decide), rfl, (by rw [c.hColHi]; decide), rfl, rfl⟩
  rw [b2_colHi_slice c 12 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[40]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c20 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 40)) (b2_enc_u8_n 40 40 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 0 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_20 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_78 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_78 c) (b2v_78_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_21 : unpack17 (m2v2MulUnredPk (pack17 (b2v_78 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_78 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_78 c) (b2v_78_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_78_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 1 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 40, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 44), pack17 (b2v_38 c), m2v2MulUnredPk (pack17 (b2v_77 c)) (pack17 (c.alphaAir)), b2v_44 c, c.alphaAir, _, fitsNum_small 40 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 44) (c.gc_canon 44 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_38 c) (b2v_38_canon c)), h45Pb_18, (b2v_44_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_19, (unpack17_pack17 (b2v_38 c) (b2v_38_canon c)), (unpack17_pack17 (c.gc 44) (c.gc_canon 44 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_78 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 2 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 3 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 4 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 5 (by decide))) (fitsNum_small 105 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[8, 1]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 6 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 264)) (b2_enc_u16_n 8 1 264 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 7 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 8 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 264, _, (by rw [c.hColHi]; decide), fitsNum_small 264 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 11 (by decide)]
  apply rt_smallInt 11 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 9 (by decide)))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 10 (by decide))) (fitsNum_small 11 (by decide)) rfl
  have haddp_22 : PackedBound ((PNat) + (PNat)) ((pack17 (c.gc 43)) + (pack17 (b2v_63 c))) := sc_packedBound_add (pack17_packedBound (c.gc 43) (c.gc_canon 43 (by decide))) (pack17_packedBound (b2v_63 c) (b2v_63_canon c))
  have huadd_23 : unpack17 ((pack17 (c.gc 43)) + (pack17 (b2v_63 c))) = EF3.add (c.gc 43) (b2v_63 c) := by rw [sc_unpack17_add (pack17_packedBound (c.gc 43) (c.gc_canon 43 (by decide))) (pack17_packedBound (b2v_63 c) (b2v_63_canon c)) (by unfold PNat; decide), (unpack17_pack17 (c.gc 43) (c.gc_canon 43 (by decide))), (unpack17_pack17 (b2v_63 c) (b2v_63_canon c))]
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 11 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 43) (c.gc_canon 43 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_63 c) (b2v_63_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_22)
  apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 12 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 13 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_24 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_79 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_79 c) (b2v_79_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_25 : unpack17 (m2v2MulUnredPk (pack17 (b2v_79 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_79 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_79 c) (b2v_79_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_79_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 14 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 13, 2, 1, 15 * (1 * 1) * PNat ^ 2, (pack17 (c.gc 43)) + (pack17 (b2v_63 c)), pack17 (b2v_37 c), m2v2MulUnredPk (pack17 (b2v_78 c)) (pack17 (c.alphaAir)), c.gc 31, c.alphaAir, _, fitsNum_small 13 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (sc_packedBound_mono (by unfold PNat; decide) haddp_22), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_37 c) (b2v_37_canon c)), h45Pb_20, (c.gc_canon 31 (by decide)), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_21, (unpack17_pack17 (b2v_37 c) (b2v_37_canon c)), huadd_23]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_79 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 16 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 17 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 18 (by decide))) (fitsNum_small 105 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[240, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 19 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 240)) (b2_enc_u8_hi_n 240 240 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 20 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 21 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 240, _, (by rw [c.hColHi]; decide), fitsNum_small 240 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 10 (by decide)]
  apply rt_push (.direct 1) (ByteArray.mk #[37]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 22 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 37)) (b2_enc_u8_n 37 37 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 23 (by decide))) (fitsNum_small 37 (by decide)) rfl
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 24 (by decide)))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 25 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 26 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 12, PNat, PNat, pack17 (b2v_47 c), pack17 (b2v_63 c), _, fitsNum_small 12 (by decide), by unfold PNat; decide, (pack17_packedBound (b2v_47 c) (b2v_47_canon c)), (pack17_packedBound (b2v_63 c) (b2v_63_canon c)), rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_47 c) (b2v_47_canon c)), (unpack17_pack17 (b2v_63 c) (b2v_63_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_80 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 27 (by decide))) (by decide) (by decide)
  have h60_26 := b2_packedBound_sub_p (by unfold PNat; decide) (pack17_packedBound (c.gc 42) (c.gc_canon 42 (by decide))) (pack17_packedBound (b2v_80 c) (b2v_80_canon c))
  have hu60_27 : unpack17 ((pack17 (c.gc 42)) + P_PACKED - (pack17 (b2v_80 c))) = EF3.sub (c.gc 42) (b2v_80 c) := by rw [h60_26.2, (unpack17_pack17 (c.gc 42) (c.gc_canon 42 (by decide))), (unpack17_pack17 (b2v_80 c) (b2v_80_canon c))]
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 28 (by decide))) hlk_b2_60 decode_m2v2B2FnBody_60 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (c.gc 42), pack17 (b2v_80 c), _, by unfold PNat; decide, (pack17_packedBound (c.gc 42) (c.gc_canon 42 (by decide))), (pack17_packedBound (b2v_80 c) (b2v_80_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 29 (by decide))) (by decide) (by decide)
  have h55Pb_28 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_81 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_81 c) (b2v_81_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h55U_29 : unpack17 (m2v2MulUnredPk (pack17 (b2v_81 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_81 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_81 c) (b2v_81_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_81_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 30 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 3, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_37 c), (pack17 (c.gc 42)) + P_PACKED - (pack17 (b2v_80 c)), m2v2MulUnredPk (pack17 (b2v_79 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_37 c) (b2v_37_canon c)), (sc_packedBound_mono (by unfold PNat; decide) h60_26.1), h45Pb_24, c.alphaAir_canon, rfl, rfl⟩
  rw [h45U_25, (unpack17_pack17 (b2v_37 c) (b2v_37_canon c)), hu60_27]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_81 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 32 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[28]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 33 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 28)) (b2_enc_u8_n 28 28 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 34 (by decide))) (fitsNum_small 28 (by decide)) rfl
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 35 (by decide)))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 36 (by decide))) (fitsNum_small 12 (by decide)) rfl
  have haddp_30 : PackedBound ((PNat) + (PNat)) ((pack17 (c.gc 58)) + (pack17 (b2v_62 c))) := sc_packedBound_add (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide))) (pack17_packedBound (b2v_62 c) (b2v_62_canon c))
  have huadd_31 : unpack17 ((pack17 (c.gc 58)) + (pack17 (b2v_62 c))) = EF3.add (c.gc 58) (b2v_62 c) := by rw [sc_unpack17_add (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide))) (pack17_packedBound (b2v_62 c) (b2v_62_canon c)) (by unfold PNat; decide), (unpack17_pack17 (c.gc 58) (c.gc_canon 58 (by decide))), (unpack17_pack17 (b2v_62 c) (b2v_62_canon c))]
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 37 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 58) (c.gc_canon 58 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_62 c) (b2v_62_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_30)
  apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 38 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c21 39 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_32 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_82 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_82 c) (b2v_82_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_33 : unpack17 (m2v2MulUnredPk (pack17 (b2v_82 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_82 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_82 c) (b2v_82_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_82_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 0 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 14, 2, 1, 15 * (1 * 1) * PNat ^ 2, (pack17 (c.gc 58)) + (pack17 (b2v_62 c)), pack17 (b2v_37 c), m2v2MulUnredPk (pack17 (b2v_81 c)) (pack17 (c.alphaAir)), c.gc 30, c.alphaAir, _, fitsNum_small 14 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (sc_packedBound_mono (by unfold PNat; decide) haddp_30), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_37 c) (b2v_37_canon c)), h55Pb_28, (c.gc_canon 30 (by decide)), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h55U_29, (unpack17_pack17 (b2v_37 c) (b2v_37_canon c)), huadd_31]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_82 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[45]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 1 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 45)) (b2_enc_u8_n 45 45 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 2 (by decide))) (fitsNum_small 45 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[29]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 29)) (b2_enc_u8_n 29 29 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 4 (by decide))) (fitsNum_small 29 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[40]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 40)) (b2_enc_u8_n 40 40 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 6 (by decide))) (fitsNum_small 40 (by decide)) rfl
  apply rt_smallInt 13 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 7 (by decide)))
  apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 8 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[15]) (m2v2_enc_small 15 (by decide) (by decide))
  apply rt_invoke cert_m2v2_b2Fn19_PICK_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 9 (by decide))) hlk_b2_19 decode_m2v2B2FnBody_19 ⟨hcfg, htbl, rfl, rfl, rfl, 13, PNat, PNat, pack17 (b2v_44 c), pack17 (b2v_62 c), _, fitsNum_small 13 (by decide), by unfold PNat; decide, (pack17_packedBound (b2v_44 c) (b2v_44_canon c)), (pack17_packedBound (b2v_62 c) (b2v_62_canon c)), rfl, rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_44 c) (b2v_44_canon c)), (unpack17_pack17 (b2v_62 c) (b2v_62_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_83 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 10 (by decide))) (by decide) (by decide)
  have h60_34 := b2_packedBound_sub_p (by unfold PNat; decide) (pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide))) (pack17_packedBound (b2v_83 c) (b2v_83_canon c))
  have hu60_35 : unpack17 ((pack17 (c.gc 57)) + P_PACKED - (pack17 (b2v_83 c))) = EF3.sub (c.gc 57) (b2v_83 c) := by rw [h60_34.2, (unpack17_pack17 (c.gc 57) (c.gc_canon 57 (by decide))), (unpack17_pack17 (b2v_83 c) (b2v_83_canon c))]
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 11 (by decide))) hlk_b2_60 decode_m2v2B2FnBody_60 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (c.gc 57), pack17 (b2v_83 c), _, by unfold PNat; decide, (pack17_packedBound (c.gc 57) (c.gc_canon 57 (by decide))), (pack17_packedBound (b2v_83 c) (b2v_83_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 12 (by decide))) (by decide) (by decide)
  have h55Pb_36 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_84 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_84 c) (b2v_84_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h55U_37 : unpack17 (m2v2MulUnredPk (pack17 (b2v_84 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_84 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_84 c) (b2v_84_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_84_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 13 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 3, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_37 c), (pack17 (c.gc 57)) + P_PACKED - (pack17 (b2v_83 c)), m2v2MulUnredPk (pack17 (b2v_82 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_37 c) (b2v_37_canon c)), (sc_packedBound_mono (by unfold PNat; decide) h60_34.1), h45Pb_32, c.alphaAir_canon, rfl, rfl⟩
  rw [h45U_33, (unpack17_pack17 (b2v_37 c) (b2v_37_canon c)), hu60_35]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_84 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 14 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 15 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[34]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 16 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 34)) (b2_enc_u8_n 34 34 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 17 (by decide))) (fitsNum_small 34 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 19 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_38 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_85 c) (b2v_85_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_39 : unpack17 (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_85 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_85 c) (b2v_85_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_85_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 20 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 25, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_49 c), pack17 (b2v_36 c), m2v2MulUnredPk (pack17 (b2v_84 c)) (pack17 (c.alphaAir)), c.gc 62, c.alphaAir, _, fitsNum_small 25 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_49 c) (b2v_49_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_36 c) (b2v_36_canon c)), h55Pb_36, (c.gc_canon 62 (by decide)), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h55U_37, (unpack17_pack17 (b2v_36 c) (b2v_36_canon c)), (unpack17_pack17 (b2v_49 c) (b2v_49_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir)))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseA6 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 672
      { ops := m2v2B2FnOps_71, ip := 901, codeSep := cs,
        stack := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 985, codeSep := cs,
        stack := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_00 := m2v2B2_lk_fn46 htbl
  have hlk_b1_02 := m2v2B2_lk_fn48 htbl
  have hlk_b1_08 := m2v2B2_lk_fn54 htbl
  have hlk_b2_13 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_13
  have hlk_b2_25 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_25
  have hlk_b2_45 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_45
  have hlk_b2_55 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_55
  have hlk_b2_60 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_60
  apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 27) + (1 + ((1 + 34) + (1 + ((1 + 7) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 22) + (1 + ((1 + 1) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 56) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 672 by decide)
  have hpb_0 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_85 c) (b2v_85_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have hu_1 : unpack17 (m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_85 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_85 c) (b2v_85_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_85_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 21 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 22 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 23 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 24 (by decide))) (fitsNum_small 30 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[38]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 25 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 38)) (b2_enc_u8_n 38 38 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 26 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_2 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_86 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_86 c) (b2v_86_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_3 : unpack17 (m2v2MulUnredPk (pack17 (b2v_86 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_86 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_86 c) (b2v_86_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_86_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 27 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 38, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 56), pack17 (b2v_36 c), m2v2MulUnredPk (pack17 (b2v_85 c)) (pack17 (c.alphaAir)), b2v_46 c, c.alphaAir, _, fitsNum_small 38 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_36 c) (b2v_36_canon c)), hpb_0, (b2v_46_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [hu_1, (unpack17_pack17 (b2v_36 c) (b2v_36_canon c)), (unpack17_pack17 (c.gc 56) (c.gc_canon 56 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_86 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[46]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 28 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 46)) (b2_enc_u8_n 46 46 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 29 (by decide))) (fitsNum_small 46 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[31]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 30 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 31)) (b2_enc_u8_n 31 31 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 31 (by decide))) (fitsNum_small 31 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[41]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 32 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 41)) (b2_enc_u8_n 41 41 rfl (by decide) (by decide))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 33 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_4 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_87 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_87 c) (b2v_87_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_5 : unpack17 (m2v2MulUnredPk (pack17 (b2v_87 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_87 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_87 c) (b2v_87_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_87_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 34 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 41, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 55), pack17 (b2v_36 c), m2v2MulUnredPk (pack17 (b2v_86 c)) (pack17 (c.alphaAir)), b2v_43 c, c.alphaAir, _, fitsNum_small 41 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_36 c) (b2v_36_canon c)), h45Pb_2, (b2v_43_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_3, (unpack17_pack17 (b2v_36 c) (b2v_36_canon c)), (unpack17_pack17 (c.gc 55) (c.gc_canon 55 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_87 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[53]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 35 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 53)) (b2_enc_u8_n 53 53 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 36 (by decide))) (fitsNum_small 53 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[64]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 37 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 64)) (b2_enc_u8_n 64 64 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 38 (by decide))) (fitsNum_small 64 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[42]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c22 39 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 42)) (b2_enc_u8_n 42 42 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 0 (by decide))) (fitsNum_small 42 (by decide)) rfl
  apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 1 (by decide)))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 2 (by decide))) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 3 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 4 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (b2v_42 c), pack17 (b2v_15 c), b2v_66 c, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_42 c) (b2v_42_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (b2v_66_canon c), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), (unpack17_pack17 (b2v_42 c) (b2v_42_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_88 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[69]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 69)) (b2_enc_u8_n 69 69 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 6 (by decide))) (fitsNum_small 69 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[63]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 7 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 63)) (b2_enc_u8_n 63 63 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 8 (by decide))) (fitsNum_small 63 (by decide)) rfl
  apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 9 (by decide)))
  have hlsh_6 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 5) (by unfold PNat; decide) (pack17_packedBound (b2v_19 c) (b2v_19_canon c))
  apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 10 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_19 c) (b2v_19_canon c))) (fitsNum_small 5 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) hlsh_6.1)
  have hulsh_7 : unpack17 ((pack17 (b2v_19 c)) * Int.ofNat (2 ^ 5)) = EF3.scale (b2v_19 c) (Int.ofNat (2 ^ 5)) := by rw [hlsh_6.2, (unpack17_pack17 (b2v_19 c) (b2v_19_canon c))]
  apply rt_push (.direct 1) (ByteArray.mk #[63]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 11 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 63)) (b2_enc_u8_n 63 63 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 12 (by decide))) (fitsNum_small 63 (by decide)) rfl
  apply rt_smallInt 6 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 13 (by decide)))
  apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 14 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[14]) (m2v2_enc_small 14 (by decide) (by decide))
  have hl25_8 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 6) (by unfold PNat; decide) (pack17_packedBound (b2v_20 c) (b2v_20_canon c))
  have ha25_9 : PackedBound (((PNat) * 2 ^ 5) + (PNat) * 2 ^ 6) (((pack17 (b2v_19 c)) * Int.ofNat (2 ^ 5)) + (pack17 (b2v_20 c)) * Int.ofNat (2 ^ 6)) := sc_packedBound_add hlsh_6.1 hl25_8.1
  apply rt_invoke cert_m2v2_b2Fn25_LSH_ADD_CANON hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 15 (by decide))) hlk_b2_25 decode_m2v2B2FnBody_25 ⟨hcfg, htbl, rfl, rfl, rfl, 6, pack17 (b2v_20 c), (pack17 (b2v_19 c)) * Int.ofNat (2 ^ 5), _, by decide, fitsNum_small 6 (by decide), (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_20 c) (b2v_20_canon c))), (packedBound_fitsNum (by unfold PNat; decide) hlsh_6.1), packedBound_fitsNum (by unfold PNat; decide) hl25_8.1, sc_packedBound_mono (by unfold PNat; decide) ha25_9, rfl, rfl⟩
  rw [sc_unpack17_add hlsh_6.1 hl25_8.1 (by unfold PNat; decide), hulsh_7, hl25_8.2, (unpack17_pack17 (b2v_20 c) (b2v_20_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_89 c))) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 16 (by decide))) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 17 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 1, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_9 c) (b2v_9_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_89 c) (b2v_89_canon c)), rfl, rfl⟩
  rw [(unpack17_pack17 (b2v_9 c) (b2v_9_canon c)), (unpack17_pack17 (b2v_89 c) (b2v_89_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_90 c))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[70]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 18 (by decide))) (by decide) (by decide)
  have h60_10 := b2_packedBound_sub_p (by unfold PNat; decide) (pack17_packedBound (b2v_88 c) (b2v_88_canon c)) (pack17_packedBound (b2v_90 c) (b2v_90_canon c))
  have hu60_11 : unpack17 ((pack17 (b2v_88 c)) + P_PACKED - (pack17 (b2v_90 c))) = EF3.sub (b2v_88 c) (b2v_90 c) := by rw [h60_10.2, (unpack17_pack17 (b2v_88 c) (b2v_88_canon c)), (unpack17_pack17 (b2v_90 c) (b2v_90_canon c))]
  apply rt_invoke cert_m2v2_b2Fn60_SUB_UNRED_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 19 (by decide))) hlk_b2_60 decode_m2v2B2FnBody_60 ⟨hcfg, htbl, rfl, rfl, rfl, PNat, pack17 (b2v_88 c), pack17 (b2v_90 c), _, by unfold PNat; decide, (pack17_packedBound (b2v_88 c) (b2v_88_canon c)), (pack17_packedBound (b2v_90 c) (b2v_90_canon c)), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 20 (by decide))) (by decide) (by decide)
  have h55Pb_12 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_91 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_91 c) (b2v_91_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h55U_13 : unpack17 (m2v2MulUnredPk (pack17 (b2v_91 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_91 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_91 c) (b2v_91_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_91_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 21 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 3, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_29 c), (pack17 (b2v_88 c)) + P_PACKED - (pack17 (b2v_90 c)), m2v2MulUnredPk (pack17 (b2v_87 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_29 c) (b2v_29_canon c)), (sc_packedBound_mono (by unfold PNat; decide) h60_10.1), h45Pb_4, c.alphaAir_canon, rfl, rfl⟩
  rw [h45U_5, (unpack17_pack17 (b2v_29 c) (b2v_29_canon c)), hu60_11]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_91 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[47]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 22 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 47)) (b2_enc_u8_n 47 47 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 23 (by decide))) (fitsNum_small 47 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[30]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 24 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 30)) (b2_enc_u8_n 30 30 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 25 (by decide))) (fitsNum_small 30 (by decide)) rfl
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 26 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 27 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_14 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_92 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_92 c) (b2v_92_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_15 : unpack17 (m2v2MulUnredPk (pack17 (b2v_92 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_92 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_92 c) (b2v_92_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_92_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 28 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 10, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 56), pack17 (b2v_35 c), m2v2MulUnredPk (pack17 (b2v_91 c)) (pack17 (c.alphaAir)), b2v_64 c, c.alphaAir, _, fitsNum_small 10 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 56) (c.gc_canon 56 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_35 c) (b2v_35_canon c)), h55Pb_12, (b2v_64_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h55U_13, (unpack17_pack17 (b2v_35 c) (b2v_35_canon c)), (unpack17_pack17 (c.gc 56) (c.gc_canon 56 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_92 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[47]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 29 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 47)) (b2_enc_u8_n 47 47 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 30 (by decide))) (fitsNum_small 47 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[38]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 31 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 38)) (b2_enc_u8_n 38 38 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 32 (by decide))) (fitsNum_small 38 (by decide)) rfl
  apply rt_smallInt 9 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 33 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 34 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_16 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_93 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_93 c) (b2v_93_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_17 : unpack17 (m2v2MulUnredPk (pack17 (b2v_93 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_93 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_93 c) (b2v_93_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_93_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 35 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 9, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_45 c), pack17 (b2v_35 c), m2v2MulUnredPk (pack17 (b2v_92 c)) (pack17 (c.alphaAir)), b2v_65 c, c.alphaAir, _, fitsNum_small 9 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_45 c) (b2v_45_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_35 c) (b2v_35_canon c)), h45Pb_14, (b2v_65_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_15, (unpack17_pack17 (b2v_35 c) (b2v_35_canon c)), (unpack17_pack17 (b2v_45 c) (b2v_45_canon c))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_93 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[47]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 36 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 47)) (b2_enc_u8_n 47 47 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 37 (by decide))) (fitsNum_small 47 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[31]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 38 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 31)) (b2_enc_u8_n 31 31 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c23 39 (by decide))) (fitsNum_small 31 (by decide)) rfl
  apply rt_smallInt 10 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 0 (by decide)))
  apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 1 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
  have h45Pb_18 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_94 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_94 c) (b2v_94_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h45U_19 : unpack17 (m2v2MulUnredPk (pack17 (b2v_94 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_94 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_94 c) (b2v_94_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_94_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 2 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 10, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (c.gc 55), pack17 (b2v_35 c), m2v2MulUnredPk (pack17 (b2v_93 c)) (pack17 (c.alphaAir)), b2v_64 c, c.alphaAir, _, fitsNum_small 10 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (c.gc 55) (c.gc_canon 55 (by decide))), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_35 c) (b2v_35_canon c)), h45Pb_16, (b2v_64_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
  rw [h45U_17, (unpack17_pack17 (b2v_35 c) (b2v_35_canon c)), (unpack17_pack17 (c.gc 55) (c.gc_canon 55 (by decide)))]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_94 c)) (pack17 (c.alphaAir)))) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 3 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 4 (by decide))) (fitsNum_small 48 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[105]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 5 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 105)) (b2_enc_u8_n 105 105 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 6 (by decide))) (fitsNum_small 105 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[216, 0]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 7 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 216)) (b2_enc_u8_hi_n 216 216 rfl (by decide) (by decide))
  apply rt_smallInt 8 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 8 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[8]) (m2v2_enc_small 8 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 9 (by decide))) hlk_b1_08 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, c.colHi, 216, _, (by rw [c.hColHi]; decide), fitsNum_small 216 (by decide), rfl, rfl⟩
  rw [b2_colHi_slice c 9 (by decide)]
  apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 10 (by decide)))
  apply b2_fold_0 (y := ByteArray.mk #[2]) (m2v2_enc_small 2 (by decide) (by decide))
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 11 (by decide))) hlk_b1_02 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 12 (by decide)))
  have h3p_20 := b2_packedBound_kP 3 (by unfold PNat; decide)
  apply rt_mul hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 13 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) b2_p_packed_pb) (fitsNum_small 3 (by decide)) (packedBound_fitsNum (by unfold PNat; decide) h3p_20.1)
  have hAdd3p_21 : PackedBound (PNat + (3 * PNat + 1)) (pack17 (c.gc 41) + P_PACKED * Int.ofNat 3) := sc_packedBound_add (pack17_packedBound (c.gc 41) (c.gc_canon 41 (by decide))) h3p_20.1
  apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 14 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 41) (c.gc_canon 41 (by decide)))) (packedBound_fitsNum (by unfold PNat; decide) h3p_20.1) (packedBound_fitsNum (by unfold PNat; decide) hAdd3p_21)
  apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 15 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 16 (by decide))) (fitsNum_small 25 (by decide)) rfl
  have hSub3p_22 := b2_sub_3p_b8_2z (c.gc_canon 41 (by decide)) (c.gc_canon 62 (by decide)) (c.gc_canon 63 (by decide))
  apply rt_sub hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 17 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) hAdd3p_21) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 62) (c.gc_canon 62 (by decide)))) hSub3p_22.1
  apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 18 (by decide))) (by decide) (by decide)
  apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
  apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 19 (by decide))) (fitsNum_small 24 (by decide)) rfl
  apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 20 (by decide)))
  have h2z_23 := b2_packedBound_mul_nat_pos (by decide : 0 < 2 ^ 1) (by unfold PNat; decide) (pack17_packedBound (c.gc 63) (c.gc_canon 63 (by decide)))
  apply rt_lshift hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 21 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (c.gc 63) (c.gc_canon 63 (by decide)))) (fitsNum_small 1 (by decide)) (by decide) (packedBound_fitsNum (by unfold PNat; decide) h2z_23.1)
  apply rt_sub hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 22 (by decide))) hSub3p_22.1 (packedBound_fitsNum (by unfold PNat; decide) h2z_23.1) (packedBound_fitsNum (by unfold PNat; decide) hSub3p_22.2.1)
  apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 23 (by decide))) (by decide) (by decide)
  have h55Pb_24 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_95 c) (b2v_95_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
  have h55U_25 : unpack17 (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_95 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_95 c) (b2v_95_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_95_canon c), unpack17_pack17 _ c.alphaAir_canon]
  apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 24 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 4, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), ((pack17 (c.gc 41) + P_PACKED * Int.ofNat 3) - pack17 (c.gc 62)) - pack17 (c.gc 63) * Int.ofNat (2 ^ 1), m2v2MulUnredPk (pack17 (b2v_94 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), hSub3p_22.2.1, h45Pb_18, c.alphaAir_canon, rfl, rfl⟩
  rw [h45U_19, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), hSub3p_22.2.2]
  apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir)))) rfl
  exact b2_rt_refl (by omega)

theorem b2Fn71_phaseA7 (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 1123
      { ops := m2v2B2FnOps_71, ip := 985, codeSep := cs,
        stack := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 1050, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  have hsz := m2v2B2FnOps_71_size
  have hlk_b1_00 := m2v2B2_lk_fn46 htbl
  have hlk_b1_05 := m2v2B2_lk_fn51 htbl
  have hlk_b2_13 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_13
  have hlk_b2_45 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_45
  have hlk_b2_49 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_49
  have hlk_b2_55 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_55
  have hlk_b2_58 := m2v2B2FnLookup_of_hasBlob2Table htbl m2v2B2FnLookup_58
  apply rt_cast_cost (show (1099 + 24) = 1123 by decide)
  have hch_0 : RunsTo 1099
      { ops := m2v2B2FnOps_71, ip := 985, codeSep := cs,
        stack := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 1047, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_109 c)) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 34) + (1 + (1 + ((1 + 110) + (1 + (1 + (1 + (1 + ((1 + 68) + (1 + (1 + (1 + (1 + ((1 + 110) + (1 + (1 + ((1 + 110) + (1 + (1 + ((1 + 110) + (1 + (1 + ((1 + 110) + (1 + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + ((1 + 56) + (1 + (1 + (1 + (1 + ((1 + 110) + (1 + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + (1 + (1 + (1 + ((1 + 45) + (1 + ((1 + 39) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1099 by decide)
    have hpb_0 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_95 c) (b2v_95_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have hu_1 : unpack17 (m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_95 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_95 c) (b2v_95_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_95_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_push (.direct 1) (ByteArray.mk #[63]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 25 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 63)) (b2_enc_u8_n 63 63 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 26 (by decide))) (fitsNum_small 63 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[55]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 27 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 55)) (b2_enc_u8_n 55 55 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 28 (by decide))) (fitsNum_small 55 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[53]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 29 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 53)) (b2_enc_u8_n 53 53 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 30 (by decide))) (fitsNum_small 53 (by decide)) rfl
    have haddp_2 : PackedBound ((PNat) + (PNat)) ((pack17 (b2v_28 c)) + (pack17 (b2v_31 c))) := sc_packedBound_add (pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (pack17_packedBound (b2v_31 c) (b2v_31_canon c))
    have huadd_3 : unpack17 ((pack17 (b2v_28 c)) + (pack17 (b2v_31 c))) = EF3.add (b2v_28 c) (b2v_31 c) := by rw [sc_unpack17_add (pack17_packedBound (b2v_28 c) (b2v_28_canon c)) (pack17_packedBound (b2v_31 c) (b2v_31_canon c)) (by unfold PNat; decide), (unpack17_pack17 (b2v_28 c) (b2v_28_canon c)), (unpack17_pack17 (b2v_31 c) (b2v_31_canon c))]
    apply rt_add hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 31 (by decide))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_28 c) (b2v_28_canon c))) (packedBound_fitsNum (by unfold PNat; decide) (pack17_packedBound (b2v_31 c) (b2v_31_canon c))) (packedBound_fitsNum (by unfold PNat; decide) haddp_2)
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 32 (by decide))) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 33 (by decide))) hlk_b1_00 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, 1, 2, _, _, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_15 c) (b2v_15_canon c)), (sc_packedBound_mono (by unfold PNat; decide) haddp_2), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_15 c) (b2v_15_canon c)), huadd_3]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_96 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[24]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 34 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 24)) (b2_enc_u8_n 24 24 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 35 (by decide))) (by decide) (by decide)
    have h49Pb_4 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_97 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_97 c) (b2v_97_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_5 : unpack17 (m2v2MulUnredPk (pack17 (b2v_97 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_97 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_97 c) (b2v_97_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_97_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 36 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 24, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_96 c), m2v2MulUnredPk (pack17 (b2v_95 c)) (pack17 (c.alphaAir)), c.gc 62, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 24 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_96 c) (b2v_96_canon c)), hpb_0, (c.gc_canon 62 (by decide)), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [hu_1, (unpack17_pack17 (b2v_96 c) (b2v_96_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_97 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[35]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 37 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 35)) (b2_enc_u8_n 35 35 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 38 (by decide))) (fitsNum_small 35 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[21]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c24 39 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 21)) (b2_enc_u8_n 21 21 rfl (by decide) (by decide))
    apply rt_smallInt 12 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 0 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[12]) (m2v2_enc_small 12 (by decide) (by decide))
    have h45Pb_6 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_98 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_98 c) (b2v_98_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h45U_7 : unpack17 (m2v2MulUnredPk (pack17 (b2v_98 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_98 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_98 c) (b2v_98_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_98_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn45_PICK_SUB_HORNER hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 1 (by decide))) hlk_b2_45 decode_m2v2B2FnBody_45 ⟨hcfg, htbl, rfl, rfl, rfl, 21, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_48 c), pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_97 c)) (pack17 (c.alphaAir)), b2v_55 c, c.alphaAir, _, fitsNum_small 21 (by decide), by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_48 c) (b2v_48_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h49Pb_4, (b2v_55_canon c), c.alphaAir_canon, rfl, rfl, rfl⟩
    rw [h49U_5, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), (unpack17_pack17 (b2v_48 c) (b2v_48_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_98 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 2 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 3 (by decide))) (fitsNum_small 48 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[25]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 4 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 25)) (b2_enc_u8_n 25 25 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 5 (by decide))) (by decide) (by decide)
    have h49Pb_8 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_99 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_99 c) (b2v_99_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_9 : unpack17 (m2v2MulUnredPk (pack17 (b2v_99 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_99 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_99 c) (b2v_99_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_99_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 6 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 25, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_98 c)) (pack17 (c.alphaAir)), c.gc 61, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 25 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h45Pb_6, (c.gc_canon 61 (by decide)), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [h45U_7, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_99 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[26]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 7 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 26)) (b2_enc_u8_n 26 26 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 8 (by decide))) (by decide) (by decide)
    have h49Pb_10 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_100 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_100 c) (b2v_100_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_11 : unpack17 (m2v2MulUnredPk (pack17 (b2v_100 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_100 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_100 c) (b2v_100_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_100_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 9 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 26, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_99 c)) (pack17 (c.alphaAir)), c.gc 60, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 26 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h49Pb_8, (c.gc_canon 60 (by decide)), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [h49U_9, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_100 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[27]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 10 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 27)) (b2_enc_u8_n 27 27 rfl (by decide) (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 11 (by decide))) (by decide) (by decide)
    have h49Pb_12 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_101 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_101 c) (b2v_101_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_13 : unpack17 (m2v2MulUnredPk (pack17 (b2v_101 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_101 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_101 c) (b2v_101_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_101_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 12 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 27, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_100 c)) (pack17 (c.alphaAir)), c.gc 59, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 27 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h49Pb_10, (c.gc_canon 59 (by decide)), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [h49U_11, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_101 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_smallInt 14 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 13 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 14 (by decide))) (by decide) (by decide)
    have h49Pb_14 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_102 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_102 c) (b2v_102_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_15 : unpack17 (m2v2MulUnredPk (pack17 (b2v_102 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_102 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_102 c) (b2v_102_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_102_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 15 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 14, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_101 c)) (pack17 (c.alphaAir)), b2v_61 c, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 14 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h49Pb_12, (b2v_61_canon c), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [h49U_13, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_102 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_smallInt 15 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 16 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 17 (by decide))) (fitsNum_small 15 (by decide)) rfl
    apply rt_dup hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 18 (by decide)))
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 19 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 20 (by decide))) (by decide) (by decide)
    apply b2_fold_1 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 21 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (b2v_60 c), pack17 (b2v_60 c), ⟨Int.ofNat 1, 0, 0⟩, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_60 c) (b2v_60_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_60 c) (b2v_60_canon c)), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_60 c) (b2v_60_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_103 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 22 (by decide)))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 23 (by decide))) (fitsNum_small 16 (by decide)) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 24 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 25 (by decide))) (by decide) (by decide)
    apply b2_fold_1 (y := encodeScriptNum (pack17 ⟨Int.ofNat 2, 0, 0⟩)) (b2_enc_pack17_nat 2 (by unfold PNat; decide))
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 26 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (b2v_60 c), pack17 (b2v_103 c), ⟨Int.ofNat 2, 0, 0⟩, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_60 c) (b2v_60_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_103 c) (b2v_103_canon c)), (b2_ef3_nat_canon 2 (by unfold PNat; decide)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_103 c) (b2v_103_canon c)), (unpack17_pack17 (b2v_60 c) (b2v_60_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_104 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[71]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 27 (by decide))) (by decide) (by decide)
    have h55Pb_16 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_105 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_105 c) (b2v_105_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h55U_17 : unpack17 (m2v2MulUnredPk (pack17 (b2v_105 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_105 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_105 c) (b2v_105_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_105_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn55_FMA_MUL_UNRED hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 28 (by decide))) hlk_b2_55 decode_m2v2B2FnBody_55 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), pack17 (b2v_104 c), m2v2MulUnredPk (pack17 (b2v_102 c)) (pack17 (c.alphaAir)), c.alphaAir, _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_104 c) (b2v_104_canon c)), h49Pb_14, c.alphaAir_canon, rfl, rfl⟩
    rw [h49U_15, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), (unpack17_pack17 (b2v_104 c) (b2v_104_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_105 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[48]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 29 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 48)) (b2_enc_u8_n 48 48 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 30 (by decide))) (fitsNum_small 48 (by decide)) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 31 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[86]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 32 (by decide))) (by decide) (by decide)
    have h49Pb_18 : PackedBound (15 * (1 * 1) * PNat ^ 2) (m2v2MulUnredPk (pack17 (b2v_106 c)) (pack17 (c.alphaAir))) := m2v2MulUnredPk_packedBound (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_106 c) (b2v_106_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon)
    have h49U_19 : unpack17 (m2v2MulUnredPk (pack17 (b2v_106 c)) (pack17 (c.alphaAir))) = EF3.mul (b2v_106 c) (c.alphaAir) := by rw [m2v2MulUnredPk_unpack (ma := 1) (mb := 1) (by decide : 1 * 1 ≤ 8) (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_106 c) (b2v_106_canon c)) (by simpa only [Nat.one_mul] using pack17_packedBound (c.alphaAir) c.alphaAir_canon), unpack17_pack17 _ (b2v_106_canon c), unpack17_pack17 _ c.alphaAir_canon]
    apply rt_invoke cert_m2v2_b2Fn49_BOOL_HORNER_PICK30 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 33 (by decide))) hlk_b2_49 decode_m2v2B2FnBody_49 ⟨hcfg, htbl, rfl, rfl, rfl, 16, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), m2v2MulUnredPk (pack17 (b2v_105 c)) (pack17 (c.alphaAir)), b2v_59 c, c.alphaAir, encodeScriptNum (pack17 (b2v_34 c)), _, fitsNum_small 16 (by decide), by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), h55Pb_16, (b2v_59_canon c), c.alphaAir_canon, rfl, rfl, rfl, rfl⟩
    rw [h55U_17, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c))]
    apply b2_fold_1 (y := encodeScriptNum (m2v2MulUnredPk (pack17 (b2v_106 c)) (pack17 (c.alphaAir)))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[17]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 34 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 17)) (b2_enc_u8_n 17 17 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 35 (by decide))) (fitsNum_small 17 (by decide)) rfl
    apply rt_dup hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 36 (by decide)))
    apply rt_smallInt 1 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 37 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 38 (by decide))) (by decide) (by decide)
    apply b2_fold_1 (y := encodeScriptNum (pack17 ⟨Int.ofNat 1, 0, 0⟩)) (b2_enc_pack17_nat 1 (by unfold PNat; decide))
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c25 39 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (b2v_58 c), pack17 (b2v_58 c), ⟨Int.ofNat 1, 0, 0⟩, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_58 c) (b2v_58_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_58 c) (b2v_58_canon c)), (b2_ef3_nat_canon 1 (by unfold PNat; decide)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_58 c) (b2v_58_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_107 c))) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[18]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 0 (by decide))) (by decide) (by decide)
    apply b2_fold_0 (y := encodeScriptNum (Int.ofNat 18)) (b2_enc_u8_n 18 18 rfl (by decide) (by decide))
    apply rt_pick hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 1 (by decide))) (fitsNum_small 18 (by decide)) rfl
    apply rt_smallInt 2 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 2 (by decide)))
    apply rt_push (.direct 1) (ByteArray.mk #[66]) hcfg hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 3 (by decide))) (by decide) (by decide)
    apply b2_fold_1 (y := encodeScriptNum (pack17 ⟨Int.ofNat 2, 0, 0⟩)) (b2_enc_pack17_nat 2 (by unfold PNat; decide))
    apply rt_invoke cert_m2v2_b2Fn13_SUB_MUL hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 4 (by decide))) hlk_b2_13 decode_m2v2B2FnBody_13 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, pack17 (b2v_58 c), pack17 (b2v_107 c), ⟨Int.ofNat 2, 0, 0⟩, _, by decide, by decide, by decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_58 c) (b2v_58_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_107 c) (b2v_107_canon c)), (b2_ef3_nat_canon 2 (by unfold PNat; decide)), rfl, rfl⟩
    rw [(unpack17_pack17 (b2v_107 c) (b2v_107_canon c)), (unpack17_pack17 (b2v_58 c) (b2v_58_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_108 c))) rfl
    apply rt_smallInt 16 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 5 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[16]) (m2v2_enc_small 16 (by decide) (by decide))
    apply rt_invoke cert_m2v2_b2Fn58_FMA_PK hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 6 (by decide))) hlk_b2_58 decode_m2v2B2FnBody_58 ⟨hcfg, htbl, rfl, rfl, rfl, 1, 1, 15 * (1 * 1) * PNat ^ 2, pack17 (b2v_34 c), pack17 (b2v_108 c), m2v2MulUnredPk (pack17 (b2v_106 c)) (pack17 (c.alphaAir)), _, by decide, by decide, by decide, by unfold PNat; decide, (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_34 c) (b2v_34_canon c)), (by simpa only [Nat.one_mul] using pack17_packedBound (b2v_108 c) (b2v_108_canon c)), h49Pb_18, rfl, rfl⟩
    rw [h49U_19, (unpack17_pack17 (b2v_34 c) (b2v_34_canon c)), (unpack17_pack17 (b2v_108 c) (b2v_108_canon c))]
    apply b2_fold_0 (y := encodeScriptNum (pack17 (b2v_109 c))) rfl
    exact b2_rt_refl (by omega)
  apply runsTo_trans hch_0
  have hch_1 : RunsTo 24
      { ops := m2v2B2FnOps_71, ip := 1047, codeSep := cs,
        stack := encodeScriptNum (pack17 (b2v_109 c)) :: b2St_113 c rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 1050, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
    apply rt_cast_cost (show (1 + ((1 + 21) + (1 + 0))) = 24 by decide)
    apply rt_smallInt 5 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 7 (by decide)))
    apply b2_fold_0 (y := ByteArray.mk #[5]) (m2v2_enc_small 5 (by decide) (by decide))
    apply rt_invoke cert_m2v2_fn51_PK_EF17 hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 8 (by decide))) hlk_b1_05 decode_m2v2FnBody_51 ⟨hcfg, rfl, rfl, rfl, b2v_109 c, _, (b2v_109_canon c), rfl, rfl⟩
    apply rt_toAlt hact (by omega) (b2_op_rw _ _ (by omega) (b2Fn71_op_c26 9 (by decide)))
    exact b2_rt_refl (by omega)
  exact hch_1

theorem b2Fn71_mainA (c : B2Ctx) {cs : Nat} {ctrl : List ControlEntry}
    {fn : List (ByteArray × ByteArray)} {tx : Tx} {idx : Nat} {cfg : VmConfig}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2V2Blob2Table fn) (hact : executionIsActive ctrl = true)
    (rest alt : List ByteArray) :
    RunsTo 9253
      { ops := m2v2B2FnOps_71, ip := 0, codeSep := cs,
        stack := c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none }
      { ops := m2v2B2FnOps_71, ip := 1050, codeSep := cs,
        stack := b2St_113 c rest,
        altStack := encodeEF3_24 (b2v_109 c) :: alt,
        controlStack := ctrl, fnTable := fn, tx, inputIndex := idx, cfg, error := none } := by
  apply rt_cast_cost (show (2041 + (1056 + (1889 + (783 + (480 + (1209 + (672 + 1123))))))) = 9253 by decide)
  apply runsTo_trans (b2Fn71_phaseA0 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA1 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA2 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA3 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA4 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA5 c hcfg htbl hact rest alt)
  apply runsTo_trans (b2Fn71_phaseA6 c hcfg htbl hact rest alt)
  exact b2Fn71_phaseA7 c hcfg htbl hact rest alt

end CashVM.WhirM2Blake3V2Cert
