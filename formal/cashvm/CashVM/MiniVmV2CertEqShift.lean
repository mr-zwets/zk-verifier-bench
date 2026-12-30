import CashVM.MiniVmV2CertHelpers

/-!
# CashVM.MiniVmV2CertEqShift

Certifies **3 core polynomial/bijection `OP_DEFINE` functions** of shipped `minivm-v2/code/blob1.hex`
(advancing direct certification to **`79 / 83` `OP_DEFINE` functions**):
- `fn35` (`EXPAND_EQ`, 85 B, 75 ops): packed-17B multilinear equality tensor expansion `expandEqSpec`
- `fn38` (`EXPAND_EQ_BYTES`, 29 B, 27 ops): unpacks `expandEqSpec` into contiguous `24 * 2^k`-byte `EF3` table
- `fn79` (`EVAL_SHIFT_T`, 175 B, 119 ops): 6-bit cyclic shift bijection × `eq(r[6], y[6])` matching `evalMinivmShiftTSpec`

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Shared Helpers -/

private theorem eqsh_b24_eq : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem eqsh_b144_eq : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem eqsh_neg1_eq : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem eqsh_enc_small (n : Nat) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  all_goals
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
              n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem eqsh_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv2FnLookup_of_hasTable htbl hlk

private theorem eqsh_pack17_sub_add_P {M : Nat} {w : Int} {p : EF3}
    (hw : PackedBound M w) (hp : p.canonical) :
    PackedBound (M + PNat) (w - pack17 p + P_PACKED) := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hp0 := fpCanon_toNat_lt hp.1; have hp1 := fpCanon_toNat_lt hp.2.1; have hp2 := fpCanon_toNat_lt hp.2.2
  refine ⟨x0 + PNat - p.c0.toNat, x1 + PNat - p.c1.toNat, x2 + PNat - p.c2.toNat, by omega, by omega, by omega, ?_⟩
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P = Int.ofNat PNat := by decide
  unfold pack17 P_PACKED
  rw [hB1, hB2, hPeq, ← ofNat_toNat_eq hp.1.1, ← ofNat_toNat_eq hp.2.1.1, ← ofNat_toNat_eq hp.2.2.1]
  have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 ≤ q → b1 ≤ q → b2 ≤ q →
      (a0 + B * (a1 + B * a2)) + (q + q * B + q * (B * B)) =
      (b0 + b1 * B + b2 * (B * B)) + ((a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2))) := by
    intro B a0 a1 a2 b0 b1 b2 q hb0 hb1 hb2
    have e0 : b0 + (a0 + q - b0) = a0 + q := by omega
    have e1 : b1 + (a1 + q - b1) = a1 + q := by omega
    have e2 : b2 + (a2 + q - b2) = a2 + q := by omega
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have c1 : B * a1 = a1 * B := Nat.mul_comm _ _
    have c2 : B * (B * a2) = a2 * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c3 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
    have c4 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [c1, c2, c3, c4]
    have g1 : b1 * B + (a1 + q - b1) * B = a1 * B + q * B := by rw [← Nat.add_mul, e1, Nat.add_mul]
    have g2 : b2 * (B * B) + (a2 + q - b2) * (B * B) = a2 * (B * B) + q * (B * B) := by rw [← Nat.add_mul, e2, Nat.add_mul]
    omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17) x0 x1 x2 p.c0.toNat p.c1.toNat p.c2.toNat PNat (by omega) (by omega) (by omega))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast ⊢
  omega

private theorem eqsh_one_sub_pack17_bound (r : EF3) (hr : r.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 r) := by
  have h1 : P_PACKED + 1 - pack17 r = pack17 EF3.one - pack17 r + P_PACKED := by
    unfold pack17 EF3.one; simp; omega
  rw [h1]
  have h := eqsh_pack17_sub_add_P (pack17_packedBound EF3.one (by unfold EF3.one EF3.canonical FpCanon P; decide)) hr
  exact packedBound_mono (by omega) h

private theorem eqsh_expandEqStep_props (r : EF3) (M : Nat) (ws acc : List Int)
    (hws : ∀ w ∈ ws, PackedBound M w) (hacc : ∀ w ∈ acc, PackedBound (M + PNat) w) :
    (expandEqStep r ws acc).length = 2 * ws.length + acc.length ∧
    (∀ w ∈ expandEqStep r ws acc, PackedBound (M + PNat) w) := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨by simp [expandEqStep], fun w hw => by
      simp only [expandEqStep, List.mem_reverse] at hw; exact hacc w hw⟩
  | cons w rest ih =>
    simp only [expandEqStep, List.length_cons]
    have hw : PackedBound M w := hws w (List.Mem.head _)
    have hpC : (EF3.mul r (unpack17 w)).canonical := mv2_ef3_mul_canon _ _
    have hprodB : PackedBound (M + PNat) (pack17 (EF3.mul r (unpack17 w))) :=
      packedBound_mono (by omega) (pack17_packedBound _ hpC)
    have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :=
      eqsh_pack17_sub_add_P hw hpC
    have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc,
        PackedBound (M + PNat) u := by
      intro u hu
      cases hu with
      | head => exact hcompB
      | tail _ hu1 =>
        cases hu1 with
        | head => exact hprodB
        | tail _ hu2 => exact hacc u hu2
    have ⟨hlen, hbd⟩ := ih _ (fun u hu => hws u (List.Mem.tail _ hu)) hacc'
    refine ⟨by simp [List.length_cons] at hlen; omega, hbd⟩

private theorem eqsh_expandEqRounds_props (rs : List EF3) (M : Nat) (ws : List Int)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    (expandEqRounds rs ws).length = ws.length * 2 ^ rs.length ∧
    (∀ w ∈ expandEqRounds rs ws, PackedBound (M + rs.length * PNat) w) := by
  induction rs generalizing M ws with
  | nil =>
    simp only [expandEqRounds, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    exact ⟨trivial, hws⟩
  | cons r tail ih =>
    simp only [expandEqRounds, List.length_cons, Nat.pow_succ]
    have ⟨hl1, hb1⟩ := eqsh_expandEqStep_props r M ws [] hws (fun _ h => by cases h)
    have ⟨hl2, hb2⟩ := ih (M + PNat) (expandEqStep r ws []) hb1
    refine ⟨?_, ?_⟩
    · rw [hl2, hl1]; simp only [List.length_nil, Nat.add_zero]
      rw [Nat.mul_comm 2 ws.length, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tail.length)]
    · intro w hw
      have h' := hb2 w hw
      have hM : M + PNat + tail.length * PNat = M + (tail.length + 1) * PNat := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [← hM]; exact h'

theorem mv2_expandEqSpec_props (rs : List EF3) (hge : 1 ≤ rs.length)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 2 ^ rs.length ∧
    (∀ w ∈ expandEqSpec rs, PackedBound ((rs.length + 1) * PNat) w) := by
  cases hrev : rs.reverse with
  | nil =>
    have h0 := congrArg List.length hrev
    simp only [List.length_reverse, List.length_nil] at h0; omega
  | cons rLast rRest =>
    have hlastIn : rLast ∈ rs := by
      have : rLast ∈ rs.reverse := by rw [hrev]; exact List.Mem.head _
      exact List.mem_reverse.mp this
    have hrLastC := hcan rLast hlastIn
    have hlenRev : rRest.length + 1 = rs.length := by
      have h0 := congrArg List.length hrev; simp at h0; omega
    unfold expandEqSpec
    rw [hrev]
    have hinit : ∀ w ∈ [pack17 rLast, P_PACKED + 1 - pack17 rLast], PackedBound (2 * PNat) w := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact packedBound_mono (by omega) (pack17_packedBound _ hrLastC)
      · exact eqsh_one_sub_pack17_bound _ hrLastC
    have ⟨hl, hb⟩ := eqsh_expandEqRounds_props rRest (2 * PNat) [pack17 rLast, P_PACKED + 1 - pack17 rLast] hinit
    refine ⟨?_, ?_⟩
    · rw [hl]; simp only [List.length_cons, List.length_nil]
      rw [← hlenRev, Nat.pow_succ, Nat.mul_comm]
    · intro w hw
      have h' := hb w hw
      have hM : 2 * PNat + rRest.length * PNat = (rs.length + 1) * PNat := by
        rw [← hlenRev, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [← hM]; exact h'

private theorem eqsh_removeAt_append_exact (xs : List ByteArray) (item : ByteArray) (rest : List ByteArray) :
    removeAt xs.length (xs ++ item :: rest) = some (item, xs ++ rest) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.length_cons, List.cons_append, removeAt]
    rw [ih]

/-! ## Section 1: `fn35` (`EXPAND_EQ`, 85 B, 75 ops) -/

private def mv2FnOps_35_c0 : Array Opcode := #[
  .opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv,
  .opLShiftNum, .opToAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit,
  .opSwap, .opToAltStack, .op1Negate, .opSwap, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke,
  .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opAdd, .opDup, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke,
  .op1Add, .opSwap, .opSub, .opSwap, .opBegin, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]),
  .opSub, .opSplit, .opSwap, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke]
private def mv2FnOps_35_b0 : List UInt8 :=
  [0x51, 0x78, 0x82, 0x77, 0x01, 0x18, 0x96, 0x8d, 0x6b, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b,
   0x4f, 0x7c, 0x01, 0x2f, 0x8a, 0x01, 0x1a, 0x8a, 0x93, 0x76, 0x01, 0x3b, 0x8a, 0x8b, 0x7c, 0x94,
   0x7c, 0x65, 0x6c, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x4f, 0x6b, 0x01, 0x2f, 0x8a]

private def mv2FnOps_35_c1 : Array Opcode := #[
  .opSmallInt 16, .opInvoke, .opBegin, .opSmallInt 3, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 3,
  .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke,
  .opDup, .opToAltStack, .opSub, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opAdd, .opToAltStack,
  .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x2c]),
  .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opRoll, .opDrop]
private def mv2FnOps_35_b1 : List UInt8 :=
  [0x60, 0x8a, 0x65, 0x53, 0x7a, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x01, 0x47, 0x8a,
   0x76, 0x6b, 0x94, 0x01, 0x3b, 0x8a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x2c, 0x8a,
   0x66, 0x6c, 0x75, 0x6c, 0x7a, 0x75]

def mv2FnOps_35 : Array Opcode := mv2FnOps_35_c0 ++ mv2FnOps_35_c1

set_option maxRecDepth 40000 in
theorem decode_mv2FnBody_35 : decodeBytecode mv2FnBody_35 = some mv2FnOps_35 := by
  apply decode_of_chunks_eq mv2FnBody_35 mv2FnOps_35 [mv2FnOps_35_b0, mv2FnOps_35_b1] [mv2FnOps_35_c0, mv2FnOps_35_c1]
  · decide
  · simp only [mv2FnOps_35, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private theorem fn35_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest : List ByteArray)
    (r : EF3) (M : Nat) (ws altAcc : List Int) (rAlt : List ByteArray)
    (hrC : r.canonical) (hM : M ≤ 42 * PNat) (hwsLen : 1 ≤ ws.length)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    RunsTo (69 * ws.length)
      { ops := mv2FnOps_35, ip := 43, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 42 false :: .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_35, ip := 67, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 ByteArray.mk #[0x81] :: rest,
        altStack := (expandEqStep r ws altAcc).reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk59 := mv2FnLookup_of_hasTable htbl mv2FnLookup_59
  have hlk71 := mv2FnLookup_of_hasTable htbl mv2FnLookup_71
  have hact1 : executionIsActive (.loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 42 false :: .loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf3 := fitsNum_small 3 (by decide)
  induction ws generalizing altAcc with
  | nil => simp at hwsLen
  | cons w tail ih =>
    have hwB : PackedBound M w := hws w (List.Mem.head _)
    have hw42 : PackedBound (42 * PNat) w := packedBound_mono hM hwB
    let prod := pack17 (EF3.mul r (unpack17 w))
    have hprodC : (EF3.mul r (unpack17 w)).canonical := mv2_ef3_mul_canon _ _
    have hprodB : PackedBound PNat prod := pack17_packedBound _ hprodC
    let comp := w - prod + P_PACKED
    have hcompB : PackedBound (M + PNat) comp := eqsh_pack17_sub_add_P hwB hprodC
    have hfw : FitsNum w := packedBound_fitsNum (by decide) hw42
    have hfprod : FitsNum prod := packedBound_fitsNum (by decide) hprodB
    have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    have hfsub : FitsNum (w - prod) := by
      have hw0 := packedBound_nonneg hw42
      have hwLt : w < 128 * 256 ^ 50 := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hw42
        have h42 : 42 * PNat < 127 * 256 ^ 16 := by decide
        have hlt : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 128 * 256 ^ 50 := by
          have hb : 127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16)) < 128 * 256 ^ 50 := by decide
          omega
        rw [hwe]; exact Int.ofNat_lt.mpr hlt
      have hp0 := packedBound_nonneg hprodB
      have hpLt : prod < 128 * 256 ^ 50 := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hpe⟩ := hprodB
        have h1 : PNat < 127 * 256 ^ 16 := by decide
        have hlt2 : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 128 * 256 ^ 50 := by
          have hb : 127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16)) < 128 * 256 ^ 50 := by decide
          omega
        rw [hpe]; exact Int.ofNat_lt.mpr hlt2
      exact fitsNum_of_natAbs_lt (w - prod) 51 (by decide) (by omega)
    have hfcomp : FitsNum comp := packedBound_fitsNum (by
      have h1 : M + PNat ≤ 43 * PNat := by omega
      have h2 : 43 * PNat ≤ 128 * 256 ^ 16 := by decide
      omega) hcompB
    let nextTop : Int := match tail with | [] => -1 | w2 :: _ => w2
    have htopEq : (encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
        (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest))[3]? = some (encodeScriptNum nextTop) := by
      cases tail with
      | nil => simp [nextTop, eqsh_neg1_eq]
      | cons w2 _ => rfl
    have hfNext : FitsNum nextTop := by
      cases tail with
      | nil => exact fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)
      | cons w2 _ => exact packedBound_fitsNum (by decide) (packedBound_mono hM (hws w2 (List.Mem.tail _ (List.Mem.head _))))
    have hStep : RunsTo 68
        { ops := mv2FnOps_35, ip := 43, codeSep := cs,
          stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   encodeScriptNum w :: (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_35, ip := 66, codeSep := cs,
          stack := encodeBool (decide (nextTop < 0)) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := encodeScriptNum comp :: encodeScriptNum prod :: (altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt),
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 44 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))) (by decide)
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_roll hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x47]) hcfg hact2 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv2_fn71_MUL_COL17_CANON_packed hact2 (by decide) rfl hlk71 decode_mv2FnBody_71
        ⟨hcfg, rfl, rfl, rfl, r, w, _, hrC, hw42, rfl, rfl⟩
      apply rt_dup hact2 (by decide) rfl
      apply rt_toAlt hact2 (by decide) rfl
      apply rt_sub hcfg hact2 (by decide) rfl hfw hfprod hfsub
      apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact2 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv2_fn59_P_PK hact2 (by decide) rfl hlk59 decode_mv2FnBody_59 ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_add hcfg hact2 (by decide) rfl hfsub hfPP hfcomp
      apply rt_toAlt hact2 (by decide) rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 (by simpa using htopEq)
      apply rt_push .op0 ByteArray.empty hcfg hact2 (by decide) rfl (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hact2 (by decide) rfl hfNext (fitsNum_small 0 (by decide))
      exact runsTo_refl _
    cases tail with
    | nil =>
      have hlt : decide ((-1 : Int) < 0) = true := by decide
      dsimp only [nextTop] at hStep; rw [hlt] at hStep
      simp only [expandEqStep, List.reverse_reverse, List.map_nil, List.nil_append]
      refine rt_cast_cost (c1 := 68 + 1) (by simp) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 42 (.loop 28 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    | cons w2 tail2 =>
      have hw2nn : 0 ≤ w2 := packedBound_nonneg (hws w2 (List.Mem.tail _ (List.Mem.head _)))
      have hlt : decide (w2 < 0) = false := decide_eq_false (by omega)
      dsimp only [nextTop] at hStep; rw [hlt] at hStep
      have hrec := ih (comp :: prod :: altAcc) (by simp) (fun u hu => hws u (List.Mem.tail _ hu))
      simp only [expandEqStep]
      refine rt_cast_cost (c1 := 68 + 1 + 69 * (w2 :: tail2).length) (by simp; omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 42 (.loop 28 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

private theorem fn35_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (k : Nat) (hk16 : k ≤ 16)
    (rest altOut : List ByteArray) (j : Nat) (remBuf : ByteArray) (ws : List Int) (M : Nat)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hremSz : remBuf.size = 24 * j)
    (hremC : ∀ i < j, (decodeEF3_24 (remBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : 1 ≤ ws.length) (hwsB : ∀ w ∈ ws, PackedBound M w) (hM : M + (j - 1) * PNat ≤ 42 * PNat) :
    RunsTo (115 * j + 79 * (ws.length * (2 ^ j - 1)))
      { ops := mv2FnOps_35, ip := 29, codeSep := cs,
        stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_35, ip := 70, codeSep := cs,
        stack := (expandEqRounds (decodeEF3List remBuf j).reverse ws).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk47 := mv2FnLookup_of_hasTable htbl mv2FnLookup_47
  have hlk16 := eqsh_lk_small htbl 16 0x10 mv2FnBody_16 (eqsh_enc_small 16 (by decide) (by decide)) mv2FnLookup_16
  have hlk44 := mv2FnLookup_of_hasTable htbl mv2FnLookup_44
  have hact1 : executionIsActive (.loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction j generalizing remBuf ws M with
  | zero => omega
  | succ m ih =>
    let rRem := remBuf.extract 0 (24 * m)
    let rCur := remBuf.extract (24 * m) (24 * (m + 1))
    let rEF := decodeEF3_24 rCur
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract remBuf 0 (24 * m) (by omega), hremSz]; omega
    have hrCurSz : rCur.size = 24 := by rw [ba_size_extract remBuf (24 * m) (24 * (m + 1)) (by omega), hremSz]; omega
    have hrEFC : rEF.canonical := hremC m (by omega)
    have hsubEq : Int.ofNat remBuf.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hremSz]; simp only [Int.ofNat_eq_natCast]; omega
    have hO1 : RunsTo 98
        { ops := mv2FnOps_35, ip := 29, codeSep := cs,
          stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_35, ip := 43, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + 61 + 1))))))))))))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [eqsh_b24_eq]
      apply rt_sub hcfg hact1 (by decide) rfl (fitsNum_small remBuf.size (by omega)) (fitsNum_small 24 (by decide))
        (by rw [hsubEq]; exact fitsNum_small (24 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega)) (by omega)
      rw [hremSz]
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_op1Negate hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv2_fn47_UNP_3X_U64_ALT hact1 (by decide) rfl hlk47 decode_mv2FnBody_47
        ⟨hcfg, htbl, rfl, rfl, rfl, rCur, _, hrCurSz, rfl, rfl⟩
      apply rt_smallInt 16 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn16_COLSK hact1 (by decide) rfl hlk16 decode_mv2FnBody_16
        ⟨hcfg, htbl, rfl, rfl, rfl, rEF, _, hrEFC, rfl, rfl⟩
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hM42 : M ≤ 42 * PNat := by omega
    have hInn := fn35_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest rEF M ws []
      (rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut) hrEFC hM42 hwsLen hwsB
    let ws' := expandEqStep rEF ws []
    have ⟨hws'Len, hws'B⟩ := eqsh_expandEqStep_props rEF M ws [] hwsB (fun _ h => by cases h)
    have hws'Len2 : ws'.length = 2 * ws.length := by simpa using hws'Len
    have hws'NN : ∀ w ∈ ws', 0 ≤ w := fun w hw => packedBound_nonneg (hws'B w hw)
    have hws'Fits : ∀ w ∈ ws', FitsNum w := fun w hw =>
      packedBound_fitsNum (by
        have h1 : M + PNat ≤ 43 * PNat := by omega
        have h2 : 43 * PNat ≤ 128 * 256 ^ 16 := by decide
        omega) (hws'B w hw)
    have hws'RevNN : ∀ x ∈ ws'.reverse, 0 ≤ x ∧ FitsNum x := fun x hx => by
      have hx' := List.mem_reverse.mp hx
      exact ⟨hws'NN x hx', hws'Fits x hx'⟩
    have hDrain : RunsTo (16 + 5 * ws'.length)
        { ops := mv2FnOps_35, ip := 67, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   ByteArray.mk #[0x81] :: rest,
          altStack := ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_35, ip := 69, codeSep := cs,
          stack := encodeBool (rRem.size == 0) ::
                   (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (9 + 5 * (ws'.reverse.length + 1)) + 0))
        (by rw [List.length_reverse]; omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv2_fn44_ALT_DRAIN_SENTINEL hact1 (by decide) rfl hlk44 decode_mv2FnBody_44
        ⟨hcfg, rfl, _, _, _, rRem, ws'.reverse, -1, ByteArray.mk #[0x81] :: rest,
         encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut, hws'RevNN, by decide,
         fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide), by omega, rfl, rfl,
         by rw [eqsh_neg1_eq], by rw [List.reverse_reverse], rfl⟩
      exact runsTo_refl _
    have hBody := runsTo_trans (runsTo_trans hO1 hInn) hDrain
    have hsplitRev : (decodeEF3List remBuf (m + 1)).reverse = rEF :: (decodeEF3List rRem m).reverse := by
      simp only [decodeEF3List, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact congrArg (List.cons rEF) (congrArg List.reverse
        (mv2_decodeEF3List_extract_prefix remBuf m m (Nat.le_refl _) (by omega)).symm)
    rw [hsplitRev]; simp only [expandEqRounds]
    cases m with
    | zero =>
      have hrRemE : rRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change rRem.size = 0; rw [hrRemSz]
        · intro i hi; change i < rRem.size at hi; omega
      have hcond : (rRem.size == 0) = true := by rw [hrRemSz]; rfl
      rw [hcond, hrRemE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_35, ip := 69, codeSep := cs,
          stack := encodeBool true :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        28 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      exact rt_cast_cost (by rw [hws'Len2]; omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (rRem.size == 0) = false := by rw [hrRemSz]; simp [BEq.beq]
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_35, ip := 69, codeSep := cs,
          stack := encodeBool false :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        28 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      have hrRemC : ∀ i < m' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract remBuf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
        dsimp only [rRem]; rw [hex]; exact hremC i (by omega)
      have hMnext : M + PNat + (m' + 1 - 1) * PNat ≤ 42 * PNat := by
        have h1 : (m' + 1 + 1 - 1) * PNat = PNat + m' * PNat := by
          rw [show m' + 1 + 1 - 1 = 1 + m' by omega, Nat.add_mul, Nat.one_mul]
        rw [h1] at hM; simp only [Nat.add_sub_cancel]; rw [Nat.add_assoc]; exact hM
      have hRec := ih rRem ws' (M + PNat) (by omega) (by omega) hrRemSz hrRemC (by rw [hws'Len2]; omega) hws'B hMnext
      have hpow : ws.length * (2 ^ (m' + 1 + 1) - 1) = ws.length + 2 * ws.length * (2 ^ (m' + 1) - 1) := by
        have hge : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by decide)
        have hp : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        have hsub : 2 * 2 ^ (m' + 1) - 1 = 1 + 2 * (2 ^ (m' + 1) - 1) := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm ws.length 2]
      exact rt_cast_cost (by rw [hws'Len2, hpow]; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-- **Certified Shipped `mv2FnBody_35` (`EXPAND_EQ`, 85 B, 75 ops):**
    Expands `k` canonical `EF3` challenges (`2 ≤ k ≤ 16`) into the `2^k` packed-17B
    multilinear equality tensor values `expandEqSpec (decodeEF3List rBuf k)`. -/
theorem cert_mv2_fn35_EXPAND_EQ :
    FnSpec mv2FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        2 ≤ k ∧ k ≤ 16 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 67 + 115 * (k - 1) + 79 * (2 ^ k - 2) ∧
        sin = rBuf :: rest ∧
        sout = (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk2, hk16, hrSz, hrCanon, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk47 := mv2FnLookup_of_hasTable htbl mv2FnLookup_47
  have hlk26 := mv2FnLookup_of_hasTable htbl mv2FnLookup_26
  have hlk59 := mv2FnLookup_of_hasTable htbl mv2FnLookup_59
  let rInitRem := rBuf.extract 0 (24 * (k - 1))
  let rLast := rBuf.extract (24 * (k - 1)) (24 * k)
  let rLastEF := decodeEF3_24 rLast
  have hrInitSz : rInitRem.size = 24 * (k - 1) := by rw [ba_size_extract _ 0 _ (by omega), hrSz]; omega
  have hrLastSz : rLast.size = 24 := by rw [ba_size_extract _ _ _ (by omega), hrSz]; omega
  have hrLastC : rLastEF.canonical := by
    have he : rLast = rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1)) := by
      dsimp only [rLast]; rw [show k - 1 + 1 = k by omega]
    rw [show rLastEF = decodeEF3_24 (rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1))) by rw [← he]]
    exact hrCanon (k - 1) (by omega)
  let v1 := pack17 rLastEF
  let v0 := P_PACKED + 1 - v1
  have hv1B : PackedBound (2 * PNat) v1 := packedBound_mono (by omega) (pack17_packedBound _ hrLastC)
  have hv0B : PackedBound (2 * PNat) v0 := eqsh_one_sub_pack17_bound _ hrLastC
  have h2kBound : 2 ^ k ≤ 65536 := by
    have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk16; omega
  have hf2k : FitsNum (Int.ofNat (2 ^ k)) := fitsNum_small (2 ^ k) (by omega)
  have hdiv : Int.tdiv (Int.ofNat rBuf.size) (Int.ofNat 24) = Int.ofNat k := by
    rw [hrSz]
    have ht : Int.tdiv (Int.ofNat (24 * k)) (Int.ofNat 24) = Int.ofNat ((24 * k) / 24) := rfl
    rw [ht, Nat.mul_div_right k (by decide)]
  have hshl : Int.ofNat 1 * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ k) := Int.one_mul _
  have hsubInit : Int.ofNat rBuf.size - Int.ofNat 24 = Int.ofNat (24 * (k - 1)) := by
    rw [hrSz]; simp only [Int.ofNat_eq_natCast]; omega
  have hPre : RunsTo 62
      { ops := mv2FnOps_35, ip := 0, codeSep := cs, stack := rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_35, ip := 29, codeSep := cs,
        stack := encodeScriptNum v1 :: encodeScriptNum v0 :: ByteArray.mk #[0x81] :: rest,
        altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 28 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hf0 : FitsNum rLastEF.c0 := fitsNum_canon hrLastC.1
    have hf1 : FitsNum rLastEF.c1 := fitsNum_canon hrLastC.2.1
    have hf2 : FitsNum rLastEF.c2 := fitsNum_canon hrLastC.2.2
    have hf2b : FitsNum (rLastEF.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hrLastC.2.2.1 (by decide))
        (Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide)) (by decide)
    have hf12 : FitsNum (rLastEF.c1 + rLastEF.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P + P * B136) (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide)))
        (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)
    have hfhor : FitsNum ((rLastEF.c1 + rLastEF.c2 * B136) * B136) :=
      fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
        (Int.mul_nonneg (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide))) (by decide))
        (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)) (by decide)
    have hv1Eq : rLastEF.c0 + (rLastEF.c1 + rLastEF.c2 * B136) * B136 = v1 := by
      dsimp [v1, pack17]; have hB2 : B136 * B136 = B272 := by decide
      rw [Int.add_mul, Int.mul_assoc, hB2]; omega
    have hfv1 : FitsNum v1 := packedBound_fitsNum (by decide) hv1B
    have hfv0 : FitsNum v0 := packedBound_fitsNum (by decide) hv0B
    have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    have hfPP1 : FitsNum (P_PACKED + 1) := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + 9 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + 1)))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_over hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [eqsh_b24_eq]
    apply rt_div hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide)) (by decide)
      (by rw [hdiv]; exact fitsNum_small k (by omega))
    rw [hdiv]
    apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small k (by omega)) (by omega)
      (by rw [hshl]; exact hf2k)
    rw [hshl]
    apply rt_toAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [eqsh_b24_eq]
    apply rt_sub hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide))
      (by rw [hsubInit]; exact fitsNum_small (24 * (k - 1)) (by omega))
    rw [hsubInit]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small (24 * (k - 1)) (by omega)) (by omega)
    rw [hrSz]
    apply rt_swap hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_op1Negate hact (by decide) rfl
    apply rt_swap hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv2_fn47_UNP_3X_U64_ALT hact (by decide) rfl hlk47 decode_mv2FnBody_47
      ⟨hcfg, htbl, rfl, rfl, rfl, rLast, _, hrLastSz, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv2_fn26_PACK17_HORNER_PART hact (by decide) rfl hlk26 decode_mv2FnBody_26
      ⟨hcfg, htbl, rfl, rfl, rfl, rLastEF.c1, rLastEF.c2, _, hf1, hf2, hf2b, hf12, hfhor, rfl, rfl⟩
    apply rt_add hcfg hact (by decide) rfl hf0 hfhor (by rw [hv1Eq]; exact hfv1)
    rw [hv1Eq]
    apply rt_dup hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv2_fn59_P_PK hact (by decide) rfl hlk59 decode_mv2FnBody_59 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by decide) rfl hfPP hfPP1
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl hfPP1 hfv1 hfv0
    apply rt_swap hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hrInitC : ∀ i < k - 1, (decodeEF3_24 (rInitRem.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract rBuf 0 (24 * (k - 1)) (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [rInitRem]; rw [hex]; exact hrCanon i (by omega)
  have hwsInit : ∀ w ∈ [v1, v0], PackedBound (2 * PNat) w := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw1 | hw2
    · exact hw1 ▸ hv1B
    · exact hw2 ▸ hv0B
  have hMInit : 2 * PNat + (k - 1 - 1) * PNat ≤ 42 * PNat := by
    have hle : 2 + (k - 1 - 1) ≤ 42 := by omega
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right PNat hle
  have hMain := fn35_outer tx idx cfg fnOut hcfg htbl cs ctrl hact k hk16 rest altOut
    (k - 1) rInitRem [v1, v0] (2 * PNat) (by omega) (Nat.le_refl _) hrInitSz hrInitC
    (by simp) hwsInit hMInit
  have hSpecEq : expandEqRounds (decodeEF3List rInitRem (k - 1)).reverse [v1, v0] =
                 expandEqSpec (decodeEF3List rBuf k) := by
    unfold expandEqSpec
    have hsplit : (decodeEF3List rBuf k).reverse = rLastEF :: (decodeEF3List rInitRem (k - 1)).reverse := by
      have hkEq : k = (k - 1) + 1 := by omega
      have h1 : decodeEF3List rBuf k = decodeEF3List rBuf (k - 1) ++ [rLastEF] := by
        conv => lhs; rw [hkEq]; unfold decodeEF3List
        have he : rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1)) = rLast :=
          congrArg (fun n => rBuf.extract (24 * (k - 1)) (24 * n)) hkEq.symm
        rw [he]
      rw [h1, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact congrArg (List.cons rLastEF) (congrArg List.reverse
        (mv2_decodeEF3List_extract_prefix rBuf (k - 1) (k - 1) (Nat.le_refl _) (by omega)).symm)
    rw [hsplit]
  have hOutLen : ((expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum).length = 2 ^ k := by
    have hcr : ∀ r ∈ decodeEF3List rBuf k, r.canonical := by
      have hgen : ∀ n, n ≤ k → ∀ r ∈ decodeEF3List rBuf n, r.canonical := by
        intro n; induction n with
        | zero => intro _ r hr; cases hr
        | succ m ihm =>
          intro hm r hr; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
          rcases hr with hl | rfl
          · exact ihm (by omega) r hl
          · exact hrCanon m (by omega)
      exact hgen k (Nat.le_refl _)
    rw [List.length_map, (mv2_expandEqSpec_props _ (by rw [mv2_decodeEF3List_length]; omega) hcr).1, mv2_decodeEF3List_length]
  have hPost : RunsTo 5
      { ops := mv2FnOps_35, ip := 70, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_35, ip := mv2FnOps_35.size, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf2k (by rw [← hOutLen]; exact eqsh_removeAt_append_exact _ _ _)
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  rw [hSpecEq] at hMain
  have h2pow : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
    have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    omega
  exact rt_cast_cost (by simp only [List.length_cons, List.length_nil] at hMain ⊢; rw [h2pow] at hMain; omega)
    (runsTo_trans (runsTo_trans hPre hMain) hPost)

/-! ## Section 2: `fn38` (`EXPAND_EQ_BYTES`, 29 B, 27 ops) -/

def mv2FnOps_38 : Array Opcode := #[
  .opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv,
  .opLShiftNum, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke,
  .push .op0 ByteArray.empty, .opFromAltStack, .opBegin, .opToAltStack, .opToAltStack,
  .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opFromAltStack, .opCat,
  .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]

theorem decode_mv2FnBody_38 : decodeBytecode mv2FnBody_38 = some mv2FnOps_38 :=
  decode_of_list_eq mv2FnBody_38 mv2FnOps_38 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Byte-buffer accumulation of `fn38` (`EXPAND_EQ_BYTES`): pops packed elements `[w_0, ..., w_{m-1}]`
    and prepends `encodeEF3_24 (unpack17 w_i)` to `accBuf`, producing the little-endian `24*2^k`-byte
    multilinear equality tensor table. -/
noncomputable def expandEqBytesAcc : List Int → ByteArray → ByteArray
  | [], acc => acc
  | w :: ws, acc => expandEqBytesAcc ws (encodeEF3_24 (unpack17 w) ++ acc)

noncomputable def expandEqBytesSpec (rs : List EF3) : ByteArray :=
  expandEqBytesAcc (expandEqSpec rs) ByteArray.empty

private theorem fn38_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray) :
    ∀ (ws : List Int) (accBuf : ByteArray),
      1 ≤ ws.length → 24 * ws.length + accBuf.size ≤ 10000 →
      (∀ w ∈ ws, PackedBound (42 * PNat) w) →
      RunsTo (52 * ws.length)
        { ops := mv2FnOps_38, ip := 13, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ws.length) :: accBuf :: (ws.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_38, ip := 26, codeSep := cs,
          stack := encodeScriptNum 0 :: expandEqBytesAcc ws accBuf :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk9 := eqsh_lk_small htbl 9 0x09 mv2FnBody_9 (eqsh_enc_small 9 (by decide) (by decide)) mv2FnLookup_9
  have hlk3 := eqsh_lk_small htbl 3 0x03 mv2FnBody_3 (eqsh_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  intro ws
  induction ws with
  | nil => intro _ h1; simp at h1
  | cons w tail ih =>
    intro accBuf _ hsz hwsB
    have hwB : PackedBound (42 * PNat) w := hwsB w (List.Mem.head _)
    obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hwB
    have hle42 : 42 * PNat ≤ 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hunp : unpack17 w = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have hunpC : (unpack17 w).canonical := by
      rw [hunp]
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    let acc' := encodeEF3_24 (unpack17 w) ++ accBuf
    have hpkSz : (encodeEF3_24 (unpack17 w)).size = 24 := encodeEF3_24_size _
    have hacc'Sz : acc'.size = 24 + accBuf.size := by rw [mv2_ba_size_append, hpkSz]
    have hsub1 : Int.ofNat (tail.length + 1) - 1 = Int.ofNat tail.length := by simp only [Int.ofNat_eq_natCast]; omega
    have hBody : RunsTo 51
        { ops := mv2FnOps_38, ip := 13, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (tail.length + 1)) :: accBuf :: encodeScriptNum w :: (tail.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_38, ip := 25, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat tail.length == 0) then 1 else 0) ::
                   encodeScriptNum (Int.ofNat tail.length) :: acc' :: (tail.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 9 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn9_UNPK_SK hact1 (by decide) rfl hlk9 decode_mv2FnBody_9
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, hx0', hx1', hx2', by rw [← hwEq], rfl⟩
      rw [show encodeScriptNum (Int.ofNat x2 % P) :: encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x0 % P) :: (tail.map encodeScriptNum ++ rest) =
               encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: (tail.map encodeScriptNum ++ rest) by rw [hunp]]
      apply rt_smallInt 3 hact1 (by decide) rfl
      apply rt_invoke cert_mv2_fn3_PK_EF hact1 (by decide) rfl hlk3 decode_mv2FnBody_3
        ⟨hcfg, rfl, rfl, rfl, unpack17 w, _, hunpC, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_cat hcfg hact1 (by decide) rfl (by change acc'.size ≤ 10000; rw [hacc'Sz]; simp at hsz; omega)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_1sub hcfg hact1 (by decide) rfl (fitsNum_small (tail.length + 1) (by simp at hsz; omega))
        (by rw [hsub1]; exact fitsNum_small tail.length (by simp at hsz; omega))
      rw [hsub1]
      apply rt_dup hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small tail.length (by simp at hsz; omega))
      exact runsTo_refl _
    simp only [expandEqBytesAcc, List.length_cons, List.map_cons, List.cons_append] at hBody ⊢
    cases tail with
    | nil =>
      have hcond : (Int.ofNat 0 == 0) = true := rfl
      simp only [List.length_nil, hcond, ↓reduceIte] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_38, ip := 25, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum 0 :: acc' :: rest,
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        12 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons w2 tail2 =>
      have hcond : (Int.ofNat (tail2.length + 1) == 0) = false := by simp [BEq.beq]; omega
      simp only [List.length_cons, hcond, Bool.false_eq_true, ↓reduceIte] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_38, ip := 25, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (tail2.length + 1)) :: acc' :: (encodeScriptNum w2 :: tail2.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        12 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hRec := ih acc' (by simp) (by rw [hacc'Sz]; simp at hsz ⊢; omega) (fun u hu => hwsB u (List.Mem.tail _ hu))
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-- **Certified Shipped `mv2FnBody_38` (`EXPAND_EQ_BYTES`, 29 B, 27 ops):**
    Expands `k` canonical `EF3` challenges (`2 ≤ k ≤ 8`) into the `24 * 2^k`-byte
    multilinear equality tensor buffer `expandEqBytesSpec (decodeEF3List rBuf k)`. -/
theorem cert_mv2_fn38_EXPAND_EQ_BYTES :
    FnSpec mv2FnOps_38 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        2 ≤ k ∧ k ≤ 8 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 81 + 115 * (k - 1) + 79 * (2 ^ k - 2) + 52 * 2 ^ k ∧
        sin = rBuf :: rest ∧
        sout = expandEqBytesSpec (decodeEF3List rBuf k) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk2, hk8, hrSz, hrCanon, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk35 := mv2FnLookup_of_hasTable htbl mv2FnLookup_35
  have h2kLe : 2 ^ k ≤ 256 := by have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8; omega
  have hf2k : FitsNum (Int.ofNat (2 ^ k)) := fitsNum_small (2 ^ k) (by omega)
  have hdiv : Int.tdiv (Int.ofNat rBuf.size) (Int.ofNat 24) = Int.ofNat k := by
    rw [hrSz]
    have ht : Int.tdiv (Int.ofNat (24 * k)) (Int.ofNat 24) = Int.ofNat ((24 * k) / 24) := rfl
    rw [ht, Nat.mul_div_right k (by decide)]
  have hshl : Int.ofNat 1 * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ k) := Int.one_mul _
  have hcr : ∀ r ∈ decodeEF3List rBuf k, r.canonical := by
    have hgen : ∀ n, n ≤ k → ∀ r ∈ decodeEF3List rBuf n, r.canonical := by
      intro n; induction n with
      | zero => intro _ r hr; cases hr
      | succ m ihm =>
        intro hm r hr; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
        rcases hr with hl | rfl
        · exact ihm (by omega) r hl
        · exact hrCanon m (by omega)
    exact hgen k (Nat.le_refl _)
  have ⟨hEqLen, hEqB⟩ := mv2_expandEqSpec_props (decodeEF3List rBuf k) (by rw [mv2_decodeEF3List_length]; omega) hcr
  rw [mv2_decodeEF3List_length] at hEqLen hEqB
  have hPre : RunsTo (13 + (67 + 115 * (k - 1) + 79 * (2 ^ k - 2)))
      { ops := mv2FnOps_38, ip := 0, codeSep := cs, stack := rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_38, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (expandEqSpec (decodeEF3List rBuf k)).length) ::
                 ByteArray.empty :: ((expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest),
        altStack := altOut, controlStack := .loop 12 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hEqLen]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (67 + 115 * (k - 1) + 79 * (2 ^ k - 2)) + (1 + (1 + 1)))))))))))) (by omega)
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_over hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [eqsh_b24_eq]
    apply rt_div hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide)) (by decide)
      (by rw [hdiv]; exact fitsNum_small k (by omega))
    rw [hdiv]
    apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small k (by omega)) (by omega)
      (by rw [hshl]; exact hf2k)
    rw [hshl]
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv2_fn35_EXPAND_EQ hact (by decide) rfl hlk35 decode_mv2FnBody_35
      ⟨hcfg, htbl, rfl, rfl, k, rBuf, rest, hk2, by omega, hrSz, hrCanon, rfl, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop := fn38_loop tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut
    (expandEqSpec (decodeEF3List rBuf k)) ByteArray.empty
    (by rw [hEqLen]; have := Nat.one_le_pow k 2 (by decide); omega)
    (by rw [hEqLen]; change 24 * 2 ^ k + 0 ≤ 10000; omega)
    (fun w hw => packedBound_mono (by have : (k + 1) * PNat ≤ 42 * PNat := Nat.mul_le_mul_right PNat (by omega); omega) (hEqB w hw))
  have hPost : RunsTo 1
      { ops := mv2FnOps_38, ip := 26, codeSep := cs,
        stack := encodeScriptNum 0 :: expandEqBytesSpec (decodeEF3List rBuf k) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_38, ip := mv2FnOps_38.size, codeSep := cs,
        stack := expandEqBytesSpec (decodeEF3List rBuf k) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_drop hact (by decide) rfl; exact runsTo_refl _
  exact rt_cast_cost (by rw [hEqLen]; omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 3: `fn79` (`EVAL_SHIFT_T`, 175 B, 119 ops) -/

private def mv2FnOps_79_c0 : Array Opcode := #[
  .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opToAltStack, .opSwap,
  .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opSmallInt 4, .opInvoke,
  .opFromAltStack, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke,
  .opSmallInt 3, .opInvoke, .opToAltStack,
  .push (.direct 24) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
  .push (.direct 24) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]),
  .opBegin, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
  .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack,
  .opSmallInt 3, .opPick, .opSmallInt 4, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 4, .opInvoke,
  .opSmallInt 6, .opPick, .opSmallInt 4, .opInvoke]
private def mv2FnOps_79_b0 : List UInt8 :=
  [0x02, 0x90, 0x00, 0x7f, 0x6b, 0x7c, 0x02, 0x90, 0x00, 0x7f, 0x54, 0x8a, 0x6c, 0x54, 0x8a, 0x01,
   0x24, 0x8a, 0x53, 0x8a, 0x6b, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x18, 0x01,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x65, 0x52, 0x7a, 0x01, 0x18, 0x7f, 0x6b, 0x53, 0x7a,
   0x01, 0x18, 0x7f, 0x6b, 0x53, 0x79, 0x54, 0x8a, 0x54, 0x79, 0x54, 0x8a, 0x56, 0x79, 0x54, 0x8a]

private def mv2FnOps_79_c1 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 1, .opInvoke,
  .opSmallInt 5, .opPick, .opSmallInt 4, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 4, .opInvoke,
  .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 4, .opInvoke,
  .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3, .opInvoke,
  .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 4, .opInvoke,
  .opSmallInt 1, .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 4, .opInvoke]
private def mv2FnOps_79_b1 : List UInt8 :=
  [0x01, 0x24, 0x8a, 0x51, 0x8a, 0x55, 0x79, 0x54, 0x8a, 0x57, 0x79, 0x54, 0x8a, 0x56, 0x8a, 0x51,
   0x8a, 0x56, 0x79, 0x54, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x54, 0x8a, 0x55,
   0x7a, 0x54, 0x8a, 0x51, 0x8a, 0x54, 0x7a, 0x54, 0x8a]

private def mv2FnOps_79_c2 : Array Opcode := #[
  .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke,
  .opRot, .opDrop, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opToAltStack,
  .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opFromAltStack, .opUntil,
  .opSmallInt 4, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke,
  .opSmallInt 2, .opInvoke, .opFromAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 1, .opInvoke,
  .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop]
private def mv2FnOps_79_b2 : List UInt8 :=
  [0x56, 0x8a, 0x51, 0x8a, 0x53, 0x8a, 0x7b, 0x75, 0x6c, 0x6c, 0x82, 0x91, 0x6b, 0x53, 0x7a, 0x53,
   0x7a, 0x6c, 0x66, 0x54, 0x8a, 0x53, 0x7a, 0x54, 0x8a, 0x52, 0x8a, 0x6c, 0x54, 0x8a, 0x51, 0x8a,
   0x54, 0x7a, 0x75, 0x53, 0x7a, 0x75]

def mv2FnOps_79 : Array Opcode := mv2FnOps_79_c0 ++ mv2FnOps_79_c1 ++ mv2FnOps_79_c2

set_option maxRecDepth 40000 in
theorem decode_mv2FnBody_79 : decodeBytecode mv2FnBody_79 = some mv2FnOps_79 := by
  apply decode_of_chunks_eq mv2FnBody_79 mv2FnOps_79
    [mv2FnOps_79_b0, mv2FnOps_79_b1, mv2FnOps_79_b2] [mv2FnOps_79_c0, mv2FnOps_79_c1, mv2FnOps_79_c2]
  · decide
  · simp only [mv2FnOps_79, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private theorem ef3_eqFactor_eq_ef3EqBit (a b : EF3) : EF3.eqFactor a b = ef3EqBit a b := by
  unfold EF3.eqFactor ef3EqBit ef3OneMinus; rfl

private theorem ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [Int.add_comm]

private theorem ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul
  have h0 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) = b.c0 * a.c0 + 7 * (b.c1 * a.c2 + b.c2 * a.c1) := by
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  have h1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) = b.c0 * a.c1 + b.c1 * a.c0 + 7 * (b.c2 * a.c2) := by
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.add_comm (b.c1 * a.c0), Int.mul_comm a.c2 b.c2]
  have h2 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := by
    calc a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
        = b.c2 * a.c0 + b.c1 * a.c1 + b.c0 * a.c2 := by rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]
      _ = b.c0 * a.c2 + (b.c2 * a.c0 + b.c1 * a.c1) := Int.add_comm _ _
      _ = b.c0 * a.c2 + (b.c1 * a.c1 + b.c2 * a.c0) := by rw [Int.add_comm (b.c2 * a.c0)]
      _ = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := (Int.add_assoc _ _ _).symm
  rw [h0, h1, h2]

private theorem encodeEF3_24_zero :
    encodeEF3_24 EF3.zero = ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  decide

private theorem encodeEF3_24_one :
    encodeEF3_24 EF3.one = ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  decide

private theorem fn79_decodeEF3List_head (bs : ByteArray) (n : Nat) (hsz : bs.size = 24 * (n + 1)) :
    decodeEF3List bs (n + 1) = decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) n := by
  induction n generalizing bs with
  | zero => simp [decodeEF3List]
  | succ m ih =>
    have hpre := mv2_decodeEF3List_extract_prefix bs (m + 1) (m + 1) (Nat.le_refl _) (by omega)
    have hih := ih (bs.extract 0 (24 * (m + 1))) (by rw [ba_size_extract _ 0 _ (by omega)]; omega)
    rw [hpre] at hih
    have hsubSz : (bs.extract 0 (24 * (m + 1))).size = 24 * (m + 1) := by rw [ba_size_extract _ 0 _ (by omega)]; omega
    rw [hsubSz] at hih
    change decodeEF3List bs (m + 1) ++ [decodeEF3_24 (bs.extract (24 * (m + 1)) (24 * (m + 1 + 1)))] =
           decodeEF3_24 (bs.extract 0 24) ::
             (decodeEF3List (bs.extract 24 bs.size) m ++
               [decodeEF3_24 ((bs.extract 24 bs.size).extract (24 * m) (24 * (m + 1)))])
    rw [hih, List.cons_append]
    have hhd : (bs.extract 0 (24 * (m + 1))).extract 0 24 = bs.extract 0 24 := by
      have h1 := ba_extract_extract bs 0 (24 * (m + 1)) 0 24 (by omega) (by omega); simpa using h1
    have htl1 : decodeEF3List ((bs.extract 0 (24 * (m + 1))).extract 24 (24 * (m + 1))) m =
                decodeEF3List (bs.extract 24 bs.size) m := by
      have htl := mv2_decodeEF3List_extract_prefix (bs.extract 24 bs.size) m m (Nat.le_refl _)
        (by rw [ba_size_extract _ 24 _ (by omega)]; omega)
      have hex : (bs.extract 0 (24 * (m + 1))).extract 24 (24 * (m + 1)) =
                 (bs.extract 24 bs.size).extract 0 (24 * m) := by
        have ha := ba_extract_extract bs 0 (24 * (m + 1)) 24 (24 * m) (by omega) (by omega)
        have hb := ba_extract_extract bs 24 bs.size 0 (24 * m) (by omega) (by omega)
        rw [show 24 + 24 * m = 24 * (m + 1) by omega] at ha
        rw [show 0 + 24 * m = 24 * m by omega, show 24 + 0 = 24 by omega, show 24 + 24 * m = 24 * (m + 1) by omega] at hb
        rw [ha, hb]
      rw [hex]; exact htl
    have htl2 : bs.extract (24 * (m + 1)) (24 * (m + 1 + 1)) =
                (bs.extract 24 bs.size).extract (24 * m) (24 * (m + 1)) := by
      have hb := ba_extract_extract bs 24 bs.size (24 * m) 24 (by omega) (by omega)
      rw [show 24 * m + 24 = 24 * (m + 1) by omega, show 24 + 24 * m = 24 * (m + 1) by omega,
          show 24 * (m + 1) + 24 = 24 * (m + 1 + 1) by omega] at hb
      exact hb.symm
    rw [hhd, htl1, htl2]

set_option maxRecDepth 80000 in
private theorem fn79_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray) :
    ∀ (n : Nat) (rBuf yBuf : ByteArray) (acc carry : EF3),
      1 ≤ n → n ≤ 6 → rBuf.size = 24 * n → yBuf.size = 24 * n →
      acc.canonical → carry.canonical →
      (∀ i < n, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < n, (decodeEF3_24 (yBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let (accF, carryF) := shiftTLoop (decodeEF3List rBuf n) (decodeEF3List yBuf n) acc carry
      RunsTo (721 * n)
        { ops := mv2FnOps_79, ip := 19, codeSep := cs,
          stack := encodeEF3_24 carry :: encodeEF3_24 acc :: rBuf :: yBuf :: rest,
          altStack := altOut, controlStack := .loop 18 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_79, ip := 100, codeSep := cs,
          stack := encodeEF3_24 carryF :: encodeEF3_24 accF :: ByteArray.empty :: ByteArray.empty :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 18 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk4 := eqsh_lk_small htbl 4 0x04 mv2FnBody_4 (eqsh_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk36 := mv2FnLookup_of_hasTable htbl mv2FnLookup_36
  have hlk1 := eqsh_lk_small htbl 1 0x01 mv2FnBody_1 (eqsh_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk6 := eqsh_lk_small htbl 6 0x06 mv2FnBody_6 (eqsh_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk2 := eqsh_lk_small htbl 2 0x02 mv2FnBody_2 (eqsh_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk3 := eqsh_lk_small htbl 3 0x03 mv2FnBody_3 (eqsh_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  intro n
  induction n with
  | zero => intro _ _ _ _ h1; omega
  | succ m ih =>
    intro rBuf yBuf acc carry _ hm hrSz hySz hacc hcarry hrC hyC
    let r0Bs := rBuf.extract 0 24; let rRem := rBuf.extract 24 rBuf.size
    let y0Bs := yBuf.extract 0 24; let yRem := yBuf.extract 24 yBuf.size
    let r0 := decodeEF3_24 r0Bs; let y0 := decodeEF3_24 y0Bs
    have hr0Sz : r0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hy0Sz : y0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hrSz]; omega
    have hyRemSz : yRem.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hySz]; omega
    have hr0C : r0.canonical := hrC 0 (by omega)
    have hy0C : y0.canonical := hyC 0 (by omega)
    let acc' := (shiftTStep acc carry r0 y0).1
    let carry' := (shiftTStep acc carry r0 y0).2
    have hacc'C : acc'.canonical := mv2_ef3_add_canon _ _
    have hcarry'C : carry'.canonical := mv2_ef3_mul_canon _ _
    have hBody : RunsTo 720
        { ops := mv2FnOps_79, ip := 19, codeSep := cs,
          stack := encodeEF3_24 carry :: encodeEF3_24 acc :: rBuf :: yBuf :: rest,
          altStack := altOut, controlStack := .loop 18 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_79, ip := 99, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   encodeEF3_24 carry' :: encodeEF3_24 acc' :: rRem :: yRem :: rest,
          altStack := altOut, controlStack := .loop 18 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      -- Split body into 3 crisp sub-segments (ops 19..44, 45..66, 67..98)
      have hA : RunsTo 236
          { ops := mv2FnOps_79, ip := 19, codeSep := cs,
            stack := encodeEF3_24 carry :: encodeEF3_24 acc :: rBuf :: yBuf :: rest,
            altStack := altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_79, ip := 45, codeSep := cs,
            stack := encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c2 ::
                     encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c1 ::
                     encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c0 ::
                     y0Bs :: r0Bs :: encodeEF3_24 carry :: encodeEF3_24 acc :: rest,
            altStack := yRem :: rRem :: altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 98 + (1 + (1 + 46 + 0)))))))))))))))))))))))))) (by decide)
        apply rt_smallInt 2 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 2 (by decide)) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        rw [eqsh_b24_eq]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        rw [eqsh_b24_eq]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 acc, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 acc hacc]⟩
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, r0Bs, _, hr0Sz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, y0Bs, _, hy0Sz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv2_fn36_EQ_STEP hact1 (by decide) rfl hlk36 decode_mv2FnBody_36
          ⟨hcfg, htbl, rfl, rfl, rfl, r0, y0, _, hr0C, hy0C, rfl, rfl⟩
        rw [ef3_eqFactor_eq_ef3EqBit]
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
          ⟨hcfg, htbl, rfl, rfl, rfl, acc, ef3EqBit r0 y0, _, hacc, mv2_ef3_add_canon _ _, rfl, rfl⟩
        exact runsTo_refl _
      have hB : RunsTo 245
          { ops := mv2FnOps_79, ip := 45, codeSep := cs,
            stack := encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c2 ::
                     encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c1 ::
                     encodeScriptNum (EF3.mul acc (ef3EqBit r0 y0)).c0 ::
                     y0Bs :: r0Bs :: encodeEF3_24 carry :: encodeEF3_24 acc :: rest,
            altStack := yRem :: rRem :: altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_79, ip := 67, codeSep := cs,
            stack := encodeEF3_24 acc' :: y0Bs :: r0Bs :: encodeEF3_24 carry :: encodeEF3_24 acc :: rest,
            altStack := yRem :: rRem :: altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 20 + 0)))))))))))))))))))))) (by decide)
        apply rt_smallInt 5 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 carry, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 carry hcarry]⟩
        apply rt_smallInt 7 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 7 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, r0Bs, _, hr0Sz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn6_ONE_M hact1 (by decide) rfl hlk6 decode_mv2FnBody_6
          ⟨hcfg, htbl, rfl, rfl, rfl, r0, _, hr0C, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
          ⟨hcfg, htbl, rfl, rfl, rfl, carry, ef3OneMinus r0, _, hcarry, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, y0Bs, _, hy0Sz, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
          ⟨hcfg, htbl, rfl, rfl, rfl, EF3.mul carry (ef3OneMinus r0), y0, _, mv2_ef3_mul_canon _ _, hy0C, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn2_ADDE hact1 (by decide) rfl hlk2 decode_mv2FnBody_2
          ⟨hcfg, rfl, rfl, rfl, EF3.mul acc (ef3EqBit r0 y0), EF3.mul (EF3.mul carry (ef3OneMinus r0)) y0, _,
           mv2_ef3_mul_canon _ _, mv2_ef3_mul_canon _ _, rfl, rfl⟩
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn3_PK_EF hact1 (by decide) rfl hlk3 decode_mv2FnBody_3
          ⟨hcfg, rfl, rfl, rfl, acc', _, hacc'C, rfl, rfl⟩
        exact runsTo_refl _
      have hC : RunsTo 239
          { ops := mv2FnOps_79, ip := 67, codeSep := cs,
            stack := encodeEF3_24 acc' :: y0Bs :: r0Bs :: encodeEF3_24 carry :: encodeEF3_24 acc :: rest,
            altStack := yRem :: rRem :: altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_79, ip := 99, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeEF3_24 carry' :: encodeEF3_24 acc' :: rRem :: yRem :: rest,
            altStack := altOut, controlStack := .loop 18 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))) (by decide)
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 carry, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 carry hcarry]⟩
        apply rt_smallInt 5 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, r0Bs, _, hr0Sz, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
          ⟨hcfg, htbl, rfl, rfl, rfl, carry, r0, _, hcarry, hr0C, rfl, rfl⟩
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by decide) rfl hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, y0Bs, _, hy0Sz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn6_ONE_M hact1 (by decide) rfl hlk6 decode_mv2FnBody_6
          ⟨hcfg, htbl, rfl, rfl, rfl, y0, _, hy0C, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by decide) rfl hlk1 decode_mv2FnBody_1
          ⟨hcfg, htbl, rfl, rfl, rfl, EF3.mul carry r0, ef3OneMinus y0, _, mv2_ef3_mul_canon _ _, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_invoke cert_mv2_fn3_PK_EF hact1 (by decide) rfl hlk3 decode_mv2FnBody_3
          ⟨hcfg, rfl, rfl, rfl, carry', _, hcarry'C, rfl, rfl⟩
        apply rt_rot hact1 (by decide) rfl
        apply rt_drop hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_size hact1 (by decide) rfl
        have hrRemSz' : (rBuf.extract 24 rBuf.size).data.size = 24 * m := hrRemSz
        rw [hrRemSz']
        apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hA hB) hC)
    rw [fn79_decodeEF3List_head rBuf m hrSz, fn79_decodeEF3List_head yBuf m hySz]
    simp only [shiftTLoop]
    cases m with
    | zero =>
      have hrE : rRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change rRem.size = 0; rw [hrRemSz]
        · intro i hi; change i < rRem.size at hi; omega
      have hyE : yRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change yRem.size = 0; rw [hyRemSz]
        · intro i hi; change i < yRem.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, hrE, hyE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv2FnOps_79, ip := 99, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeEF3_24 carry' :: encodeEF3_24 acc' :: ByteArray.empty :: ByteArray.empty :: rest,
          altStack := altOut, controlStack := .loop 18 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        18 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv2FnOps_79, ip := 99, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeEF3_24 carry' :: encodeEF3_24 acc' :: rRem :: yRem :: rest,
          altStack := altOut, controlStack := .loop 18 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        18 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hrRemC : ∀ i < m' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract rBuf 24 rBuf.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [rRem]; rw [hex]; exact hrC (i + 1) (by omega)
      have hyRemC : ∀ i < m' + 1, (decodeEF3_24 (yRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract yBuf 24 yBuf.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [yRem]; rw [hex]; exact hyC (i + 1) (by omega)
      have hRec := ih rRem yRem acc' carry' (by omega) (by omega) hrRemSz hyRemSz hacc'C hcarry'C hrRemC hyRemC
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-- **Certified Shipped `mv2FnBody_79` (`EVAL_SHIFT_T`, 175 B, 119 ops):**
    Evaluates the 6-bit cyclic shift multilinear polynomial × `eq(r[6], y[6])` on
    two 7-element canonical `EF3` coordinate vectors (`168 B` each), matching `evalMinivmShiftTSpec`. -/
theorem cert_mv2_fn79_EVAL_SHIFT_T :
    FnSpec mv2FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 4654 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (rBuf yBuf : ByteArray) (rest : List ByteArray),
        rBuf.size = 168 ∧ yBuf.size = 168 ∧
        (∀ i < 7, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (yBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let res := evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7)
        sin = yBuf :: rBuf :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, rBuf, yBuf, rest, hrSz, hySz, hrC, hyC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk4 := eqsh_lk_small htbl 4 0x04 mv2FnBody_4 (eqsh_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk36 := mv2FnLookup_of_hasTable htbl mv2FnLookup_36
  have hlk3 := eqsh_lk_small htbl 3 0x03 mv2FnBody_3 (eqsh_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk2 := eqsh_lk_small htbl 2 0x02 mv2FnBody_2 (eqsh_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk1 := eqsh_lk_small htbl 1 0x01 mv2FnBody_1 (eqsh_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  let rLo := rBuf.extract 0 144; let r6Bs := rBuf.extract 144 168
  let yLo := yBuf.extract 0 144; let y6Bs := yBuf.extract 144 168
  let r6 := decodeEF3_24 r6Bs; let y6 := decodeEF3_24 y6Bs
  let eq6 := ef3EqBit r6 y6
  have hrLoSz : rLo.size = 144 := by rw [ba_size_extract _ 0 144 (by omega), hrSz]; decide
  have hyLoSz : yLo.size = 144 := by rw [ba_size_extract _ 0 144 (by omega), hySz]; decide
  have hr6Sz : r6Bs.size = 24 := by rw [ba_size_extract _ 144 168 (by omega), hrSz]; decide
  have hy6Sz : y6Bs.size = 24 := by rw [ba_size_extract _ 144 168 (by omega), hySz]; decide
  have hr6C : r6.canonical := hrC 6 (by decide)
  have hy6C : y6.canonical := hyC 6 (by decide)
  have heq6C : eq6.canonical := mv2_ef3_add_canon _ _
  have hPre : RunsTo 181
      { ops := mv2FnOps_79, ip := 0, codeSep := cs, stack := yBuf :: rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_79, ip := 19, codeSep := cs,
        stack := encodeEF3_24 EF3.one :: encodeEF3_24 EF3.zero :: rLo :: yLo :: rest,
        altStack := encodeEF3_24 eq6 :: altOut, controlStack := .loop 18 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + 22 + (1 + (1 + 98 + (1 + (1 + 20 + (1 + (1 + (1 + 1)))))))))))))))))) (by decide)
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [eqsh_b144_eq]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 144 (by decide)) (by omega)
    rw [hySz]
    apply rt_toAlt hact (by decide) rfl
    apply rt_swap hact (by decide) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [eqsh_b144_eq]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 144 (by decide)) (by omega)
    rw [hrSz]
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
      ⟨hcfg, htbl, rfl, rfl, rfl, r6Bs, _, hr6Sz, rfl, rfl⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
      ⟨hcfg, htbl, rfl, rfl, rfl, y6Bs, _, hy6Sz, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv2_fn36_EQ_STEP hact (by decide) rfl hlk36 decode_mv2FnBody_36
      ⟨hcfg, htbl, rfl, rfl, rfl, r6, y6, _, hr6C, hy6C, rfl, rfl⟩
    rw [ef3_eqFactor_eq_ef3EqBit]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by decide) rfl hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, eq6, _, heq6C, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 24) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeEF3_24_zero]
    apply rt_push (.direct 24) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeEF3_24_one]
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hrLoC : ∀ i < 6, (decodeEF3_24 (rLo.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract rBuf 0 144 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [rLo]; rw [hex]; exact hrC i (by omega)
  have hyLoC : ∀ i < 6, (decodeEF3_24 (yLo.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract yBuf 0 144 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [yLo]; rw [hex]; exact hyC i (by omega)
  have h1C : EF3.one.canonical := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hLoop := fn79_loop tx idx cfg fnOut hcfg htbl cs ctrl hact rest (encodeEF3_24 eq6 :: altOut)
    6 rLo yLo EF3.zero EF3.one (by decide) (by decide) hrLoSz hyLoSz mv2_ef3_zero_canon h1C hrLoC hyLoC
  let accF := (shiftTLoop (decodeEF3List rLo 6) (decodeEF3List yLo 6) EF3.zero EF3.one).1
  let carryF := (shiftTLoop (decodeEF3List rLo 6) (decodeEF3List yLo 6) EF3.zero EF3.one).2
  have hloopCan : ∀ l1 l2 a c, a.canonical → c.canonical →
      (shiftTLoop l1 l2 a c).1.canonical ∧ (shiftTLoop l1 l2 a c).2.canonical := by
    intro l1; induction l1 with
    | nil => intro _ a c ha hc; exact ⟨ha, hc⟩
    | cons x xs ih =>
      intro l2 a c ha hc; cases l2 with
      | nil => exact ⟨ha, hc⟩
      | cons y ys => exact ih ys _ _ (mv2_ef3_add_canon _ _) (mv2_ef3_mul_canon _ _)
  have ⟨haccFC, hcarryFC⟩ := hloopCan (decodeEF3List rLo 6) (decodeEF3List yLo 6) EF3.zero EF3.one mv2_ef3_zero_canon h1C
  have hPost : RunsTo 147
      { ops := mv2FnOps_79, ip := 100, codeSep := cs,
        stack := encodeEF3_24 carryF :: encodeEF3_24 accF :: ByteArray.empty :: ByteArray.empty :: rest,
        altStack := encodeEF3_24 eq6 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_79, ip := mv2FnOps_79.size, codeSep := cs,
        stack := encodeScriptNum (EF3.mul (EF3.add carryF accF) eq6).c2 ::
                 encodeScriptNum (EF3.mul (EF3.add carryF accF) eq6).c1 ::
                 encodeScriptNum (EF3.mul (EF3.add carryF accF) eq6).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 16 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))) (by decide)
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 carryF, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 carryF hcarryFC]⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 accF, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 accF haccFC]⟩
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn2_ADDE hact (by decide) rfl hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, carryF, accF, _, hcarryFC, haccFC, rfl, rfl⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn4_UNPF_FAST hact (by decide) rfl hlk4 decode_mv2FnBody_4
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 eq6, _, encodeEF3_24_size _, rfl, by rw [decodeEF3_24_encodeEF3_24 eq6 heq6C]⟩
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_invoke cert_mv2_fn1_MULE hact (by decide) rfl hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.add carryF accF, eq6, _, mv2_ef3_add_canon _ _, heq6C, rfl, rfl⟩
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  have hSpecEq : EF3.mul (EF3.add carryF accF) eq6 =
                 evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7) := by
    have htakeR : (decodeEF3List rBuf 7).take 6 = decodeEF3List rLo 6 := by
      have h7 : decodeEF3List rBuf 7 = decodeEF3List rBuf 6 ++ [r6] := rfl
      rw [h7, List.take_left' (mv2_decodeEF3List_length rBuf 6)]
      exact (mv2_decodeEF3List_extract_prefix rBuf 6 6 (Nat.le_refl _) (by omega)).symm
    have htakeY : (decodeEF3List yBuf 7).take 6 = decodeEF3List yLo 6 := by
      have h7 : decodeEF3List yBuf 7 = decodeEF3List yBuf 6 ++ [y6] := rfl
      rw [h7, List.take_left' (mv2_decodeEF3List_length yBuf 6)]
      exact (mv2_decodeEF3List_extract_prefix yBuf 6 6 (Nat.le_refl _) (by omega)).symm
    have hgetR : ef3Get (decodeEF3List rBuf 7) 6 = r6 := by
      unfold ef3Get
      have h7 : decodeEF3List rBuf 7 = decodeEF3List rBuf 6 ++ [r6] := rfl
      rw [h7, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [mv2_decodeEF3List_length]; exact Nat.le_refl _),
          mv2_decodeEF3List_length]; rfl
    have hgetY : ef3Get (decodeEF3List yBuf 7) 6 = y6 := by
      unfold ef3Get
      have h7 : decodeEF3List yBuf 7 = decodeEF3List yBuf 6 ++ [y6] := rfl
      rw [h7, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [mv2_decodeEF3List_length]; exact Nat.le_refl _),
          mv2_decodeEF3List_length]; rfl
    unfold evalMinivmShiftTSpec
    rw [htakeR, htakeY, hgetR, hgetY, ef3_add_comm carryF accF, ef3_mul_comm]
  rw [hSpecEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.MiniVmV2Cert
