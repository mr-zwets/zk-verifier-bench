import CashVM.HoareStep
import CashVM.WhirD13V2Spec

/-!
# CashVM.WhirD13V2CertSmall

Direct zero-`sorry` Lean 4 bytecode certification (Part 5) of **7 leaf & mid-level
orchestrator `OP_DEFINE` functions** extracted directly from the exact shipped
`9,528`-byte `whir-m1-d13-v2/code/blob1.hex`:

- `97`  (`MK_POW`, 43 B, 38 ops) — radix-16 window power-table builder
- `103` (`PACK_FP`, 64 B, 50 ops) — 128-element (`3,072 B`) final polynomial 17B-slot Kronecker packer
- `95`  (`SC_DEG2`, 143 B, 138 ops) — full multi-round degree-2 sumcheck loop + optional PoW
- `76`  (`SC_DEG2_WRAP`, 15 B, 14 ops) — 6-ROLL caller wrapper invoking `SC_DEG2` (`95`)
- `51`  (`EXPAND_EQ`, 88 B, 77 ops) — multilinear equality tensor `eq(r, ·)` expansion in 17B Kronecker form
- `115` (`EVAL_FINAL_MLE`, 119 B, 105 ops) — 128-element final polynomial multilinear evaluation
- `105` (`SQZ_Q_VERIFY`, 150 B, 141 ops) — Fiat-Shamir query index deduplication & bitmask verification

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

set_option maxRecDepth 2000

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-! ## Shared Helpers -/

private theorem encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem padScriptNum_one_9 :
    padScriptNum (encodeScriptNum 1) 9 = some (ByteArray.mk (encodeNatFixed 9 1).toArray) := by
  have h1 : encodeScriptNum 1 = ByteArray.mk #[1] :=
    encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h1]
  unfold padScriptNum padScriptNumBytes
  simp only [Option.map_eq_some_iff]
  refine ⟨[1, 0, 0, 0, 0, 0, 0, 0, 0], by decide, ?_⟩
  apply ba_ext; decide

private theorem encodeScriptNum_768 : encodeScriptNum (Int.ofNat 768) = ByteArray.mk #[0x00, 0x03] :=
  encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem encodeScriptNum_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem ef3_mul_comm_v2 (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul
  have h0 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) = b.c0 * a.c0 + 7 * (b.c1 * a.c2 + b.c2 * a.c1) := by
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  have h1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) = b.c0 * a.c1 + b.c1 * a.c0 + 7 * (b.c2 * a.c2) := by
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.add_comm (b.c1 * a.c0), Int.mul_comm a.c2 b.c2]
  have h2 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := by
    rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]; omega
  rw [h0, h1, h2]

private theorem ba_extract_append_left' (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.take_left]

private theorem ba_extract_append_right' (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by
    change a.data.size ≤ (a ++ b).data.size; rw [ba_data_append, Array.size_append]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.drop_left]
  apply List.take_of_length_le
  change b.data.size ≤ (a ++ b).data.size - a.data.size
  rw [ba_data_append, Array.size_append]; omega

private theorem ba_size_append' (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]

private theorem fpCanon_mul_mod (a b : Int) : FpCanon ((a * b) % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem ofNat_succ_sub_one (m : Nat) : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem mkPowIter_add (m n : Nat) (val step : Int) (tbl : ByteArray) :
    mkPowIter (m + n) val step tbl =
      let (v1, t1) := mkPowIter m val step tbl
      mkPowIter n v1 step t1 := by
  induction m generalizing val tbl with
  | zero => simp [mkPowIter]
  | succ k ih =>
    simp only [Nat.succ_add, mkPowIter]
    exact ih _ _

private theorem mkPowIter_props (m : Nat) (val step : Int) (tbl : ByteArray)
    (hval : FpCanon val) :
    FpCanon (mkPowIter m val step tbl).1 ∧ (mkPowIter m val step tbl).2.size = tbl.size + 9 * m := by
  induction m generalizing val tbl with
  | zero => exact ⟨hval, by simp [mkPowIter]⟩
  | succ k ih =>
    simp only [mkPowIter, mkPowStep]
    have hv' : FpCanon ((val * step) % P) := fpCanon_mul_mod val step
    have hrec := ih ((val * step) % P) (tbl ++ ByteArray.mk (encodeNatFixed 9 val.toNat).toArray) hv'
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2, ba_size_append']
    have hent : (ByteArray.mk (encodeNatFixed 9 val.toNat).toArray).size = 9 := by
      change (encodeNatFixed 9 val.toNat).toArray.size = 9
      rw [List.size_toArray]; exact encodeNatFixed_length 9 val.toNat
    rw [hent]; omega

/-! ## Section 1: `v2FnBody_97` (`MK_POW`, 43 B, 38 ops) -/

def v2FnOps_97 : Array Opcode :=
  #[
    .opToAltStack, .opBegin, .opSmallInt 1, .opSmallInt 9, .opNum2Bin, .opOver,
    .opSmallInt 3, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]),
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]),
    .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot,
    .opUntil, .opFromAltStack, .opDrop, .opRot, .opDrop, .opFromAltStack,
    .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opDrop,
    .opFromAltStack, .opDrop
  ]

theorem decode_v2FnBody_97 : decodeBytecode v2FnBody_97 = some v2FnOps_97 :=
  decode_of_list_eq v2FnBody_97 v2FnOps_97 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_97 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x61]) = some v2FnBody_97 := rfl

/-- **Certified `v2FnBody_97` (`MK_POW`, 43 B, 38 ops):** builds `n ≥ 1` radix-16 window
    power tables (`144 B` each = `16 × 9 B`) via nested `OP_BEGIN..OP_UNTIL` loops composing
    `3 × 5 = 15` calls to `MK_POW_ENTRY` (`fn 38`) per window! -/
theorem cert_v2_fn97_MK_POW :
    FnSpec v2FnOps_97 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (step : Int) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 64 ∧ FpCanon step ∧
        cost = 5 + 245 * n ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest ∧
        sout = mkPowTablesSpec n step ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, step, rest, hn1, hn64, hstep, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk38 := v2FnLookup_of_hasTable htbl v2FnLookup_38
  have hact1 : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 8 false :: .loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hInner : ∀ (k : Nat) (val s : Int) (tbl : ByteArray) (rStack rAlt : List ByteArray),
      1 ≤ k → k ≤ 3 → FpCanon val → FpCanon s → tbl.size + 45 * k ≤ 10000 →
      RunsTo (76 * k)
        { ops := v2FnOps_97, ip := 9, codeSep := cs,
          stack := encodeScriptNum val :: tbl :: encodeScriptNum s :: rStack,
          altStack := encodeScriptNum (Int.ofNat k) :: rAlt,
          controlStack := .loop 8 false :: .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_97, ip := 25, codeSep := cs,
          stack := encodeScriptNum (mkPowIter (5 * k) val s tbl).1 ::
                   (mkPowIter (5 * k) val s tbl).2 :: encodeScriptNum s :: rStack,
          altStack := encodeScriptNum 0 :: rAlt,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ hk; omega
    | succ m ih =>
      intro val s tbl rStack rAlt _ hm hval hs hsz
      let p1 := mkPowStep val s tbl
      let p2 := mkPowStep p1.1 s p1.2
      let p3 := mkPowStep p2.1 s p2.2
      let p4 := mkPowStep p3.1 s p3.2
      let p5 := mkPowStep p4.1 s p4.2
      have hp1 : FpCanon p1.1 := fpCanon_mul_mod val s
      have hp2 : FpCanon p2.1 := fpCanon_mul_mod p1.1 s
      have hp3 : FpCanon p3.1 := fpCanon_mul_mod p2.1 s
      have hp4 : FpCanon p4.1 := fpCanon_mul_mod p3.1 s
      have hp5 : FpCanon p5.1 := fpCanon_mul_mod p4.1 s
      have heSz : ∀ x : Nat, (ByteArray.mk (encodeNatFixed 9 x).toArray).size = 9 := fun x => by
        change (encodeNatFixed 9 x).toArray.size = 9; rw [List.size_toArray]; exact encodeNatFixed_length 9 x
      have hs1 : p1.2.size = tbl.size + 9 := by dsimp [p1, mkPowStep]; rw [ba_size_append', heSz]
      have hs2 : p2.2.size = tbl.size + 18 := by dsimp [p2, mkPowStep]; rw [ba_size_append', hs1, heSz]
      have hs3 : p3.2.size = tbl.size + 27 := by dsimp [p3, mkPowStep]; rw [ba_size_append', hs2, heSz]
      have hs4 : p4.2.size = tbl.size + 36 := by dsimp [p4, mkPowStep]; rw [ba_size_append', hs3, heSz]
      have hs5 : p5.2.size = tbl.size + 45 := by dsimp [p5, mkPowStep]; rw [ba_size_append', hs4, heSz]
      have hbody : RunsTo 75
          { ops := v2FnOps_97, ip := 9, codeSep := cs,
            stack := encodeScriptNum val :: tbl :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat (m + 1)) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_97, ip := 24, codeSep := cs,
            stack := encodeBool (m == 0) :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat m) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 12 + (1 + (1 + 12 + (1 + (1 + 12 + (1 + (1 + 12 + (1 + (1 + 12 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn38_MK_POW_ENTRY hact2 (by decide) rfl hlk38 decode_v2FnBody_38
          ⟨hcfg, rfl, rfl, rfl, val, s, tbl, rStack, hval, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn38_MK_POW_ENTRY hact2 (by decide) rfl hlk38 decode_v2FnBody_38
          ⟨hcfg, rfl, rfl, rfl, p1.1, s, p1.2, rStack, hp1, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn38_MK_POW_ENTRY hact2 (by decide) rfl hlk38 decode_v2FnBody_38
          ⟨hcfg, rfl, rfl, rfl, p2.1, s, p2.2, rStack, hp2, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn38_MK_POW_ENTRY hact2 (by decide) rfl hlk38 decode_v2FnBody_38
          ⟨hcfg, rfl, rfl, rfl, p3.1, s, p3.2, rStack, hp3, hs, by omega, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn38_MK_POW_ENTRY hact2 (by decide) rfl hlk38 decode_v2FnBody_38
          ⟨hcfg, rfl, rfl, rfl, p4.1, s, p4.2, rStack, hp4, hs, by omega, rfl, rfl⟩
        apply rt_fromAlt hact2 (by decide) rfl
        apply rt_1sub hcfg hact2 (by decide) rfl (fitsNum_small (m + 1) (by omega))
          (by rw [ofNat_succ_sub_one]; exact fitsNum_small m (by omega))
        rw [ofNat_succ_sub_one]
        apply rt_dup hact2 (by decide) rfl
        apply rt_toAlt hact2 (by decide) rfl
        apply rt_not hcfg hact2 (by decide) rfl (fitsNum_small m (by omega))
        rw [encodeNotInt_nat m]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hunt := runsTo_until_exit
          { ops := v2FnOps_97, ip := 24, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum 0 :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          8 (.loop 1 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
        exact rt_cast_cost (by omega) (runsTo_trans hbody hunt)
      | succ m' =>
        have hunt := runsTo_until_continue
          { ops := v2FnOps_97, ip := 24, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum p5.1 :: p5.2 :: encodeScriptNum s :: rStack,
            altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: rAlt,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          8 (.loop 1 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
        have hrec := ih p5.1 s p5.2 rStack rAlt (by omega) (by omega) hp5 hs (by omega)
        have hiter : mkPowIter (5 * (m' + 1 + 1)) val s tbl = mkPowIter (5 * (m' + 1)) p5.1 s p5.2 := by
          rw [show 5 * (m' + 1 + 1) = 5 + 5 * (m' + 1) by omega, mkPowIter_add]; rfl
        rw [hiter]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hbody hunt) hrec)
  have hOuter : ∀ (k : Nat) (s : Int) (acc : List ByteArray),
      1 ≤ k → k ≤ 64 → FpCanon s →
      RunsTo (245 * k)
        { ops := v2FnOps_97, ip := 2, codeSep := cs,
          stack := encodeScriptNum s :: (acc ++ rest),
          altStack := encodeScriptNum (Int.ofNat k) :: altOut,
          controlStack := .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_97, ip := 35, codeSep := cs,
          stack := encodeScriptNum (mkPowTablesAux k s acc).1 :: ((mkPowTablesAux k s acc).2 ++ rest),
          altStack := encodeScriptNum 0 :: altOut,
          controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro s acc _ hm hs
      let w := mkPowWindow s
      have hwCanon : FpCanon w.1 := (mkPowIter_props 15 s s _ hs).1
      have hpre : RunsTo 7
          { ops := v2FnOps_97, ip := 2, codeSep := cs,
            stack := encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_97, ip := 9, codeSep := cs,
            stack := encodeScriptNum s :: ByteArray.mk (encodeNatFixed 9 1).toArray :: encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum 3 :: encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 8 false :: .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
        apply rt_smallInt 1 hact1 (by decide) rfl
        apply rt_smallInt 9 hact1 (by decide) rfl
        apply rt_num2bin hcfg hact1 (by decide) rfl (fitsNum_small 9 (by decide)) (by decide) (fitsNum_small 1 (by decide)) padScriptNum_one_9
        apply rt_over hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_toAlt hact1 (by decide) rfl
        exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
      have hmid := hInner 3 s s (ByteArray.mk (encodeNatFixed 9 1).toArray) (acc ++ rest)
        (encodeScriptNum (Int.ofNat (m + 1)) :: altOut) (by decide) (by decide) hs hs (by decide)
      have hpost : RunsTo 9
          { ops := v2FnOps_97, ip := 25, codeSep := cs,
            stack := encodeScriptNum w.1 :: w.2 :: encodeScriptNum s :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (m + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_97, ip := 34, codeSep := cs,
            stack := encodeBool (m == 0) :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat m) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_drop hact1 (by decide) rfl
        apply rt_rot hact1 (by decide) rfl
        apply rt_drop hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_1sub hcfg hact1 (by decide) rfl (fitsNum_small (m + 1) (by omega))
          (by rw [ofNat_succ_sub_one]; exact fitsNum_small m (by omega))
        rw [ofNat_succ_sub_one]
        apply rt_dup hact1 (by decide) rfl
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small m (by omega))
        rw [encodeNotInt_nat m]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hunt := runsTo_until_exit
          { ops := v2FnOps_97, ip := 34, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum 0 :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans hpre hmid) hpost) hunt)
      | succ m' =>
        have hunt := runsTo_until_continue
          { ops := v2FnOps_97, ip := 34, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum w.1 :: w.2 :: (acc ++ rest),
            altStack := encodeScriptNum (Int.ofNat (m' + 1)) :: altOut,
            controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        have hrec := ih w.1 (w.2 :: acc) (by omega) (by omega) hwCanon
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hpre hmid) hpost) hunt) hrec)
  have hStart : RunsTo 2
      { ops := v2FnOps_97, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_97, ip := 2, codeSep := cs,
        stack := encodeScriptNum step :: ([] ++ rest),
        altStack := encodeScriptNum (Int.ofNat n) :: altOut,
        controlStack := .loop 1 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hMain := hOuter n step [] hn1 hn64 hstep
  have hEnd : RunsTo 3
      { ops := v2FnOps_97, ip := 35, codeSep := cs,
        stack := encodeScriptNum (mkPowTablesAux n step []).1 :: (mkPowTablesSpec n step ++ rest),
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_97, ip := 38, codeSep := cs,
        stack := mkPowTablesSpec n step ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStart hMain) hEnd)

/-! ## Section 2: `v2FnBody_103` (`PACK_FP`, 64 B, 50 ops) -/

def v2FnOps_103 : Array Opcode :=
  #[
    .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit,
    .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 4, .opToAltStack,
    .opBegin, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opBegin,
    .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x31]),
    .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke,
    .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x31]),
    .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop,
    .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil,
    .opFromAltStack, .opDrop
  ]

theorem decode_v2FnBody_103 : decodeBytecode v2FnBody_103 = some v2FnOps_103 :=
  decode_of_list_eq v2FnBody_103 v2FnOps_103 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_103 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x67]) = some v2FnBody_103 := rfl

private theorem packFpSlice_add (bs : ByteArray) (off a b : Nat) :
    packFpSlice bs off (a + b) = packFpSlice bs (off + 24 * a) b ++ packFpSlice bs off a := by
  induction b with
  | zero => simp [packFpSlice]
  | succ m ih =>
    have h1 : off + 24 * (a + m) = off + 24 * a + 24 * m := by omega
    have h2 : off + 24 * (a + m + 1) = off + 24 * a + 24 * (m + 1) := by omega
    change pack17 (decodeEF3_24 (bs.extract (off + 24 * (a + m)) (off + 24 * (a + m + 1)))) :: packFpSlice bs off (a + m) =
           pack17 (decodeEF3_24 (bs.extract (off + 24 * a + 24 * m) (off + 24 * a + 24 * (m + 1)))) ::
             (packFpSlice bs (off + 24 * a) m ++ packFpSlice bs off a)
    rw [h1, h2, ih]

private theorem packFpSlice_extract (bs : ByteArray) (s e off n : Nat)
    (h1 : s + off + 24 * n ≤ e) (_h2 : e ≤ bs.size) :
    packFpSlice (bs.extract s e) off n = packFpSlice bs (s + off) n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [packFpSlice]
    rw [ih (by omega)]
    have hex : (bs.extract s e).extract (off + 24 * m) (off + 24 * (m + 1)) =
               bs.extract (s + off + 24 * m) (s + off + 24 * (m + 1)) := by
      have h := ba_extract_extract bs s e (off + 24 * m) 24 (by omega) (by omega)
      have ha1 : off + 24 * m + 24 = off + 24 * (m + 1) := by omega
      have ha2 : s + (off + 24 * m) = s + off + 24 * m := by omega
      have ha3 : s + (off + 24 * m) + 24 = s + off + 24 * (m + 1) := by omega
      rw [ha1, ha2] at h
      have ha4 : s + off + 24 * m + 24 = s + off + 24 * (m + 1) := by omega
      rw [ha4] at h
      exact h
    rw [hex]

/-- **Certified `v2FnBody_103` (`PACK_FP`, 64 B, 50 ops):** packs all `128` 24-byte `EF3`
    coefficients of `fp` (`3,072 B = 4 × 768 B`) into 17B-slot Kronecker integers
    `packFpSpec fp = [pack17(fp[127]), ..., pack17(fp[0])]`! -/
theorem cert_v2_fn103_PACK_FP :
    FnSpec v2FnOps_103 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 2847 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (fp : ByteArray) (rest : List ByteArray),
        fp.size = 3072 ∧
        sin = fp :: rest ∧
        sout = (packFpSpec fp).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, fp, rest, hfpSz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk49 := v2FnLookup_of_hasTable htbl v2FnLookup_49
  have hact1 : executionIsActive (.loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 17 false :: .loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf24 := fitsNum_small 24 (by decide)
  have hf96 := fitsNum_small 96 (by decide)
  have hf768 := fitsNum_small 768 (by decide)
  have hInner : ∀ (k : Nat) (chunk : ByteArray) (rStack rAlt : List ByteArray),
      1 ≤ k → k ≤ 8 → chunk.size = 96 * k →
      RunsTo (87 * k)
        { ops := v2FnOps_103, ip := 18, codeSep := cs,
          stack := chunk :: rStack, altStack := rAlt,
          controlStack := .loop 17 false :: .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_103, ip := 41, codeSep := cs,
          stack := ByteArray.empty :: ((packFpSlice chunk 0 (4 * k)).map encodeScriptNum ++ rStack),
          altStack := rAlt,
          controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro chunk rStack rAlt _ hm hsz
      let b96 := chunk.extract 0 96
      let tail := chunk.extract 96 chunk.size
      have hb96Sz : b96.size = 96 := by rw [ba_size_extract chunk 0 96 (by omega), hsz]; omega
      have htailSz : tail.size = 96 * m := by rw [ba_size_extract chunk 96 chunk.size (by omega), hsz]; omega
      let e0 := b96.extract 0 24
      let r1 := b96.extract 24 96
      let e1 := r1.extract 0 24
      let r2 := r1.extract 24 72
      let e2 := r2.extract 0 24
      let e3 := r2.extract 24 48
      have he0Sz : e0.size = 24 := by rw [ba_size_extract b96 0 24 (by omega), hb96Sz]; decide
      have hr1Sz : r1.size = 72 := by rw [ba_size_extract b96 24 96 (by omega), hb96Sz]; decide
      have he1Sz : e1.size = 24 := by rw [ba_size_extract r1 0 24 (by omega), hr1Sz]; decide
      have hr2Sz : r2.size = 48 := by rw [ba_size_extract r1 24 72 (by omega), hr1Sz]; decide
      have he2Sz : e2.size = 24 := by rw [ba_size_extract r2 0 24 (by omega), hr2Sz]; decide
      have he3Sz : e3.size = 24 := by rw [ba_size_extract r2 24 48 (by omega), hr2Sz]; decide
      have hstep : RunsTo 86
          { ops := v2FnOps_103, ip := 18, codeSep := cs,
            stack := chunk :: rStack, altStack := rAlt,
            controlStack := .loop 17 false :: .loop 12 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_103, ip := 40, codeSep := cs,
            stack := encodeBool (tail.size == 0) :: tail ::
                     encodeScriptNum (pack17 (decodeEF3_24 e3)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e2)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e1)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack,
            altStack := rAlt,
            controlStack := .loop 17 false :: .loop 12 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + 16 + (1 + (1 + (1 + 0)))))))))))))))))))))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_96]
        apply rt_split hcfg hact2 (by decide) rfl hf96 (by omega)
        apply rt_toAlt hact2 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_24]
        apply rt_split hcfg hact2 (by decide) rfl hf24 (by change 24 ≤ b96.size; omega)
        rw [show b96.size = 96 from hb96Sz]
        apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn49_SWAP_PK24_TO_17 hact2 (by decide) rfl hlk49 decode_v2FnBody_49
          ⟨hcfg, rfl, rfl, rfl, r1, e0, rStack, he0Sz, rfl, rfl⟩
        apply rt_swap hact2 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_24]
        apply rt_split hcfg hact2 (by decide) rfl hf24 (by change 24 ≤ r1.size; omega)
        rw [show r1.size = 72 from hr1Sz]
        apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn49_SWAP_PK24_TO_17 hact2 (by decide) rfl hlk49 decode_v2FnBody_49
          ⟨hcfg, rfl, rfl, rfl, r2, e1, encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack, he1Sz, rfl, rfl⟩
        apply rt_swap hact2 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_24]
        apply rt_split hcfg hact2 (by decide) rfl hf24 (by change 24 ≤ r2.size; omega)
        rw [show r2.size = 48 from hr2Sz]
        apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn49_SWAP_PK24_TO_17 hact2 (by decide) rfl hlk49 decode_v2FnBody_49
          ⟨hcfg, rfl, rfl, rfl, e3, e2, encodeScriptNum (pack17 (decodeEF3_24 e1)) :: encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack, he2Sz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn49_SWAP_PK24_TO_17 hact2 (by decide) rfl hlk49 decode_v2FnBody_49
          ⟨hcfg, rfl, rfl, rfl, encodeScriptNum (pack17 (decodeEF3_24 e2)), e3, encodeScriptNum (pack17 (decodeEF3_24 e1)) :: encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack, he3Sz, rfl, rfl⟩
        apply rt_fromAlt hact2 (by decide) rfl
        apply rt_size hact2 (by decide) rfl
        apply rt_not hcfg hact2 (by decide) rfl (fitsNum_small tail.size (by omega))
        rw [encodeNotInt_nat]
        exact runsTo_refl _
      have he0Eq : e0 = chunk.extract 0 24 := ba_extract_extract chunk 0 96 0 24 (by decide) (by omega)
      have he1Eq : e1 = chunk.extract 24 48 := by
        dsimp [e1, r1]; rw [ba_extract_extract b96 24 96 0 24 (by decide) (by omega)]
        exact ba_extract_extract chunk 0 96 24 24 (by decide) (by omega)
      have he2Eq : e2 = chunk.extract 48 72 := by
        dsimp [e2, r2, r1]
        rw [ba_extract_extract r1 24 72 0 24 (by decide) (by omega)]
        rw [ba_extract_extract b96 24 96 24 24 (by decide) (by omega)]
        exact ba_extract_extract chunk 0 96 48 24 (by decide) (by omega)
      have he3Eq : e3 = chunk.extract 72 96 := by
        dsimp [e3, r2, r1]
        rw [ba_extract_extract r1 24 72 24 24 (by decide) (by omega)]
        rw [ba_extract_extract b96 24 96 48 24 (by decide) (by omega)]
        exact ba_extract_extract chunk 0 96 72 24 (by decide) (by omega)
      have h4eq : [encodeScriptNum (pack17 (decodeEF3_24 e3)),
                   encodeScriptNum (pack17 (decodeEF3_24 e2)),
                   encodeScriptNum (pack17 (decodeEF3_24 e1)),
                   encodeScriptNum (pack17 (decodeEF3_24 e0))] =
                  (packFpSlice chunk 0 4).map encodeScriptNum := by
        simp [packFpSlice, he0Eq, he1Eq, he2Eq, he3Eq]
      cases m with
      | zero =>
        have htailEmpty : tail = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change tail.size = 0; rw [htailSz]
          · intro i hi; change i < tail.size at hi; omega
        have hbeq : (tail.size == 0) = true := by rw [htailSz]; rfl
        rw [hbeq, htailEmpty] at hstep
        have hcons : encodeScriptNum (pack17 (decodeEF3_24 e3)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e2)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e1)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack =
                     (packFpSlice chunk 0 4).map encodeScriptNum ++ rStack := by
          rw [← h4eq]; rfl
        rw [hcons] at hstep
        refine rt_cast_cost (c1 := 86 + 1) (by omega) (runsTo_trans hstep ?_)
        exact runsTo_until_exit _ 17 (.loop 12 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
      | succ m' =>
        have hbeq : (tail.size == 0) = false := by rw [htailSz]; simp [BEq.beq]
        rw [hbeq] at hstep
        let rStack' := (packFpSlice chunk 0 4).map encodeScriptNum ++ rStack
        have hcons : encodeScriptNum (pack17 (decodeEF3_24 e3)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e2)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e1)) ::
                     encodeScriptNum (pack17 (decodeEF3_24 e0)) :: rStack = rStack' := by
          dsimp [rStack']; rw [← h4eq]; rfl
        rw [hcons] at hstep
        have hrec := ih tail rStack' rAlt (by omega) (by omega) htailSz
        have hslice : packFpSlice chunk 0 (4 * (m' + 1 + 1)) =
                      packFpSlice tail 0 (4 * (m' + 1)) ++ packFpSlice chunk 0 4 := by
          rw [show 4 * (m' + 1 + 1) = 4 + 4 * (m' + 1) by omega, packFpSlice_add]
          have htEq : packFpSlice tail 0 (4 * (m' + 1)) = packFpSlice chunk (0 + 24 * 4) (4 * (m' + 1)) := by
            have h := packFpSlice_extract chunk 96 chunk.size 0 (4 * (m' + 1)) (by omega) (Nat.le_refl _)
            simpa [tail] using h
          rw [htEq]
        rw [hslice, List.map_append, List.append_assoc]
        refine rt_cast_cost (c1 := 86 + 1 + 87 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hstep ?_) hrec)
        exact runsTo_until_continue _ 17 (.loop 12 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
  let c0 := fp.extract 0 768
  let r1 := fp.extract 768 3072
  let c1 := r1.extract 0 768
  let r2 := r1.extract 768 2304
  let c2 := r2.extract 0 768
  let c3 := r2.extract 768 1536
  have hc0Sz : c0.size = 768 := by rw [ba_size_extract fp 0 768 (by decide), hfpSz]; decide
  have hr1Sz : r1.size = 2304 := by rw [ba_size_extract fp 768 3072 (by decide), hfpSz]; decide
  have hc1Sz : c1.size = 768 := by rw [ba_size_extract r1 0 768 (by decide), hr1Sz]; decide
  have hr2Sz : r2.size = 1536 := by rw [ba_size_extract r1 768 2304 (by decide), hr1Sz]; decide
  have hc2Sz : c2.size = 768 := by rw [ba_size_extract r2 0 768 (by decide), hr2Sz]; decide
  have hc3Sz : c3.size = 768 := by rw [ba_size_extract r2 768 1536 (by decide), hr2Sz]; decide
  have hc1Eq : c1 = fp.extract 768 1536 := ba_extract_extract fp 768 3072 0 768 (by decide) (by omega)
  have hc2Eq : c2 = fp.extract 1536 2304 := by
    dsimp [c2, r2, r1]; rw [ba_extract_extract r1 768 2304 0 768 (by decide) (by omega)]
    exact ba_extract_extract fp 768 3072 768 768 (by decide) (by omega)
  have hc3Eq : c3 = fp.extract 2304 3072 := by
    dsimp [c3, r2, r1]; rw [ba_extract_extract r1 768 2304 768 768 (by decide) (by omega)]
    exact ba_extract_extract fp 768 3072 1536 768 (by decide) (by omega)
  have hPre : RunsTo 13
      { ops := v2FnOps_103, ip := 0, codeSep := cs, stack := fp :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_103, ip := 13, codeSep := cs, stack := rest,
        altStack := encodeScriptNum 4 :: c0 :: c1 :: c2 :: c3 :: altOut,
        controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))) (by decide)
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_768]
    apply rt_split hcfg hact (by decide) rfl hf768 (by omega)
    rw [hfpSz]
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_768]
    apply rt_split hcfg hact (by decide) rfl hf768 (by change 768 ≤ r1.size; omega)
    rw [show r1.size = 2304 from hr1Sz]
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_768]
    apply rt_split hcfg hact (by decide) rfl hf768 (by change 768 ≤ r2.size; omega)
    rw [show r2.size = 1536 from hr2Sz]
    apply rt_toAlt hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hQuarter : ∀ (remCnt : Nat) (ch : ByteArray) (rStack rAlt : List ByteArray),
      ch.size = 768 → remCnt ≤ 3 →
      RunsTo 707
        { ops := v2FnOps_103, ip := 13, codeSep := cs,
          stack := rStack,
          altStack := encodeScriptNum (Int.ofNat (remCnt + 1)) :: ch :: rAlt,
          controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_103, ip := 47, codeSep := cs,
          stack := encodeBool (remCnt == 0) :: ((packFpSlice ch 0 32).map encodeScriptNum ++ rStack),
          altStack := encodeScriptNum (Int.ofNat remCnt) :: rAlt,
          controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro remCnt ch rStack rAlt hchSz hrem
    have hq0 : RunsTo 5
        { ops := v2FnOps_103, ip := 13, codeSep := cs, stack := rStack,
          altStack := encodeScriptNum (Int.ofNat (remCnt + 1)) :: ch :: rAlt,
          controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_103, ip := 18, codeSep := cs, stack := ch :: rStack,
          altStack := encodeScriptNum (Int.ofNat (remCnt + 1)) :: rAlt,
          controlStack := .loop 17 false :: .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 1)))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hq1 := hInner 8 ch rStack (encodeScriptNum (Int.ofNat (remCnt + 1)) :: rAlt) (by decide) (by decide) hchSz
    have hq2 : RunsTo 6
        { ops := v2FnOps_103, ip := 41, codeSep := cs,
          stack := ByteArray.empty :: ((packFpSlice ch 0 32).map encodeScriptNum ++ rStack),
          altStack := encodeScriptNum (Int.ofNat (remCnt + 1)) :: rAlt,
          controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_103, ip := 47, codeSep := cs,
          stack := encodeBool (remCnt == 0) :: ((packFpSlice ch 0 32).map encodeScriptNum ++ rStack),
          altStack := encodeScriptNum (Int.ofNat remCnt) :: rAlt,
          controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
      apply rt_drop hact1 (by decide) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_1sub hcfg hact1 (by decide) rfl (fitsNum_small (remCnt + 1) (by omega))
        (by rw [ofNat_succ_sub_one]; exact fitsNum_small remCnt (by omega))
      rw [ofNat_succ_sub_one]
      apply rt_dup hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small remCnt (by omega))
      rw [encodeNotInt_nat remCnt]
      exact runsTo_refl _
    exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hq0 hq1) hq2)
  let s1 := (packFpSlice c0 0 32).map encodeScriptNum ++ rest
  let s2 := (packFpSlice c1 0 32).map encodeScriptNum ++ s1
  let s3 := (packFpSlice c2 0 32).map encodeScriptNum ++ s2
  have hQ0 := runsTo_trans (hQuarter 3 c0 rest (c1 :: c2 :: c3 :: altOut) hc0Sz (by decide))
    (runsTo_until_continue _ 12 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide))
  have hQ1 := runsTo_trans (hQuarter 2 c1 s1 (c2 :: c3 :: altOut) hc1Sz (by decide))
    (runsTo_until_continue _ 12 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide))
  have hQ2 := runsTo_trans (hQuarter 1 c2 s2 (c3 :: altOut) hc2Sz (by decide))
    (runsTo_until_continue _ 12 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide))
  have hQ3 := runsTo_trans (hQuarter 0 c3 s3 altOut hc3Sz (by decide))
    (runsTo_until_exit _ 12 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide))
  have hPost : RunsTo 2
      { ops := v2FnOps_103, ip := 48, codeSep := cs,
        stack := (packFpSlice c3 0 32).map encodeScriptNum ++
                 ((packFpSlice c2 0 32).map encodeScriptNum ++
                  ((packFpSlice c1 0 32).map encodeScriptNum ++
                   ((packFpSlice c0 0 32).map encodeScriptNum ++ rest))),
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_103, ip := 50, codeSep := cs,
        stack := (packFpSpec fp).map encodeScriptNum ++ rest,
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hpack : packFpSlice c3 0 32 ++ packFpSlice c2 0 32 ++ packFpSlice c1 0 32 ++ packFpSlice c0 0 32 = packFpSpec fp := by
      unfold packFpSpec
      rw [show (128 : Nat) = 96 + 32 by decide, packFpSlice_add,
          show (96 : Nat) = 64 + 32 by decide, packFpSlice_add,
          show (64 : Nat) = 32 + 32 by decide, packFpSlice_add]
      rw [hc3Eq, hc2Eq, hc1Eq]
      dsimp [c0]
      rw [packFpSlice_extract fp 2304 3072 0 32 (by decide) (by omega),
          packFpSlice_extract fp 1536 2304 0 32 (by decide) (by omega),
          packFpSlice_extract fp 768 1536 0 32 (by decide) (by omega),
          packFpSlice_extract fp 0 768 0 32 (by decide) (by omega)]
      simp [List.append_assoc]
    have hstk : (packFpSlice c3 0 32).map encodeScriptNum ++
                ((packFpSlice c2 0 32).map encodeScriptNum ++
                 ((packFpSlice c1 0 32).map encodeScriptNum ++
                  ((packFpSlice c0 0 32).map encodeScriptNum ++ rest))) =
                (packFpSpec fp).map encodeScriptNum ++ rest := by
      rw [← hpack]; simp [List.map_append, List.append_assoc]
    rw [hstk]
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre hQ0) hQ1) hQ2) hQ3) hPost)

/-! ## Section 3: `v2FnBody_95` (`SC_DEG2`, 143 B, 138 ops) & `v2FnBody_76` (`SC_DEG2_WRAP`, 15 B, 14 ops) -/

def v2FnOps_95 : Array Opcode :=
  #[
    .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]),
    .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2,
    .opPick, .opCat, .opSha256, .opSmallInt 7, .opPick, .opIf,
    .opSwap, .opSmallInt 8, .opSplit, .opRot, .opRot, .opSmallInt 8,
    .opPick, .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opSmallInt 2, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack,
    .opToAltStack, .opToAltStack, .opToAltStack, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
    .opSmallInt 5, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 5, .opInvoke,
    .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .opSmallInt 8, .opPick,
    .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opPick, .opSmallInt 2,
    .opPick, .opSmallInt 2, .opPick, .opToAltStack, .opToAltStack, .opToAltStack,
    .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll,
    .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5,
    .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5,
    .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5,
    .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 6,
    .opRoll, .opDrop, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack
  ]

set_option maxRecDepth 20000 in
theorem decode_v2FnBody_95 : decodeBytecode v2FnBody_95 = some v2FnOps_95 :=
  decode_of_list_eq v2FnBody_95 v2FnOps_95 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_95 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5f]) = some v2FnBody_95 := rfl

set_option maxRecDepth 4000 in
/-- Phase 2 of one `SC_DEG2` round (ops `45..113`): decomposed into 4 short chunks (`≤ 18 ops` each)
    so elaboration stays instantaneous with zero recursion-depth issues. -/
private theorem scDeg2_round_phase (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (claim r : EF3) (fs' msgRem msg48 : ByteArray) (rest altRest : List ByteArray)
    (hclaimC : claim.canonical) (hrC : r.canonical) (hmsgSz : msg48.size = 48)
    (hp0C : (decodeEF3_24 (msg48.extract 0 24)).canonical)
    (hp2C : (decodeEF3_24 (msg48.extract 24 48)).canonical) :
    let claim' := scDeg2RoundSpec claim (decodeEF3_24 (msg48.extract 0 24)) (decodeEF3_24 (msg48.extract 24 48)) r
    RunsTo 304
      { ops := v2FnOps_95, ip := 45, codeSep := cs,
        stack := fs' :: msgRem :: msg48 ::
                 encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest,
        altStack := encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altRest,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 113, codeSep := cs,
        stack := encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
                 fs' :: msgRem :: rest,
        altStack := altRest,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro claim'
  let b0 := msg48.extract 0 24; let b2 := msg48.extract 24 48
  let p0 := decodeEF3_24 b0; let p2 := decodeEF3_24 b2
  let twoP0 := EF3.add p0 p0; let t1 := EF3.sub claim twoP0; let p1 := EF3.sub t1 p2
  let rp2 := EF3.mul r p2; let mid := EF3.add p1 rp2; let midr := EF3.mul mid r
  let clOut := EF3.add p0 midr
  have hclEq : clOut = claim' := by
    dsimp only [clOut, midr, mid, rp2, p1, t1, twoP0, claim', scDeg2RoundSpec]
    rw [ef3_mul_comm_v2 mid r]
  have hb0Sz : b0.size = 24 := by rw [ba_size_extract msg48 0 24 (by decide), hmsgSz]; decide
  have hb2Sz : b2.size = 24 := by rw [ba_size_extract msg48 24 48 (by decide), hmsgSz]; decide
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf10 := fitsNum_small 10 (by decide); have hf11 := fitsNum_small 11 (by decide)
  have hf24 := fitsNum_small 24 (by decide)
  let baseR := fs' :: msgRem :: rest
  let p0p2Base := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                  encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: baseR
  let clStk := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: p0p2Base
  let p1Stk := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: p0p2Base
  let rP1Stk := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1Stk
  let altR := encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altRest
  -- Chunk A: ops 45..60 (15 ops, cost 63) -> unpack p2, p0 and roll claim to top
  have hA : RunsTo 63
      { ops := v2FnOps_95, ip := 45, codeSep := cs,
        stack := fs' :: msgRem :: msg48 :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest,
        altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 60, codeSep := cs,
        stack := clStk, altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_rot hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_24]
    apply rt_split hcfg hact (by decide) rfl hf24 (by omega)
    rw [hmsgSz]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by decide) rfl hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, b2, _, hb2Sz, hp2C, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf3 rfl
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_v2_fn5_UNP_EF hact (by decide) rfl hlk5 decode_v2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, b0, _, hb0Sz, hp0C, rfl, rfl⟩
    apply rt_smallInt 10 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf10 rfl
    apply rt_smallInt 10 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf10 rfl
    apply rt_smallInt 10 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf10 rfl
    exact runsTo_refl _
  -- Chunk B: ops 60..76 (16 ops, cost 56) -> compute twoP0 = p0 + p0, t1 = claim - twoP0
  have hB : RunsTo 56
      { ops := v2FnOps_95, ip := 60, codeSep := cs,
        stack := clStk, altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 76, codeSep := cs,
        stack := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: p0p2Base,
        altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + 24 + 0)))))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf5 rfl
    apply rt_smallInt 5 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf5 rfl
    apply rt_smallInt 5 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf5 rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_invoke cert_v2_fn1_ADDE hact (by decide) rfl hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, p0, p0, _, hp0C, hp0C, rfl, rfl⟩
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_invoke cert_v2_fn8_SUBE hact (by decide) rfl hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, claim, twoP0, _, hclaimC, EF3.add_canonical _ _, rfl, rfl⟩
    exact runsTo_refl _
  -- Chunk C: ops 76..96 (20 ops, cost 44) -> compute p1 = t1 - p2, pop+copy r onto altstack
  have hC : RunsTo 44
      { ops := v2FnOps_95, ip := 76, codeSep := cs,
        stack := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: p0p2Base,
        altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 96, codeSep := cs,
        stack := rP1Stk, altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf8 rfl
    apply rt_smallInt 8 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf8 rfl
    apply rt_smallInt 8 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf8 rfl
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_invoke cert_v2_fn8_SUBE hact (by decide) rfl hlk8 decode_v2FnBody_8
      ⟨hcfg, rfl, rfl, rfl, t1, p2, _, EF3.sub_canonical _ _, hp2C, rfl, rfl⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_smallInt 2 hact (by decide) rfl; apply rt_pick hcfg hact (by decide) rfl hf2 rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_refl _
  -- Chunk D: ops 96..113 (17 ops, cost 141) -> Horner p0 + r*(p1 + r*p2)
  have hD : RunsTo 141
      { ops := v2FnOps_95, ip := 96, codeSep := cs,
        stack := rP1Stk, altStack := altR, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 113, codeSep := cs,
        stack := encodeScriptNum clOut.c2 :: encodeScriptNum clOut.c1 :: encodeScriptNum clOut.c0 :: baseR,
        altStack := altRest, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 16 + 0))))))))))))))))) (by decide)
    apply rt_smallInt 11 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf11 rfl
    apply rt_smallInt 11 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf11 rfl
    apply rt_smallInt 11 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf11 rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by decide) rfl hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, r, p2, _, hrC, hp2C, rfl, rfl⟩
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_invoke cert_v2_fn1_ADDE hact (by decide) rfl hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, p1, rp2, _, EF3.sub_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by decide) rfl hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, mid, r, _, EF3.add_canonical _ _, hrC, rfl, rfl⟩
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_invoke cert_v2_fn1_ADDE hact (by decide) rfl hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, p0, midr, _, hp0C, EF3.mul_canonical _ _, rfl, rfl⟩
    exact runsTo_refl _
  rw [← hclEq]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) hD)

set_option maxRecDepth 4000 in
/-- **Certified `v2FnBody_95` (`SC_DEG2`, 143 B, 138 ops):** full multi-round degree-2
    sumcheck loop with Fiat-Shamir observe, optional `CHK_POW` (`fn 92`) when `thresh ≠ 0`,
    canonical `SQZ_EF` (`fn 41`), packed challenge accumulation, and `scDeg2RoundSpec` algebra! -/
theorem cert_v2_fn95_SC_DEG2 :
    FnSpec v2FnOps_95 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (thresh : Int) (ws : List ScDeg2RoundWitness) (st tailMsg : ByteArray)
        (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ FitsNum thresh ∧
        st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := scDeg2Run thresh ws st claim ByteArray.empty
        ok ∧ cost = 10 + runCost ∧
        sin = encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (scDeg2Stream thresh ws ++ tailMsg) ::
              encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh :: rest ∧
        sout = chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, thresh, ws, st, tailMsg, claim, rest, hlen1, hlen64, hthFit, hstSz, hclC, hok, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hactL : executionIsActive (.loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk92 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x5c]) = some v2FnBody_92 from rfl)
  have hlk41 := v2FnLookup_of_hasTable htbl v2FnLookup_41
  have hlk2  := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hf2 := fitsNum_small 2 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf6 := fitsNum_small 6 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf48 := fitsNum_small 48 (by decide)
  have hLoop : ∀ (ws' : List ScDeg2RoundWitness) (st0 ch0 : ByteArray) (cl0 : EF3),
      1 ≤ ws'.length → ws'.length ≤ 64 → st0.size ≤ 64 → cl0.canonical →
      let (ok, (stF, clF, chF), rCost) := scDeg2Run thresh ws' st0 cl0 ch0
      ok →
      RunsTo rCost
        { ops := v2FnOps_95, ip := 3, codeSep := cs,
          stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                   st0 :: (scDeg2Stream thresh ws' ++ tailMsg) ::
                   encodeScriptNum (Int.ofNat ws'.length) :: encodeScriptNum thresh :: rest,
          altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_95, ip := 131, codeSep := cs,
          stack := encodeScriptNum clF.c2 :: encodeScriptNum clF.c1 :: encodeScriptNum clF.c0 ::
                   stF :: tailMsg :: encodeScriptNum 0 :: encodeScriptNum thresh :: rest,
          altStack := chF :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro ws'
    induction ws' with
    | nil => intro _ _ _ h1; simp at h1
    | cons w rem ih =>
      intro st0 ch0 cl0 _ hlen hst0Sz hcl0C hok'
      rcases hok' with ⟨⟨hm48, hp0C, hp2C, hpow, hsqz, hchSz⟩, hokRem⟩
      let stObs := obsSpec st0 w.msg48
      let stPow := if thresh = 0 then stObs else chkPowNext stObs w.nonce8
      let r := (sqzEfIter w.sqzK stPow).2
      let st1 := (sqzEfIter w.sqzK stPow).1
      let ch1 := ch0 ++ encodeEF3_24 r
      let p0 := decodeEF3_24 (w.msg48.extract 0 24)
      let p2 := decodeEF3_24 (w.msg48.extract 24 48)
      let cl1 := scDeg2RoundSpec cl0 p0 p2 r
      have hrC : r.canonical := sqzEfIter_canonical w.sqzK stPow hsqz
      have hstObsSz : stObs.size = 32 := sha256_size _
      have hstPowSz : stPow.size = 32 := by
        dsimp [stPow]; split
        · exact hstObsSz
        · exact sha256_size _
      have hst1Sz : st1.size ≤ 64 := by
        have hsqzSz : ∀ (k : Nat) (s : ByteArray), (sqzEfIter k s).1.size = 32 := by
          intro k
          induction k with
          | zero => intro s; exact sha256_size _
          | succ m ih => intro s; exact ih _
        have h := hsqzSz w.sqzK stPow
        change (sqzEfIter w.sqzK stPow).1.size ≤ 64; omega
      let msgAfter48 := (if thresh = 0 then ByteArray.empty else w.nonce8) ++ (scDeg2Stream thresh rem ++ tailMsg)
      have hstreamEq : scDeg2Stream thresh (w :: rem) ++ tailMsg = w.msg48 ++ msgAfter48 := by
        dsimp [scDeg2Stream, msgAfter48]
        split
        · apply ba_ext; simp [ba_data_append, show ByteArray.empty.data = #[] from rfl, Array.append_assoc]
        · apply ba_ext; simp [ba_data_append, Array.append_assoc]
      have hP1 : RunsTo 14
          { ops := v2FnOps_95, ip := 3, codeSep := cs,
            stack := encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     st0 :: (w.msg48 ++ msgAfter48) ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_95, ip := 17, codeSep := cs,
            stack := encodeScriptNum thresh :: stObs :: msgAfter48 :: w.msg48 ::
                     encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))) (by decide)
        apply rt_smallInt 4 hactL (by decide) rfl
        apply rt_roll hcfg hactL (by decide) rfl hf4 rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hactL (by decide) rfl (by decide) (by decide)
        rw [← encodeScriptNum_48]
        apply rt_split hcfg hactL (by decide) rfl hf48 (by rw [ba_size_append']; omega)
        rw [show (w.msg48 ++ msgAfter48).extract 0 48 = w.msg48 by rw [← hm48]; exact ba_extract_append_left' _ _]
        rw [show (w.msg48 ++ msgAfter48).extract 48 (w.msg48 ++ msgAfter48).size = msgAfter48 by rw [← hm48]; exact ba_extract_append_right' _ _]
        apply rt_smallInt 5 hactL (by decide) rfl
        apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hactL (by decide) rfl (by decide) (by decide)
        apply rt_cat hcfg hactL (by decide) rfl (by change (st0 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [ba_size_append']; change st0.size + 1 ≤ 10000; omega)
        apply rt_smallInt 2 hactL (by decide) rfl
        apply rt_pick hcfg hactL (by decide) rfl hf2 rfl
        apply rt_cat hcfg hactL (by decide) rfl (by change ((st0 ++ ByteArray.mk #[0x00]) ++ w.msg48).size ≤ 10000; rw [ba_size_append', ba_size_append']; change st0.size + 1 + w.msg48.size ≤ 10000; omega)
        apply rt_sha256 hactL (by decide) rfl
        apply rt_smallInt 7 hactL (by decide) rfl
        apply rt_pick hcfg hactL (by decide) rfl hf7 rfl
        exact runsTo_refl _
      have hPowBranch : RunsTo (if thresh = 0 then 11 else 29)
          { ops := v2FnOps_95, ip := 17, codeSep := cs,
            stack := encodeScriptNum thresh :: stObs :: msgAfter48 :: w.msg48 ::
                     encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_95, ip := 28, codeSep := cs,
            stack := stPow :: (scDeg2Stream thresh rem ++ tailMsg) :: w.msg48 ::
                     encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        by_cases hth0 : thresh = 0
        · simp only [hth0, ↓reduceIte]
          have hstPowEq : stPow = stObs := by simp [stPow, hth0]
          have hmsgEq : msgAfter48 = scDeg2Stream thresh rem ++ tailMsg := by
            dsimp [msgAfter48]; simp only [hth0, ↓reduceIte]
            apply ba_ext; simp [ba_data_append, show ByteArray.empty.data = #[] from rfl]
          rw [hstPowEq, hmsgEq]
          have htb : toBool (encodeScriptNum 0) = false := by decide
          have hnc : ∀ j (hj : j < 9), isNonControlOp (v2FnOps_95[18 + j]'(by change 18 + j < 138; omega)) = true := by
            intro j hj
            have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          have hskip := if_false_spec
            { ops := v2FnOps_95, ip := 17, codeSep := cs,
              stack := encodeScriptNum 0 :: stObs :: (scDeg2Stream 0 rem ++ tailMsg) :: w.msg48 ::
                       encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                       encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum 0 :: rest,
              altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
              fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            (encodeScriptNum 0) _ 9 rfl hactL (by dsimp; decide) rfl rfl htb
            (by intro j hj; exact hnc j hj) rfl
          rw [hth0] at hmsgEq ⊢
          exact rt_cast_cost (c1 := 1 + 9 + 1) (by decide) hskip
        · simp only [hth0, ↓reduceIte]
          have hstPowEq : stPow = chkPowNext stObs w.nonce8 := by simp [stPow, hth0]
          have hmsgEq : msgAfter48 = w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg) := by
            dsimp [msgAfter48]; simp only [hth0, ↓reduceIte]
          obtain ⟨hn8Sz, hpowVal⟩ := hpow hth0
          rw [hstPowEq, hmsgEq]
          have htb : toBool (encodeScriptNum thresh) = true := (toBool_encode_iff thresh).mpr hth0
          have hactIf : executionIsActive (.cond true :: .loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
          have hEnter := runsTo_if_enter
            { ops := v2FnOps_95, ip := 17, codeSep := cs,
              stack := encodeScriptNum thresh :: stObs :: (w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg)) :: w.msg48 ::
                       encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                       encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
              altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
              fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            (encodeScriptNum thresh) _ rfl hactL (by dsimp; decide) rfl rfl
          rw [htb] at hEnter
          have hBody : RunsTo 27
              { ops := v2FnOps_95, ip := 18, codeSep := cs,
                stack := stObs :: (w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg)) :: w.msg48 ::
                         encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                         encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
                altStack := ch0 :: altOut, controlStack := .cond true :: .loop 2 false :: ctrl,
                fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
              { ops := v2FnOps_95, ip := 27, codeSep := cs,
                stack := chkPowNext stObs w.nonce8 :: (scDeg2Stream thresh rem ++ tailMsg) :: w.msg48 ::
                         encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                         encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
                altStack := ch0 :: altOut, controlStack := .cond true :: .loop 2 false :: ctrl,
                fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
            apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 18 + 0))))))))) (by decide)
            apply rt_swap hactIf (by decide) rfl
            apply rt_smallInt 8 hactIf (by decide) rfl
            apply rt_split hcfg hactIf (by decide) rfl hf8 (by rw [ba_size_append']; omega)
            rw [show (w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg)).extract 0 8 = w.nonce8 by rw [← hn8Sz]; exact ba_extract_append_left' _ _]
            rw [show (w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg)).extract 8 (w.nonce8 ++ (scDeg2Stream thresh rem ++ tailMsg)).size = scDeg2Stream thresh rem ++ tailMsg by rw [← hn8Sz]; exact ba_extract_append_right' _ _]
            apply rt_rot hactIf (by decide) rfl
            apply rt_rot hactIf (by decide) rfl
            apply rt_smallInt 8 hactIf (by decide) rfl
            apply rt_pick hcfg hactIf (by decide) rfl hf8 rfl
            apply rt_push (.direct 1) (ByteArray.mk #[0x5c]) hcfg hactIf (by decide) rfl (by decide) (by decide)
            apply rt_invoke cert_v2_fn92_CHK_POW hactIf (by decide) rfl hlk92 decode_v2FnBody_92
              ⟨hcfg, htbl, rfl, rfl, rfl, w.nonce8, stObs, thresh, _, by omega, by omega, hthFit, hpowVal, rfl, rfl⟩
            exact runsTo_refl _
          refine rt_cast_cost (c1 := 1 + 27 + 1) (by decide) (runsTo_trans (runsTo_trans hEnter hBody) ?_)
          exact runsTo_endif _ true (.loop 2 false :: ctrl) rfl (by dsimp; decide) rfl rfl
      have hP2 : RunsTo (38 + 39 * (w.sqzK + 1))
          { ops := v2FnOps_95, ip := 28, codeSep := cs,
            stack := stPow :: (scDeg2Stream thresh rem ++ tailMsg) :: w.msg48 ::
                     encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch0 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_95, ip := 45, codeSep := cs,
            stack := st1 :: (scDeg2Stream thresh rem ++ tailMsg) :: w.msg48 ::
                     encodeScriptNum cl0.c2 :: encodeScriptNum cl0.c1 :: encodeScriptNum cl0.c0 ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: ch1 :: altOut,
            controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 39 * (w.sqzK + 1)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by omega)
        apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hactL (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn41_SQZ_EF hactL (by decide) rfl hlk41 decode_v2FnBody_41
          ⟨hcfg, rfl, rfl, w.sqzK, stPow, _, by omega, hsqz, rfl, rfl, rfl⟩
        apply rt_smallInt 2 hactL (by decide) rfl; apply rt_pick hcfg hactL (by decide) rfl hf2 rfl
        apply rt_smallInt 2 hactL (by decide) rfl; apply rt_pick hcfg hactL (by decide) rfl hf2 rfl
        apply rt_smallInt 2 hactL (by decide) rfl; apply rt_pick hcfg hactL (by decide) rfl hf2 rfl
        apply rt_smallInt 2 hactL (by decide) rfl
        apply rt_invoke cert_v2_fn2_PK_EF hactL (by decide) rfl hlk2 decode_v2FnBody_2
          ⟨hcfg, rfl, rfl, rfl, r, _, hrC, rfl, rfl⟩
        apply rt_fromAlt hactL (by decide) rfl
        apply rt_swap hactL (by decide) rfl
        apply rt_cat hcfg hactL (by decide) rfl hchSz
        apply rt_toAlt hactL (by decide) rfl
        apply rt_toAlt hactL (by decide) rfl
        apply rt_toAlt hactL (by decide) rfl
        apply rt_toAlt hactL (by decide) rfl
        exact runsTo_refl _
      have hP3 := scDeg2_round_phase tx idx cfg hcfg fnOut htbl cs (.loop 2 false :: ctrl) hactL
        cl0 r st1 (scDeg2Stream thresh rem ++ tailMsg) w.msg48
        (encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest)
        (ch1 :: altOut) hcl0C hrC hm48 hp0C hp2C
      have hP4 : RunsTo 17
          { ops := v2FnOps_95, ip := 113, codeSep := cs,
            stack := encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                     st1 :: (scDeg2Stream thresh rem ++ tailMsg) ::
                     encodeScriptNum (Int.ofNat (rem.length + 1)) :: encodeScriptNum thresh :: rest,
            altStack := ch1 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_95, ip := 130, codeSep := cs,
            stack := encodeBool (rem.length == 0) ::
                     encodeScriptNum cl1.c2 :: encodeScriptNum cl1.c1 :: encodeScriptNum cl1.c0 ::
                     st1 :: (scDeg2Stream thresh rem ++ tailMsg) ::
                     encodeScriptNum (Int.ofNat rem.length) :: encodeScriptNum thresh :: rest,
            altStack := ch1 :: altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))) (by decide)
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_1sub hcfg hactL (by decide) rfl (fitsNum_small (rem.length + 1) (by simp at hlen; omega))
          (by rw [ofNat_succ_sub_one]; exact fitsNum_small rem.length (by simp at hlen; omega))
        rw [ofNat_succ_sub_one]
        apply rt_dup hactL (by decide) rfl
        apply rt_not hcfg hactL (by decide) rfl (fitsNum_small rem.length (by simp at hlen; omega))
        rw [encodeNotInt_nat rem.length]
        apply rt_toAlt hactL (by decide) rfl
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_smallInt 5 hactL (by decide) rfl; apply rt_roll hcfg hactL (by decide) rfl hf5 rfl
        apply rt_fromAlt hactL (by decide) rfl
        exact runsTo_refl _
      rw [hstreamEq]
      have hRound := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP1 hPowBranch) hP2) hP3) hP4
      cases rem with
      | nil =>
        have hemptyTail : scDeg2Stream thresh [] ++ tailMsg = tailMsg := by
          apply ba_ext; simp [scDeg2Stream, ba_data_append, show ByteArray.empty.data = #[] from rfl]
        rw [hemptyTail] at hRound
        dsimp only [scDeg2Run, scDeg2Step] at *
        have hcEq : 14 + (if thresh = 0 then 11 else 29) + (38 + 39 * (w.sqzK + 1)) + 304 + 17 + 1 =
                    (if thresh = 0 then 385 else 403) + 39 * (w.sqzK + 1) + 0 := by split <;> omega
        refine rt_cast_cost hcEq (runsTo_trans hRound ?_)
        exact runsTo_until_exit _ 2 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      | cons w2 rem2 =>
        have hbeq : ((w2 :: rem2).length == 0) = false := rfl
        rw [hbeq] at hRound
        have hcl1C : cl1.canonical := EF3.add_canonical _ _
        have hrec := ih st1 ch1 cl1 (by simp) (by simp at hlen ⊢; omega) hst1Sz hcl1C hokRem
        dsimp only [scDeg2Run, scDeg2Step] at *
        have hcEq : 14 + (if thresh = 0 then 11 else 29) + (38 + 39 * (w.sqzK + 1)) + 304 + 17 + 1 +
                    (scDeg2Run thresh (w2 :: rem2) st1 cl1 ch1).2.2 =
                    ((if thresh = 0 then 385 else 403) + 39 * (w.sqzK + 1)) +
                    (scDeg2Run thresh (w2 :: rem2) st1 cl1 ch1).2.2 := by split <;> omega
        refine rt_cast_cost hcEq (runsTo_trans (runsTo_trans hRound ?_) hrec)
        exact runsTo_until_continue _ 2 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
  have hPre : RunsTo 3
      { ops := v2FnOps_95, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg2Stream thresh ws ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 3, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg2Stream thresh ws ++ tailMsg) ::
                 encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh :: rest,
        altStack := ByteArray.empty :: altOut, controlStack := .loop 2 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 1)) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hMain := hLoop ws st ByteArray.empty claim hlen1 hlen64 hstSz hclC hok
  have hPost : RunsTo 7
      { ops := v2FnOps_95, ip := 131, codeSep := cs,
        stack := encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c2 ::
                 encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c1 ::
                 encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c0 ::
                 (scDeg2Run thresh ws st claim ByteArray.empty).2.1.1 :: tailMsg ::
                 encodeScriptNum 0 :: encodeScriptNum thresh :: rest,
        altStack := (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.2 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_95, ip := 138, codeSep := cs,
        stack := (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.2 ::
                 encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c2 ::
                 encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c1 ::
                 encodeScriptNum (scDeg2Run thresh ws st claim ByteArray.empty).2.1.2.1.c0 ::
                 (scDeg2Run thresh ws st claim ByteArray.empty).2.1.1 :: tailMsg :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) (by decide)
    apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
    apply rt_drop hact (by decide) rfl
    apply rt_smallInt 5 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf5 rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hMain) hPost)

def v2FnOps_76 : Array Opcode :=
  #[
    .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll,
    .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke,
    .opSmallInt 5, .opRoll
  ]

theorem decode_v2FnBody_76 : decodeBytecode v2FnBody_76 = some v2FnOps_76 :=
  decode_of_list_eq v2FnBody_76 v2FnOps_76 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_76 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4c]) = some v2FnBody_76 := rfl

/-- **Certified `v2FnBody_76` (`SC_DEG2_WRAP`, 15 B, 14 ops):** rotates `(rounds, thresh)` below
    `(claim, st, stream)`, invokes `SC_DEG2` (`fn 95`), and brings the remaining proof stream `tailMsg`
    to top-of-stack! -/
theorem cert_v2_fn76_SC_DEG2_WRAP :
    FnSpec v2FnOps_76 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (thresh : Int) (ws : List ScDeg2RoundWitness) (st tailMsg : ByteArray)
        (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ FitsNum thresh ∧
        st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := scDeg2Run thresh ws st claim ByteArray.empty
        ok ∧ cost = 24 + runCost ∧
        sin = encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh ::
              encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (scDeg2Stream thresh ws ++ tailMsg) :: rest ∧
        sout = tailMsg :: chals' ::
               encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, thresh, ws, st, tailMsg, claim, rest, hlen1, hlen64, hthFit, hstSz, hclC, hok, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hf5 := fitsNum_small 5 (by decide)
  have hf6 := fitsNum_small 6 (by decide)
  have hlk95 := v2FnLookup_of_hasTable htbl v2FnLookup_95
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (10 + (scDeg2Run thresh ws st claim ByteArray.empty).2.2) + (1 + (1 + 0))))))))))))))
    (by generalize (scDeg2Run thresh ws st claim ByteArray.empty).2.2 = rc; omega)
  apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
  apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
  apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
  apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
  apply rt_smallInt 6 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf6 rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x5f]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_v2_fn95_SC_DEG2 hact (by decide) rfl hlk95 decode_v2FnBody_95
    ⟨hcfg, htbl, rfl, rfl, thresh, ws, st, tailMsg, claim, rest, hlen1, hlen64, hthFit, hstSz, hclC, hok, rfl, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl; apply rt_roll hcfg hact (by decide) rfl hf5 rfl
  exact runsTo_refl _

end CashVM.WhirD13V2Cert
