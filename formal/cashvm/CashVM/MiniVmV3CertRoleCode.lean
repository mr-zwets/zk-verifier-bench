import CashVM.MiniVmV3CertAir
import CashVM.MiniVmV3CertW0

/-!
# CashVM.MiniVmV3CertRoleCode

Direct zero-`sorry` Lean 4 bytecode certification of shipped `mv3FnBody_88` (`ROLE_CODE`,
122 ops, 1 `OP_BEGIN..OP_UNTIL` drain loop, 0 branches) — Input 1 of `minivm-v3`:

1. Stack depth check (`DEPTH = 2`) and cross-input `aux48` size check (`48 B`)
2. Cross-input `READ_HEAD_SHARED` (`fn17`, `0x41`) reading `shared` from Input 0 (`offset 7568/7571`)
3. Extracting `rZc = shared[344..512)` (`168 B`), `next = inp0[1824..2088)` (`264 B`),
   skipping `24 B`, `col = inp0[2112..2880)` (`768 B`), `dig = inp0[2880..3408)` (`528 B`),
   `prog320 = inp0[101..421)` (`320 B`), `stateIn = inp0[34..66)` (`32 B`),
   `stateOut = inp0[66..98)` (`32 B`), `alpha = shared[680..704)` (`24 B`)
4. Evaluating the full universal 62-constraint 13-opcode zkVM AIR (`EVAL_AIR`, `fn83`, `0x57`,
   30,384 steps) and verifying `encodeEF3_24 airV = aux48[0..24)`
5. Extracting `z = shared[32..344)` (`312 B`), `r = shared[344..512)`, `rp = shared[512..680)`,
   `gamma = shared[704..728)`, `beta = shared[728..752)`, `eta = shared[752..776)`
6. Evaluating the WHIR `M_0 = 13` analytic weight (54 witness cols + 11 shifts + Libra)
   (`EVAL_W0`, `fn85`, `0x58`, 17,905 steps) and verifying `encodeEF3_24 w0V = aux48[24..48)`
7. Draining the 4-element stack cleanly (`OP_BEGIN OP_DROP OP_DEPTH OP_NOT OP_UNTIL`) and pushing `1`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 1: O(log N) Indexing for `mv3FnOps_88` (122 ops) -/

theorem mv3FnOps_88_size : mv3FnOps_88.size = 122 := by
  simp [mv3FnOps_88, Array.size_append, mv3Fn_88__sz_t0_0, mv3Fn_88__sz_t0_1]

theorem mv3Fn88_op_c0 (i : Nat) (hi : i < 40) :
    mv3FnOps_88[i]'(by rw [mv3FnOps_88_size]; omega) = mv3Fn_88__c0[i]'hi := by
  unfold mv3FnOps_88; rw [Array.getElem_append_left (by rw [mv3Fn_88__sz_t0_0]; omega)]
  unfold mv3Fn_88__t0_0; rw [Array.getElem_append_left (by rw [mv3Fn_88__sz_c0]; omega)]; rfl

theorem mv3Fn88_op_c1 (i : Nat) (hi : i < 40) :
    mv3FnOps_88[40 + i]'(by rw [mv3FnOps_88_size]; omega) = mv3Fn_88__c1[i]'hi := by
  unfold mv3FnOps_88; rw [Array.getElem_append_left (by rw [mv3Fn_88__sz_t0_0]; omega)]
  unfold mv3Fn_88__t0_0; rw [Array.getElem_append_right (by rw [mv3Fn_88__sz_c0]; omega)]
  simp only [mv3Fn_88__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn88_op_c2 (i : Nat) (hi : i < 40) :
    mv3FnOps_88[80 + i]'(by rw [mv3FnOps_88_size]; omega) = mv3Fn_88__c2[i]'hi := by
  unfold mv3FnOps_88; rw [Array.getElem_append_right (by rw [mv3Fn_88__sz_t0_0]; omega)]
  simp only [mv3Fn_88__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold mv3Fn_88__t0_1; rw [Array.getElem_append_left (by rw [mv3Fn_88__sz_c2]; omega)]; rfl

private theorem mv3Fn88_op_c3 (i : Nat) (hi : i < 2) :
    mv3FnOps_88[120 + i]'(by rw [mv3FnOps_88_size]; omega) = mv3Fn_88__c3[i]'hi := by
  unfold mv3FnOps_88; rw [Array.getElem_append_right (by rw [mv3Fn_88__sz_t0_0]; omega)]
  simp only [mv3Fn_88__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_88__t0_1; rw [Array.getElem_append_right (by rw [mv3Fn_88__sz_c2]; omega)]
  simp only [mv3Fn_88__sz_c2, show 40 + i - 40 = i by omega]; rfl

/-! ## Section 2: Constant Encodings & Drain Loop -/

private theorem mv3_rc_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_101 : ByteArray.mk #[0x65] = encodeScriptNum (Int.ofNat 101) :=
  (encodeScriptNum_of_pos_bytes 101 [0x65] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_312 : ByteArray.mk #[0x38, 0x01] = encodeScriptNum (Int.ofNat 312) :=
  (encodeScriptNum_of_pos_bytes 312 [0x38, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_320 : ByteArray.mk #[0x40, 0x01] = encodeScriptNum (Int.ofNat 320) :=
  (encodeScriptNum_of_pos_bytes 320 [0x40, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_344 : ByteArray.mk #[0x58, 0x01] = encodeScriptNum (Int.ofNat 344) :=
  (encodeScriptNum_of_pos_bytes 344 [0x58, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_512 : ByteArray.mk #[0x00, 0x02] = encodeScriptNum (Int.ofNat 512) :=
  (encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_528 : ByteArray.mk #[0x10, 0x02] = encodeScriptNum (Int.ofNat 528) :=
  (encodeScriptNum_of_pos_bytes 528 [0x10, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_680 : ByteArray.mk #[0xa8, 0x02] = encodeScriptNum (Int.ofNat 680) :=
  (encodeScriptNum_of_pos_bytes 680 [0xa8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_704 : ByteArray.mk #[0xc0, 0x02] = encodeScriptNum (Int.ofNat 704) :=
  (encodeScriptNum_of_pos_bytes 704 [0xc0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_728 : ByteArray.mk #[0xd8, 0x02] = encodeScriptNum (Int.ofNat 728) :=
  (encodeScriptNum_of_pos_bytes 728 [0xd8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_752 : ByteArray.mk #[0xf0, 0x02] = encodeScriptNum (Int.ofNat 752) :=
  (encodeScriptNum_of_pos_bytes 752 [0xf0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_768 : ByteArray.mk #[0x00, 0x03] = encodeScriptNum (Int.ofNat 768) :=
  (encodeScriptNum_of_pos_bytes 768 [0x00, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem mv3_rc_enc_1824 : ByteArray.mk #[0x20, 0x07] = encodeScriptNum (Int.ofNat 1824) :=
  (encodeScriptNum_of_pos_bytes 1824 [0x20, 0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_rc_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem mv3_ef3Horner_canon (alpha : EF3) (cs : List EF3) :
    (ef3Horner alpha cs).canonical := by
  have hgen : ∀ (l : List EF3) (acc : EF3), acc.canonical →
      (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc).canonical := by
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons x tl ih => intro acc _; exact ih _ (mv2_ef3_add_canon _ _)
  exact hgen cs EF3.zero mv2_ef3_zero_canon

private theorem mv3_evalAir62_canon (rL colL digL nextL : List EF3) (prog320 stateIn stateOut : ByteArray) (alpha : EF3) :
    (evalMinivmV3Air62Spec rL colL digL nextL prog320 stateIn stateOut alpha).canonical :=
  mv3_ef3Horner_canon alpha _

private theorem mv3_evalW0_canon (z r rp : List EF3) (gm bt et : EF3) :
    (evalMinivmV3W0Spec z r rp gm bt et).canonical := by
  unfold evalMinivmV3W0Spec; exact mv2_ef3_add_canon _ _

private theorem mv3_fn88_drain_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (cs : Nat) (ctrl : List ControlEntry) (alt : List ByteArray)
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true) :
    ∀ (sk : List ByteArray),
      sk ≠ [] → sk.length ≤ 16 →
      RunsTo (4 * sk.length)
        { ops := mv3FnOps_88, ip := 117, codeSep := cs,
          stack := sk, altStack := alt, controlStack := .loop 116 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_88, ip := 121, codeSep := cs,
          stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 116 false :: ctrl) = true := by simp [executionIsActive, hact]
  intro sk; induction sk with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _ hle
    have hBody : RunsTo 3
        { ops := mv3FnOps_88, ip := 117, codeSep := cs,
          stack := a :: tl, altStack := alt, controlStack := .loop 116 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_88, ip := 120, codeSep := cs,
          stack := encodeBool (tl.length == 0) :: tl, altStack := alt,
          controlStack := .loop 116 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
      apply rt_drop hact1 (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 37 (by decide))
      apply rt_depth hact1 (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 38 (by decide))
      apply rt_not hcfg hact1 (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 39 (by decide)) (fitsNum_small tl.length (by simp only [List.length_cons] at hle; omega))
      rw [mv3_rc_encodeNotInt_nat tl.length]
      exact runsTo_refl _
    cases tl with
    | nil =>
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_88, ip := 120, codeSep := cs,
          stack := encodeBool true :: [], altStack := alt,
          controlStack := .loop 116 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        116 ctrl (encodeBool true) [] rfl hact (by dsimp only; rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c3 0 (by decide)) rfl rfl rfl
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons b tl2 =>
      have hbf : ((b :: tl2).length == 0) = false := by simp [BEq.beq]
      rw [hbf] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_88, ip := 120, codeSep := cs,
          stack := encodeBool false :: b :: tl2, altStack := alt,
          controlStack := .loop 116 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        116 ctrl (encodeBool false) (b :: tl2) rfl hact (by dsimp only; rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c3 0 (by decide)) rfl rfl rfl
      have hRec := ih (List.cons_ne_nil b tl2) (by simp at hle ⊢; omega)
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-! ## Section 3: Master Certificate `cert_mv3_fn88_ROLE_CODE` (exact cost `48530`) -/

private theorem mv3_rc_extract_size (b : ByteArray) (s e : Nat) (h1 : s ≤ e) (h2 : e ≤ b.size) :
    (b.extract s e).size = e - s := by
  rw [ba_size_extract b s e h1, Nat.min_eq_left h2]

private theorem mv3_rc_extract_tail_ge (b : ByteArray) (s k : Nat) (h : s + k ≤ b.size) :
    k ≤ (b.extract s b.size).size := by
  rw [ba_size_extract b s b.size (by omega), Nat.min_eq_left (Nat.le_refl _)]; omega

private theorem mv3_rc_extract_tail_head (b : ByteArray) (s k : Nat) (h : s + k ≤ b.size) :
    (b.extract s b.size).extract 0 k = b.extract s (s + k) := by
  have h1 := ba_extract_extract b s b.size 0 k (by omega) (by omega)
  simpa only [Nat.zero_add, Nat.add_zero] using h1

private theorem mv3_rc_extract_tail_tail (b : ByteArray) (s k : Nat) (h : s + k ≤ b.size) :
    (b.extract s b.size).extract k (b.extract s b.size).size = b.extract (s + k) b.size := by
  have hsz : (b.extract s b.size).size = b.size - s := mv3_rc_extract_size b s b.size (by omega) (Nat.le_refl _)
  rw [hsz]
  have h1 := ba_extract_extract b s b.size k (b.size - (s + k)) (by omega) (by omega)
  rw [show k + (b.size - (s + k)) = b.size - s by omega, show s + k + (b.size - (s + k)) = b.size by omega] at h1
  exact h1

set_option maxHeartbeats 800000 in
/-- **Certified Shipped `mv3FnBody_88` (`ROLE_CODE`, 122 ops, 1 loop, 0 branches):**
    Full Input-1 verifier of `minivm-v3`.
    Composes `fn17` (`READ_HEAD_SHARED`), `fn8` (`SLICE_24`), `fn42` (`UNP_EF`),
    `fn83` (`EVAL_AIR`), `fn85` (`EVAL_W0`), and `fn43` (`PK_EF`) to prove that whenever
    `MiniVmV3RoleCodeValid tx aux48` holds, `mv3FnBody_88` runs to completion in exactly
    `48530` CashVM steps with output stack `[encodeScriptNum 1]`! -/
theorem cert_mv3_fn88_ROLE_CODE :
    FnSpec mv3FnOps_88 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 48530 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux48 codeBlob : ByteArray),
        MiniVmV3RoleCodeValid tx aux48 ∧
        sin = [aux48, codeBlob] ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, aux48, codeBlob, hvalid, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hvalid with ⟨hauxSz, inp0, hin0, hge0, hle0, htag, hszEq, hshGe,
    halphaC, hzC, hrC, hrpC, hnextC, hcolC, hdigC, hprogImmC, hsiC, hsoC, hgmC, hbtC, hetC, hairEq, hw0Eq⟩
  let u0       := inp0.unlockingBytecode
  let shared   := u0.extract 7571 u0.size
  let z        := shared.extract 32 344
  let r        := shared.extract 344 512
  let rp       := shared.extract 512 680
  let alB      := shared.extract 680 704
  let gm       := shared.extract 704 728
  let bt       := shared.extract 728 752
  let et       := shared.extract 752 776
  let next     := u0.extract 1824 2088
  let col      := u0.extract 2112 2880
  let dig      := u0.extract 2880 3408
  let prog320  := u0.extract 101 421
  let stateIn  := u0.extract 34 66
  let stateOut := u0.extract 66 98
  let alpha    := decodeEF3_24 alB
  let airV     := evalMinivmV3Air62Spec (decodeEF3List r 7) (decodeEF3List col 32)
                    (decodeEF3List dig 22) (decodeEF3List next 11) prog320 stateIn stateOut alpha
  let w0V      := evalMinivmV3W0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
                    (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
  have hlk4  := mv3_w0_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_w0_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  have hlk9  := mv3_w0_lk_small htbl 9 0x09 mv3FnBody_42 (mv3_w0_enc_small 9 (by decide) (by decide)) mv3FnLookup_42
  have hlk8  := mv3FnLookup_of_hasTable htbl mv3FnLookup_8
  have hlk17 := mv3FnLookup_of_hasTable htbl mv3FnLookup_17
  have hlk83 := mv3FnLookup_of_hasTable htbl mv3FnLookup_83
  have hlk85 := mv3FnLookup_of_hasTable htbl mv3FnLookup_85
  -- Extract / size identities
  have hu0Ge : 7571 ≤ u0.size := hge0
  have hu0Le : u0.size ≤ 10000 := hle0
  have hshSz : 776 ≤ shared.size := hshGe
  have hrSz : r.size = 168 := mv3_rc_extract_size shared 344 512 (by omega) (by omega)
  have hrpSz : rp.size = 168 := mv3_rc_extract_size shared 512 680 (by omega) (by omega)
  have hzSz : z.size = 312 := mv3_rc_extract_size shared 32 344 (by omega) (by omega)
  have halBSz : alB.size = 24 := mv3_rc_extract_size shared 680 704 (by omega) (by omega)
  have hgmSz : gm.size = 24 := mv3_rc_extract_size shared 704 728 (by omega) (by omega)
  have hbtSz : bt.size = 24 := mv3_rc_extract_size shared 728 752 (by omega) (by omega)
  have hetSz : et.size = 24 := mv3_rc_extract_size shared 752 776 (by omega) (by omega)
  have hnextSz : next.size = 264 := mv3_rc_extract_size u0 1824 2088 (by omega) (by omega)
  have hcolSz : col.size = 768 := mv3_rc_extract_size u0 2112 2880 (by omega) (by omega)
  have hdigSz : dig.size = 528 := mv3_rc_extract_size u0 2880 3408 (by omega) (by omega)
  have hprogSz : prog320.size = 320 := mv3_rc_extract_size u0 101 421 (by omega) (by omega)
  have hsiSz : stateIn.size = 32 := mv3_rc_extract_size u0 34 66 (by omega) (by omega)
  have hsoSz : stateOut.size = 32 := mv3_rc_extract_size u0 66 98 (by omega) (by omega)
  have hsh344Sz : 168 ≤ (shared.extract 344 shared.size).size := mv3_rc_extract_tail_ge shared 344 168 (by omega)
  have hsh344_r : (shared.extract 344 shared.size).extract 0 168 = r := mv3_rc_extract_tail_head shared 344 168 (by omega)
  have hsh512Sz : 168 ≤ (shared.extract 512 shared.size).size := mv3_rc_extract_tail_ge shared 512 168 (by omega)
  have hsh512_rp : (shared.extract 512 shared.size).extract 0 168 = rp := mv3_rc_extract_tail_head shared 512 168 (by omega)
  have hsh32Sz : 312 ≤ (shared.extract 32 shared.size).size := mv3_rc_extract_tail_ge shared 32 312 (by omega)
  have hsh32_z : (shared.extract 32 shared.size).extract 0 312 = z := mv3_rc_extract_tail_head shared 32 312 (by omega)
  have hu1824Sz : 264 ≤ (u0.extract 1824 u0.size).size := mv3_rc_extract_tail_ge u0 1824 264 (by omega)
  have hu1824_next : (u0.extract 1824 u0.size).extract 0 264 = next := mv3_rc_extract_tail_head u0 1824 264 (by omega)
  have hu1824_tail : (u0.extract 1824 u0.size).extract 264 (u0.extract 1824 u0.size).size = u0.extract 2088 u0.size :=
    mv3_rc_extract_tail_tail u0 1824 264 (by omega)
  have hu2088Sz : 24 ≤ (u0.extract 2088 u0.size).size := mv3_rc_extract_tail_ge u0 2088 24 (by omega)
  have hu2088_tail : (u0.extract 2088 u0.size).extract 24 (u0.extract 2088 u0.size).size = u0.extract 2112 u0.size :=
    mv3_rc_extract_tail_tail u0 2088 24 (by omega)
  have hu2112Sz : 768 ≤ (u0.extract 2112 u0.size).size := mv3_rc_extract_tail_ge u0 2112 768 (by omega)
  have hu2112_col : (u0.extract 2112 u0.size).extract 0 768 = col := mv3_rc_extract_tail_head u0 2112 768 (by omega)
  have hu2112_tail : (u0.extract 2112 u0.size).extract 768 (u0.extract 2112 u0.size).size = u0.extract 2880 u0.size :=
    mv3_rc_extract_tail_tail u0 2112 768 (by omega)
  have hu2880Sz : 528 ≤ (u0.extract 2880 u0.size).size := mv3_rc_extract_tail_ge u0 2880 528 (by omega)
  have hu2880_dig : (u0.extract 2880 u0.size).extract 0 528 = dig := mv3_rc_extract_tail_head u0 2880 528 (by omega)
  have hu101Sz : 320 ≤ (u0.extract 101 u0.size).size := mv3_rc_extract_tail_ge u0 101 320 (by omega)
  have hu101_prog : (u0.extract 101 u0.size).extract 0 320 = prog320 := mv3_rc_extract_tail_head u0 101 320 (by omega)
  have hu34Sz : 64 ≤ (u0.extract 34 u0.size).size := mv3_rc_extract_tail_ge u0 34 64 (by omega)
  have hu34_64 : (u0.extract 34 u0.size).extract 0 64 = u0.extract 34 98 := mv3_rc_extract_tail_head u0 34 64 (by omega)
  have hu34_98Sz : (u0.extract 34 98).size = 64 := mv3_rc_extract_size u0 34 98 (by omega) (by omega)
  have hu34_si : (u0.extract 34 98).extract 0 32 = stateIn := by
    have h := ba_extract_extract u0 34 98 0 32 (by omega) (by omega); simpa using h
  have hu34_so : (u0.extract 34 98).extract 32 64 = stateOut := by
    have h := ba_extract_extract u0 34 98 32 32 (by omega) (by omega); simpa using h
  -- Phase 1: ips 0..68 (DEPTH/aux48 check, READ_HEAD_SHARED, EVAL_AIR, PK_EF, aux48[0..24] EQUALVERIFY)
  have hPart1 : RunsTo 30524
      { ops := mv3FnOps_88, ip := 0, codeSep := cs,
        stack := [aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 68, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 24 + (1 + (1 + 30384 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_depth hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 0 (by decide))
    apply rt_smallInt 2 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 1 (by decide))
    apply rt_numEqVerify hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_depth hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 3 (by decide))
    apply rt_smallInt 2 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 4 (by decide))
    apply rt_sub hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 5 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 2 (by decide)) (fitsNum_small 0 (by decide))
    rw [show (Int.ofNat 2 - Int.ofNat 2 : Int) = Int.ofNat 0 by decide]
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 6 (by decide)) (fitsNum_small 0 (by decide)) rfl
    apply rt_size hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 7 (by decide))
    have hauxDataSz : aux48.data.size = 48 := hauxSz
    rw [hauxDataSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 8 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_48]
    apply rt_numEqVerify hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 9 (by decide)) (fitsNum_small 48 (by decide)) (fitsNum_small 48 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x41]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn17_READ_HEAD_SHARED hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 11 (by decide)) hlk17 decode_mv3FnBody_17
      ⟨hcfg, htbl, rfl, rfl, rfl, inp0, u0.extract 7569 7571, shared, hin0, hle0, hge0, htag, rfl, rfl, hszEq, rfl⟩
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 12 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_344]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 13 (by decide)) (fitsNum_small 344 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 14 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 15 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_168]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 16 (by decide)) (fitsNum_small 168 (by decide)) hsh344Sz
    rw [hsh344_r]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 17 (by decide))
    -- next (264 B), skip 24 B, col (768 B), dig (528 B)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 18 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 19 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x07]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 20 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_1824]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 21 (by decide)) (fitsNum_small 1824 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 22 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 23 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_264]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 24 (by decide)) (fitsNum_small 264 (by decide)) hu1824Sz
    rw [hu1824_next, hu1824_tail]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 25 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_24]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 26 (by decide)) (fitsNum_small 24 (by decide)) hu2088Sz
    rw [hu2088_tail]
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 27 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 28 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_768]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 29 (by decide)) (fitsNum_small 768 (by decide)) hu2112Sz
    rw [hu2112_col, hu2112_tail]
    apply rt_push (.direct 2) (ByteArray.mk #[0x10, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 30 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_528]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 31 (by decide)) (fitsNum_small 528 (by decide)) hu2880Sz
    rw [hu2880_dig]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 32 (by decide))
    -- prog320, stateIn, stateOut, alpha
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 33 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 34 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 1) (ByteArray.mk #[0x65]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 35 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_101]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 36 (by decide)) (fitsNum_small 101 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 37 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x01]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 38 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_320]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c0 39 (by decide)) (fitsNum_small 320 (by decide)) hu101Sz
    rw [hu101_prog]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 0 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 1 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_inputBytecode hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 2 (by decide)) (fitsNum_small 0 (by decide)) hin0 hle0
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 3 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_34]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 4 (by decide)) (fitsNum_small 34 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 5 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 6 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_64]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 7 (by decide)) (fitsNum_small 64 (by decide)) hu34Sz
    rw [hu34_64]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 8 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 9 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_32]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 10 (by decide)) (fitsNum_small 32 (by decide)) (by rw [hu34_98Sz]; decide)
    rw [hu34_98Sz, hu34_si, hu34_so]
    apply rt_smallInt 7 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 11 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 12 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 13 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_680]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn8_SLICE_24 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 15 (by decide)) hlk8 decode_mv3FnBody_8
      ⟨hcfg, rfl, rfl, rfl, 680, shared, _, fitsNum_small 680 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 16 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 17 (by decide)) hlk9 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, alB, _, halBSz, halphaC, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x57]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn83_EVAL_AIR hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 19 (by decide)) hlk83 decode_mv3FnBody_83
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, stateOut, stateIn, prog320, dig, col, next, r, _,
       halphaC, hsoSz, hsiSz, hprogSz, hdigSz, hcolSz, hnextSz, hrSz, hdigC, hcolC, hnextC, hrC, hprogImmC, hsiC, hsoC, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 20 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 21 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, airV, _, mv3_evalAir62_canon _ _ _ _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 22 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 23 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 24 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_24]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 25 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 26 (by decide))
    apply rt_eqVerify hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 27 (by decide)) (by exact hairEq)
    exact runsTo_refl _
  -- Phase 2: ips 68..116 (extract z, r, rp, gm, bt, et; EVAL_W0; PK_EF; aux48[24..48] EQUALVERIFY)
  have hPart2 : RunsTo 17988
      { ops := mv3FnOps_88, ip := 68, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 116, codeSep := cs,
        stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + 17905 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 28 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 29 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_32]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 30 (by decide)) (fitsNum_small 32 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 31 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x38, 0x01]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 32 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_312]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 33 (by decide)) (fitsNum_small 312 (by decide)) hsh32Sz
    rw [hsh32_z]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 34 (by decide))
    apply rt_smallInt 1 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 36 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x58, 0x01]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 37 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_344]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 38 (by decide)) (fitsNum_small 344 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c1 39 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 0 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_168]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 1 (by decide)) (fitsNum_small 168 (by decide)) hsh344Sz
    rw [hsh344_r]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 2 (by decide))
    apply rt_smallInt 2 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 4 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 5 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_512]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 6 (by decide)) (fitsNum_small 512 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 7 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 8 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_168]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 9 (by decide)) (fitsNum_small 168 (by decide)) hsh512Sz
    rw [hsh512_rp]
    apply rt_drop hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 10 (by decide))
    apply rt_smallInt 3 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 11 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 12 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 13 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_704]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn8_SLICE_24 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 15 (by decide)) hlk8 decode_mv3FnBody_8
      ⟨hcfg, rfl, rfl, rfl, 704, shared, _, fitsNum_small 704 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 16 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 17 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 18 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_728]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 19 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn8_SLICE_24 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 20 (by decide)) hlk8 decode_mv3FnBody_8
      ⟨hcfg, rfl, rfl, rfl, 728, shared, _, fitsNum_small 728 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 21 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 22 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x02]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 23 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_752]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 24 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn8_SLICE_24 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 25 (by decide)) hlk8 decode_mv3FnBody_8
      ⟨hcfg, rfl, rfl, rfl, 752, shared, _, fitsNum_small 752 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x58]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn85_EVAL_W0 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 27 (by decide)) hlk85 decode_mv3FnBody_85
      ⟨hcfg, htbl, rfl, rfl, rfl, z, r, rp, gm, bt, et, _,
       hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 28 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 29 (by decide)) hlk4 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, w0V, _, mv3_evalW0_canon _ _ _ _ _ _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 30 (by decide))
    apply rt_pick hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 31 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 32 (by decide)) (by decide) (by decide)
    rw [mv3_rc_enc_24]
    apply rt_split hcfg hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 33 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_nip hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 34 (by decide))
    rw [hauxSz]
    apply rt_eqVerify hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 35 (by decide)) (by exact hw0Eq)
    exact runsTo_refl _
  -- Phase 3: Drain 4 items & push 1 (ips 116..122)
  have hBegin := runsTo_begin
    { ops := mv3FnOps_88, ip := 116, codeSep := cs,
      stack := [shared, aux48, aux48, codeBlob], altStack := altOut, controlStack := ctrl,
      fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c2 36 (by decide))
  have hDrain := mv3_fn88_drain_loop tx idx cfg fnOut cs ctrl altOut hcfg hact [shared, aux48, aux48, codeBlob] (by simp) (by simp)
  have hEnd : RunsTo 1
      { ops := mv3FnOps_88, ip := 121, codeSep := cs,
        stack := [], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_88, ip := 122, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_smallInt 1 hact (by rw [mv3FnOps_88_size]; omega) (mv3Fn88_op_c3 1 (by decide))
    exact runsTo_refl _
  rw [mv3FnOps_88_size]
  exact rt_cast_cost (by simp) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPart1 hPart2) hBegin) hDrain) hEnd)

end CashVM.MiniVmV3Cert
