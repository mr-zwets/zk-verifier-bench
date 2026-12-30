import CashVM.MiniVmV3CertRoleHeadSpec

/-!
# CashVM.MiniVmV3CertRoleHeadPart1

Direct zero-`sorry` Lean 4 bytecode certification of **Phases 1–4 (`ip = 0 → 355`)**
of the top-level `minivm-v3` `ROLE_HEAD` orchestrator (`mv3FnOps_87`, 684 ops):
- **Phase 1 (`0 → 65`):** `DEPTH = 4`, `pub96.size = 96`, `prog320.size = 320`, `SHA256(prog320) = pub96[0..32)`,
  embedded 512-bit SWAR `progCtlCheck` (`23 → 52`), `CHK_U64_LOOP` on 32 immediates + 8 state limbs,
  `phead.size = 7144`, drop `prog320`.
- **Phase 2 (`65 → 153`):** embedded 53-op `CTX` output-introspection loop (`65 → 118`),
  `ctxHashToLanes32`, and domain-separated SHA-256 Fiat-Shamir initialization `miniVmV3RoleHeadInitSt`.
- **Phase 3 (`153 → 218`):** `rt0`, `g0`, `alpha`, 6-iter `zcR6` squeeze loop, `etaZc`, `clZc0`,
  7-round `SC_DEG8` (`fn80`), `outerEvals` (`1584 B`).
- **Phase 4 (`218 → 355`):** `eq6Val * (1 - rx1[6])`, `colsk(alpha)`, 12-EF3 `CUPK` check loop (`252..261`),
  32-EF3 `CUPK` stash-to-`alt` loop (`266..275`), `READ_IN1_AUX48` (`fn14`), embedded 22-digit Horner check loop
  (`280 → 327`), and packed-17B zero-check binding `eqVal * air84 + etaZc * outer11 = clZc1`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode CashVM.MiniVmV3Spec

/-! ## Section 0: Shared Helpers for `ROLE_HEAD` Phases 1–7 -/

theorem mrh3_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

theorem mrh3_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

theorem mrh3_ba_extract_full (a : ByteArray) : a.extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract a 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_refl _)

theorem mrh3_ba_extract_left {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract 0 n = a := by
  rw [← ha]; apply ba_ext
  rw [ba_data_extract (a ++ b) 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  exact List.take_left' rfl

theorem mrh3_ba_extract_right {a b : ByteArray} {n : Nat} (ha : a.size = n) :
    (a ++ b).extract n (a ++ b).size = b := by
  rw [← ha]; apply ba_ext
  have hle : a.size ≤ (a ++ b).size := by rw [mrh3_ba_size_append]; omega
  rw [ba_data_extract (a ++ b) a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hdrop : List.drop a.size (a.data.toList ++ b.data.toList) = b.data.toList := List.drop_left' rfl
  rw [hdrop, mrh3_ba_size_append, Nat.add_sub_cancel_left]
  exact List.take_of_length_le (Nat.le_refl _)

theorem mrh3_extract_append_lt {a b : ByteArray} {s e : Nat} (hle : s ≤ e) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  have h1 := ba_extract_extract (a ++ b) 0 a.size s (e - s) (by omega) (by omega)
  rw [mrh3_ba_extract_left rfl, Nat.zero_add, Nat.add_sub_of_le hle] at h1; exact h1.symm

theorem mrh3_extract_append_ge {a b : ByteArray} {s e : Nat} (hge : a.size ≤ s) (hle : s ≤ e) (he : e ≤ (a ++ b).size) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  have h1 := ba_extract_extract (a ++ b) a.size (a ++ b).size (s - a.size) (e - s) (by omega) (by omega)
  rw [mrh3_ba_extract_right rfl] at h1
  simpa only [Nat.add_sub_cancel' hge, show s - a.size + (e - s) = e - a.size by omega,
              show s + (e - s) = e by omega] using h1.symm

theorem mrh3_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

theorem mrh3_ofNat_succ_sub_one (n : Nat) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  simp only [Int.ofNat_eq_natCast]; omega

theorem mrh3_sqzEfIter_st_size (k : Nat) (st : ByteArray) : (sqzEfIter k st).1.size = 32 := by
  induction k generalizing st with
  | zero => exact sha256_size _
  | succ _ ih => exact ih _

theorem mrh3_encodeEF3_24_size (a : EF3) : (encodeEF3_24 a).size = 24 := by
  unfold encodeEF3_24
  rw [mrh3_ba_size_append, mrh3_ba_size_append]
  change (encodeNatFixed 8 a.c0.toNat).length + (encodeNatFixed 8 a.c1.toNat).length + (encodeNatFixed 8 a.c2.toNat).length = 24
  simp [encodeNatFixed_length]

theorem mrh3_decodeEF3_24_encode (a : EF3) (ha : a.canonical) :
    decodeEF3_24 (encodeEF3_24 a) = a := by
  have h0 := fpCanon_toNat_lt ha.1; have h1 := fpCanon_toNat_lt ha.2.1; have h2 := fpCanon_toNat_lt ha.2.2
  have hPlt : PNat < 256 ^ 8 := by decide
  have hsz : ∀ n : Nat, (ByteArray.mk (encodeNatFixed 8 n).toArray).size = 8 := fun n => by
    change (encodeNatFixed 8 n).length = 8; exact encodeNatFixed_length 8 n
  let b0 := ByteArray.mk (encodeNatFixed 8 a.c0.toNat).toArray
  let b1 := ByteArray.mk (encodeNatFixed 8 a.c1.toNat).toArray
  let b2 := ByteArray.mk (encodeNatFixed 8 a.c2.toNat).toArray
  have heq : encodeEF3_24 a = b0 ++ (b1 ++ b2) := by unfold encodeEF3_24; exact mrh3_ba_append_assoc b0 b1 b2
  have he0 : (encodeEF3_24 a).extract 0 8 = b0 := by rw [heq]; exact mrh3_ba_extract_left (hsz _)
  have he1 : (encodeEF3_24 a).extract 8 16 = b1 := by
    have hr := mrh3_ba_extract_right (a := b0) (b := b1 ++ b2) (hsz _)
    have h1' : ((b0 ++ (b1 ++ b2)).extract 8 (b0 ++ (b1 ++ b2)).size).extract 0 8 = b1 := by
      rw [hr]; exact mrh3_ba_extract_left (hsz _)
    have htot : (b0 ++ (b1 ++ b2)).size = 24 := by rw [mrh3_ba_size_append, mrh3_ba_size_append, hsz, hsz, hsz]
    have hex := ba_extract_extract (b0 ++ (b1 ++ b2)) 8 (b0 ++ (b1 ++ b2)).size 0 8 (by omega) (by rw [htot]; omega)
    rw [Nat.add_zero] at hex; rw [heq, ← hex, h1']
  have he2 : (encodeEF3_24 a).extract 16 24 = b2 := by
    have htot : (encodeEF3_24 a).size = 24 := mrh3_encodeEF3_24_size a
    have hr := mrh3_ba_extract_right (a := b0 ++ b1) (b := b2) (by rw [mrh3_ba_size_append, hsz, hsz])
    change ((b0 ++ b1) ++ b2).extract 16 24 = b2
    have htot2 : ((b0 ++ b1) ++ b2).size = 24 := htot
    rw [← htot2]; exact hr
  unfold decodeEF3_24; rw [he0, he1, he2]
  have hd : ∀ (x : Int), FpCanon x →
      decodeScriptNum (ByteArray.mk (encodeNatFixed 8 x.toNat).toArray ++ ByteArray.mk #[0x00]) = x := by
    intro x hx
    have hlt := fpCanon_toNat_lt hx
    have h9 : encodeNatFixed 8 x.toNat ++ [0x00] = encodeNatFixed 9 x.toNat := by
      have hgen : ∀ (k n : Nat), n < 256 ^ k → encodeNatFixed k n ++ [0x00] = encodeNatFixed (k + 1) n := by
        intro k; induction k with
        | zero => intro n hn; have hn0 : n = 0 := Nat.lt_one_iff.mp hn; rw [hn0]; rfl
        | succ k' ih =>
          intro n hn; unfold encodeNatFixed; rw [List.cons_append]; congr 1
          exact ih (n / 256) (by have hp : 256 ^ (k' + 1) = 256 ^ k' * 256 := Nat.pow_succ _ _; omega)
      exact hgen 8 x.toNat (by omega)
    have hba : ByteArray.mk (encodeNatFixed 8 x.toNat).toArray ++ ByteArray.mk #[0x00] =
        ByteArray.mk (encodeNatFixed 9 x.toNat).toArray := by
      apply ba_ext; apply Array.toList_inj.mp
      simp only [ba_data_append, Array.toList_append, List.toList_toArray]; exact h9
    rw [hba]; unfold decodeScriptNum; simp only [List.toList_toArray]
    rw [decodeScriptNumBytes_encodeNatFixed 8 x.toNat (Nat.lt_trans hlt (by decide)), ofNat_toNat_eq hx.1]
  rw [hd a.c0 ha.1, hd a.c1 ha.2.1, hd a.c2 ha.2.2]

private theorem mrh3_encodeNatFixed_decodeNatLE : ∀ (k : Nat) (l : List UInt8),
    l.length = k → encodeNatFixed k (decodeNatLE l) = l
  | 0, [], _ => rfl
  | _ + 1, [], h => by simp at h
  | 0, _ :: _, h => by simp at h
  | k + 1, b :: tl, h => by
    simp only [decodeNatLE, encodeNatFixed]
    have hlt : b.toNat < 256 := b.toNat_lt
    have hmod : (b.toNat + 256 * decodeNatLE tl) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decodeNatLE tl) / 256 = decodeNatLE tl := by omega
    rw [hmod, hdiv, mrh3_encodeNatFixed_decodeNatLE k tl (by simp at h; omega)]
    have hb : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    rw [hb]

theorem mrh3_encodeEF3_24_decode (bs : ByteArray) (hbs : bs.size = 24) :
    encodeEF3_24 (decodeEF3_24 bs) = bs := by
  have hchunk : ∀ (s e : Nat), e - s = 8 → e ≤ 24 →
      ByteArray.mk (encodeNatFixed 8 (decodeScriptNum (bs.extract s e ++ ByteArray.mk #[0x00])).toNat).toArray =
      bs.extract s e := by
    intro s e hdiff hle
    have hsz : (bs.extract s e).size = 8 := by rw [ba_size_extract bs s e (by omega), hbs]; omega
    have hdec : decodeScriptNum (bs.extract s e ++ ByteArray.mk #[0x00]) =
        Int.ofNat (decodeNatLE (bs.extract s e).data.toList) :=
      decodeScriptNum_append_zero (bs.extract s e)
    have hlen8 : (bs.extract s e).data.toList.length = 8 := hsz
    rw [hdec, Int.ofNat_eq_natCast, Int.toNat_natCast, mrh3_encodeNatFixed_decodeNatLE 8 _ hlen8]
  unfold encodeEF3_24 encodeFp8 decodeEF3_24; dsimp only
  rw [hchunk 0 8 (by decide) (by decide), hchunk 8 16 (by decide) (by decide), hchunk 16 24 (by decide) (by decide)]
  apply ba_ext; apply Array.toList_inj.mp
  simp only [ba_data_append, Array.toList_append]
  rw [ba_data_extract bs 0 8 (by decide), ba_data_extract bs 8 16 (by decide), ba_data_extract bs 16 24 (by decide)]
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  have hlen : bs.data.toList.length = 24 := hbs
  have hsp1 : bs.data.toList.take 8 ++ (bs.data.toList.drop 8).take 8 = bs.data.toList.take 16 := by
    have h := (List.take_add (i := 8) (j := 8) (l := bs.data.toList)).symm
    simpa only [show 8 + 8 = 16 by rfl] using h
  have hsp2 : bs.data.toList.take 16 ++ (bs.data.toList.drop 16).take 8 = bs.data.toList.take 24 := by
    have h := (List.take_add (i := 16) (j := 8) (l := bs.data.toList)).symm
    simpa only [show 16 + 8 = 24 by rfl] using h
  rw [hsp1, hsp2, ← hlen, List.take_length]

theorem mrh3_rt_begin {ops ip cs stk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opBegin)
    (hrest : RunsTo c
      { ops := ops, ip := ip + 1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .loop ip false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have h1 : RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .loop ip false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opBegin rfl hip hop
    unfold stepOne; simp [hact]
  exact runsTo_trans h1 hrest

theorem mrh3_until_true {ops ip lp cs stk alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop lp false :: ctrl) = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := encodeBool true :: stk, altStack := alt,
        controlStack := .loop lp false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne; have htb : toBool (encodeBool true) = true := rfl; simp [hact, htb]

theorem mrh3_until_false {ops ip lp cs stk alt ctrl fn tx idx cfg}
    (hact : executionIsActive (.loop lp false :: ctrl) = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opUntil) :
    RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := encodeBool false :: stk, altStack := alt,
        controlStack := .loop lp false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := lp + 1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .loop lp false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply runsTo_step_eq _ _ .opUntil rfl hip hop
  unfold stepOne; have htb : toBool (encodeBool false) = false := rfl; simp [hact, htb]

theorem mrh3_sqzEfVec_props (ks : List Nat) (st acc : ByteArray)
    (hok : (sqzEfVec ks st acc).1)
    (haccCan : ∀ i, 24 * (i + 1) ≤ acc.size → (decodeEF3_24 (acc.extract (24 * i) (24 * (i + 1)))).canonical)
    (haccMod : acc.size % 24 = 0) :
    let (_, (st', acc'), _) := sqzEfVec ks st acc
    (ks ≠ [] → st'.size = 32) ∧
    acc'.size = acc.size + 24 * ks.length ∧
    (∀ i, 24 * (i + 1) ≤ acc'.size → (decodeEF3_24 (acc'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ks generalizing st acc with
  | nil => refine ⟨fun h => absurd rfl h, by simp [sqzEfVec], haccCan⟩
  | cons k rest ih =>
    rcases hok with ⟨haccK, _, hokRest⟩
    let st1 := (sqzEfIter k st).1; let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical k st haccK
    have hacc1Sz : acc1.size = acc.size + 24 := by dsimp only [acc1]; rw [mrh3_ba_size_append, mrh3_encodeEF3_24_size]
    have hacc1Can : ∀ i, 24 * (i + 1) ≤ acc1.size → (decodeEF3_24 (acc1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ acc.size
      · rw [show acc1.extract (24 * i) (24 * (i + 1)) = acc.extract (24 * i) (24 * (i + 1)) from mrh3_extract_append_lt (by omega) hlt]
        exact haccCan i hlt
      · rw [show acc1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - acc.size) (24 * (i + 1) - acc.size) from mrh3_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - acc.size = 0 by omega, show 24 * (i + 1) - acc.size = 24 by omega, ← mrh3_encodeEF3_24_size r, mrh3_ba_extract_full, mrh3_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hszR, hcanR⟩ := ih st1 acc1 hokRest hacc1Can (by omega)
    refine ⟨?_, ?_, hcanR⟩
    · intro _; cases rest with | nil => exact mrh3_sqzEfIter_st_size k st | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · simp only [sqzEfVec, List.length_cons]; rw [hszR, hacc1Sz]; omega

theorem mrh3_scDeg8Spec_props (ws : List ScDeg8RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg8Spec ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg8Spec ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg8Stream ws).size = 192 * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil => refine ⟨fun h => absurd rfl h, rfl, by simp [scDeg8Spec], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm192, _, _, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg192
    let st1 := (sqzEfIter w.sqzK stObs).1; let r := (sqzEfIter w.sqzK stObs).2
    let cl1 := scDeg8RoundSpec cl (decodeEF3_24 (w.msg192.extract 0 24)) (decodeEF3List (w.msg192.extract 24 192) 7) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stObs hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [mrh3_ba_size_append, mrh3_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from mrh3_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from mrh3_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega, ← mrh3_encodeEF3_24_size r, mrh3_ba_extract_full, mrh3_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _; cases rem with | nil => exact ⟨mrh3_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩ | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg8Stream]; rw [mrh3_ba_size_append, hm192, hstrR, List.length_cons]; omega
    · simp only [scDeg8Spec, scDeg8Step, List.length_cons]; rw [hszR, hch1Sz]; omega

theorem mrh3_scDeg2Run_props (thresh : Int) (ws : List ScDeg2RoundWitness) (st : ByteArray) (cl : EF3) (ch : ByteArray)
    (hok : (scDeg2Run thresh ws st cl ch).1)
    (hchCan : ∀ i, 24 * (i + 1) ≤ ch.size → (decodeEF3_24 (ch.extract (24 * i) (24 * (i + 1)))).canonical)
    (hchMod : ch.size % 24 = 0) :
    let (_, (st', cl', ch'), _) := scDeg2Run thresh ws st cl ch
    (ws ≠ [] → st'.size = 32 ∧ cl'.canonical) ∧
    (scDeg2Stream thresh ws).size = (if thresh = 0 then 48 else 56) * ws.length ∧
    ch'.size = ch.size + 24 * ws.length ∧
    (∀ i, 24 * (i + 1) ≤ ch'.size → (decodeEF3_24 (ch'.extract (24 * i) (24 * (i + 1)))).canonical) := by
  induction ws generalizing st cl ch with
  | nil => refine ⟨fun h => absurd rfl h, by simp [scDeg2Stream], by simp [scDeg2Run], hchCan⟩
  | cons w rem ih =>
    rcases hok with ⟨⟨hm48, _, _, hpow, hsqz, _⟩, hokRem⟩
    let stObs := obsSpec st w.msg48
    let stPow := if thresh = 0 then stObs else chkPowNext stObs w.nonce8
    let st1 := (sqzEfIter w.sqzK stPow).1; let r := (sqzEfIter w.sqzK stPow).2
    let cl1 := scDeg2RoundSpec cl (decodeEF3_24 (w.msg48.extract 0 24)) (decodeEF3_24 (w.msg48.extract 24 48)) r
    let ch1 := ch ++ encodeEF3_24 r
    have hrC : r.canonical := sqzEfIter_canonical w.sqzK stPow hsqz
    have hch1Sz : ch1.size = ch.size + 24 := by dsimp only [ch1]; rw [mrh3_ba_size_append, mrh3_encodeEF3_24_size]
    have hch1Can : ∀ i, 24 * (i + 1) ≤ ch1.size → (decodeEF3_24 (ch1.extract (24 * i) (24 * (i + 1)))).canonical := by
      intro i hi
      by_cases hlt : 24 * (i + 1) ≤ ch.size
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = ch.extract (24 * i) (24 * (i + 1)) from mrh3_extract_append_lt (by omega) hlt]
        exact hchCan i hlt
      · rw [show ch1.extract (24 * i) (24 * (i + 1)) = (encodeEF3_24 r).extract (24 * i - ch.size) (24 * (i + 1) - ch.size) from mrh3_extract_append_ge (by omega) (by omega) hi]
        rw [show 24 * i - ch.size = 0 by omega, show 24 * (i + 1) - ch.size = 24 by omega, ← mrh3_encodeEF3_24_size r, mrh3_ba_extract_full, mrh3_decodeEF3_24_encode r hrC]
        exact hrC
    have ⟨hstR, hstrR, hszR, hcanR⟩ := ih st1 cl1 ch1 hokRem hch1Can (by omega)
    refine ⟨?_, ?_, ?_, hcanR⟩
    · intro _; cases rem with | nil => exact ⟨mrh3_sqzEfIter_st_size _ _, EF3.add_canonical _ _⟩ | cons _ _ => exact hstR (List.cons_ne_nil _ _)
    · dsimp only [scDeg2Stream]; rw [mrh3_ba_size_append, hstrR, List.length_cons]
      by_cases hth : thresh = 0
      · simp only [hth, ↓reduceIte]; rw [hm48]; omega
      · simp only [hth, ↓reduceIte]; rw [mrh3_ba_size_append, hm48, (hpow hth).1]; omega
    · simp only [scDeg2Run, scDeg2Step, List.length_cons]; rw [hszR, hch1Sz]; omega

/-! ## Section 1: Phase 1 (`ip = 0 → 65`) & Phase 2 (`ip = 65 → 153`) -/

theorem mv3_fn87_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (shared phead prog320 pub96 : ByteArray) (alt : List ByteArray)
    (hpubSz : pub96.size = 96) (hprogSz : prog320.size = 320)
    (hprogHash : Sha256.sha256 prog320 = pub96.extract 0 32)
    (hctlValid : mv3ProgCtlValid (prog320.extract 0 64))
    (hprogCan : ∀ i < 32, FpCanon (Int.ofNat (decodeNatLE ((prog320.extract 64 320).extract (8 * i) (8 * (i + 1))).data.toList)))
    (hstCan : ∀ i < 8, FpCanon (Int.ofNat (decodeNatLE ((pub96.extract 32 96).extract (8 * i) (8 * (i + 1))).data.toList)))
    (hpheadSz : phead.size = 7144) :
    ∃ c1, RunsTo c1
      { ops := mv3FnOps_87, ip := 0, codeSep := cs,
        stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 65, codeSep := cs,
        stack := [shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk1 := mv3FnLookup_of_hasTable htbl mv3FnLookup_1
  have hf1 := fitsNum_small 1 (by decide); have hf2 := fitsNum_small 2 (by decide)
  have hf3 := fitsNum_small 3 (by decide); have hf4 := fitsNum_small 4 (by decide)
  have hf32 := fitsNum_small 32 (by decide); have hf64 := fitsNum_small 64 (by decide)
  have hf96 := fitsNum_small 96 (by decide); have hf320 := fitsNum_small 320 (by decide)
  have hf7144 := fitsNum_small 7144 (by decide)
  have hctlSz : (prog320.extract 0 64).size = 64 := by rw [ba_size_extract _ 0 64 (by decide), hprogSz]; decide
  have himmSz : (prog320.extract 64 320).size = 256 := by rw [ba_size_extract _ 64 320 (by decide), hprogSz]; decide
  have hstSz : (pub96.extract 32 96).size = 64 := by rw [ba_size_extract _ 32 96 (by decide), hpubSz]; decide
  obtain ⟨cCtl, _, hCtl⟩ := mv3Fn87_progCtlCheck_runsTo tx idx cfg hcfg fn cs ctrl hact
    (prog320.extract 0 64) [prog320.extract 64 320, pub96.extract 32 96, shared, phead, prog320, pub96] alt hctlSz hctlValid
  have hPre : RunsTo 23
      { ops := mv3FnOps_87, ip := 0, codeSep := cs,
        stack := [shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 23, codeSep := cs,
        stack := [prog320.extract 0 64, prog320.extract 64 320, pub96.extract 32 96, shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))) (by decide)
    apply rt_depth hact (ip87 0 (by decide)) (mv3Fn87_op_c0 0 (by decide))
    apply rt_smallInt 4 hact (ip87 1 (by decide)) (mv3Fn87_op_c0 1 (by decide))
    apply rt_numEqVerify hcfg hact (ip87 2 (by decide)) (mv3Fn87_op_c0 2 (by decide)) hf4 hf4 rfl
    apply rt_smallInt 3 hact (ip87 3 (by decide)) (mv3Fn87_op_c0 3 (by decide))
    apply rt_pick hcfg hact (ip87 4 (by decide)) (mv3Fn87_op_c0 4 (by decide)) hf3 (n := 3) rfl
    apply rt_size hact (ip87 5 (by decide)) (mv3Fn87_op_c0 5 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (ip87 6 (by decide)) (mv3Fn87_op_c0 6 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_96, show pub96.data.size = 96 from hpubSz]
    apply rt_numEqVerify hcfg hact (ip87 7 (by decide)) (mv3Fn87_op_c0 7 (by decide)) hf96 hf96 rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip87 8 (by decide)) (mv3Fn87_op_c0 8 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_32]
    apply rt_split hcfg hact (ip87 9 (by decide)) (mv3Fn87_op_c0 9 (by decide)) hf32 (by omega)
    rw [hpubSz]
    apply rt_smallInt 4 hact (ip87 10 (by decide)) (mv3Fn87_op_c0 10 (by decide))
    apply rt_pick hcfg hact (ip87 11 (by decide)) (mv3Fn87_op_c0 11 (by decide)) hf4 (n := 4) rfl
    apply rt_size hact (ip87 12 (by decide)) (mv3Fn87_op_c0 12 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x40, 0x01]) hcfg hact (ip87 13 (by decide)) (mv3Fn87_op_c0 13 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_320, show prog320.data.size = 320 from hprogSz]
    apply rt_numEqVerify hcfg hact (ip87 14 (by decide)) (mv3Fn87_op_c0 14 (by decide)) hf320 hf320 rfl
    apply rt_dup hact (ip87 15 (by decide)) (mv3Fn87_op_c0 15 (by decide))
    apply rt_sha256 hact (ip87 16 (by decide)) (mv3Fn87_op_c0 16 (by decide))
    apply rt_smallInt 3 hact (ip87 17 (by decide)) (mv3Fn87_op_c0 17 (by decide))
    apply rt_roll hcfg hact (ip87 18 (by decide)) (mv3Fn87_op_c0 18 (by decide)) hf3 (n := 3) rfl
    apply rt_eqVerify hact (ip87 19 (by decide)) (mv3Fn87_op_c0 19 (by decide)) hprogHash
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (ip87 20 (by decide)) (mv3Fn87_op_c0 20 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_64]
    apply rt_split hcfg hact (ip87 21 (by decide)) (mv3Fn87_op_c0 21 (by decide)) hf64 (by omega)
    rw [hprogSz]
    apply rt_swap hact (ip87 22 (by decide)) (mv3Fn87_op_c0 22 (by decide))
    exact runsTo_refl _
  have hPost : RunsTo 817
      { ops := mv3FnOps_87, ip := 52, codeSep := cs,
        stack := [prog320.extract 64 320, pub96.extract 32 96, shared, phead, prog320, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 65, codeSep := cs,
        stack := [shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(2+20*32)+(1+(1+(2+20*8)+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (ip87 52 (by decide)) (mv3Fn87_op_c1 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn1_CHK_U64_LOOP hact (ip87 53 (by decide)) (mv3Fn87_op_c1 13 (by decide)) hlk1 decode_mv3FnBody_1
      ⟨hcfg, htbl, rfl, rfl, prog320.extract 64 320, 32, [pub96.extract 32 96, shared, phead, prog320, pub96],
       by decide, himmSz, by omega, hprogCan, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (ip87 54 (by decide)) (mv3Fn87_op_c1 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn1_CHK_U64_LOOP hact (ip87 55 (by decide)) (mv3Fn87_op_c1 15 (by decide)) hlk1 decode_mv3FnBody_1
      ⟨hcfg, htbl, rfl, rfl, pub96.extract 32 96, 8, [shared, phead, prog320, pub96],
       by decide, hstSz, by omega, hstCan, rfl, rfl, rfl⟩
    apply rt_smallInt 1 hact (ip87 56 (by decide)) (mv3Fn87_op_c1 16 (by decide))
    apply rt_pick hcfg hact (ip87 57 (by decide)) (mv3Fn87_op_c1 17 (by decide)) hf1 (n := 1) rfl
    apply rt_size hact (ip87 58 (by decide)) (mv3Fn87_op_c1 18 (by decide))
    apply rt_nip hact (ip87 59 (by decide)) (mv3Fn87_op_c1 19 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x1b]) hcfg hact (ip87 60 (by decide)) (mv3Fn87_op_c1 20 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_7144, show phead.data.size = 7144 from hpheadSz]
    apply rt_numEqVerify hcfg hact (ip87 61 (by decide)) (mv3Fn87_op_c1 21 (by decide)) hf7144 hf7144 rfl
    apply rt_smallInt 2 hact (ip87 62 (by decide)) (mv3Fn87_op_c1 22 (by decide))
    apply rt_roll hcfg hact (ip87 63 (by decide)) (mv3Fn87_op_c1 23 (by decide)) hf2 (n := 2) rfl
    apply rt_drop hact (ip87 64 (by decide)) (mv3Fn87_op_c1 24 (by decide))
    exact runsTo_refl _
  exact ⟨_, runsTo_trans (runsTo_trans hPre hCtl) hPost⟩

theorem mv3_fn87_phase2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (shared phead pub96 : ByteArray) (alt : List ByteArray)
    (hpubSz : pub96.size = 96)
    (hpos : 1 ≤ tx.outputs.size) (hltN : tx.outputs.size < 100000)
    (hokAll : ∀ k : Nat, (hk : k < tx.outputs.size) → OkCtxOutput (tx.outputs[k]'hk))
    (htotSz : (serializeOutputsVm tx.outputs).size ≤ 10000) :
    ∃ c2, RunsTo c2
      { ops := mv3FnOps_87, ip := 65, codeSep := cs,
        stack := [shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 153, codeSep := cs,
        stack := [miniVmV3RoleHeadInitSt tx pub96, shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let h := Sha256.sha256 (serializeOutputsVm tx.outputs)
  have hhSz : h.size = 32 := sha256_size _
  have hf4 := fitsNum_small 4 (by decide); have hf7 := fitsNum_small 7 (by decide)
  have hs1 : (h.extract 7 32).size = 25 := by rw [ba_size_extract h 7 32 (by decide), hhSz]; decide
  have he1 : (h.extract 7 32).extract 0 7 = h.extract 7 14 := ba_extract_extract h 7 32 0 7 (by decide) (by decide)
  have hr1 : (h.extract 7 32).extract 7 (h.extract 7 32).size = h.extract 14 32 := by
    rw [hs1]; exact ba_extract_extract h 7 32 7 18 (by decide) (by decide)
  have hs2 : (h.extract 14 32).size = 18 := by rw [ba_size_extract h 14 32 (by decide), hhSz]; decide
  have he2 : (h.extract 14 32).extract 0 7 = h.extract 14 21 := ba_extract_extract h 14 32 0 7 (by decide) (by decide)
  have hr2 : (h.extract 14 32).extract 7 (h.extract 14 32).size = h.extract 21 32 := by
    rw [hs2]; exact ba_extract_extract h 14 32 7 11 (by decide) (by decide)
  have he3 : (h.extract 21 32).extract 0 7 = h.extract 21 28 := ba_extract_extract h 21 32 0 7 (by decide) (by decide)
  have hl0Sz : (h.extract 0 7).size = 7 := by rw [ba_size_extract h 0 7 (by decide), hhSz]; decide
  have hl1Sz : (h.extract 7 14).size = 7 := by rw [ba_size_extract h 7 14 (by decide), hhSz]; decide
  have hl2Sz : (h.extract 14 21).size = 7 := by rw [ba_size_extract h 14 21 (by decide), hhSz]; decide
  have hl3Sz : (h.extract 21 28).size = 7 := by rw [ba_size_extract h 21 28 (by decide), hhSz]; decide
  have hzeroSz : (ByteArray.mk #[0x00]).size = 1 := rfl
  have hinitSz : mv3InitStBytes.size = 32 := rfl
  have hctSz : (ctxHashToLanes32 h).size = 32 := by
    unfold ctxHashToLanes32; simp only [mrh3_ba_size_append, hl0Sz, hl1Sz, hl2Sz, hl3Sz, hzeroSz]
  obtain ⟨cCtx, _, hCtx⟩ := mv3Fn87_ctxLoop_runsTo tx idx cfg hcfg fn cs ctrl hact [shared, phead, pub96] alt hpos hltN hokAll htotSz
  have hLanes : RunsTo 35
      { ops := mv3FnOps_87, ip := 118, codeSep := cs,
        stack := [h, shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 153, codeSep := cs,
        stack := [miniVmV3RoleHeadInitSt tx pub96, shared, phead, pub96], altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 7 hact (ip87 118 (by decide)) (mv3Fn87_op_c2 38 (by decide))
    apply rt_split hcfg hact (ip87 119 (by decide)) (mv3Fn87_op_c2 39 (by decide)) hf7 (by rw [hhSz]; decide)
    rw [hhSz]
    apply rt_smallInt 7 hact (ip87 120 (by decide)) (mv3Fn87_op_c3 0 (by decide))
    apply rt_split hcfg hact (ip87 121 (by decide)) (mv3Fn87_op_c3 1 (by decide)) hf7 (by rw [hs1]; decide)
    rw [he1, hr1]
    apply rt_smallInt 7 hact (ip87 122 (by decide)) (mv3Fn87_op_c3 2 (by decide))
    apply rt_split hcfg hact (ip87 123 (by decide)) (mv3Fn87_op_c3 3 (by decide)) hf7 (by rw [hs2]; decide)
    rw [he2, hr2]
    apply rt_smallInt 7 hact (ip87 124 (by decide)) (mv3Fn87_op_c3 4 (by decide))
    apply rt_split hcfg hact (ip87 125 (by decide)) (mv3Fn87_op_c3 5 (by decide)) hf7 (by rw [ba_size_extract h 21 32 (by decide), hhSz]; decide)
    rw [he3]
    apply rt_drop hact (ip87 126 (by decide)) (mv3Fn87_op_c3 6 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip87 127 (by decide)) (mv3Fn87_op_c3 7 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (ip87 128 (by decide)) (mv3Fn87_op_c3 8 (by decide)) (by change (h.extract 21 28 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh3_ba_size_append, hl3Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 129 (by decide)) (mv3Fn87_op_c3 9 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip87 130 (by decide)) (mv3Fn87_op_c3 10 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (ip87 131 (by decide)) (mv3Fn87_op_c3 11 (by decide)) (by change (h.extract 14 21 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh3_ba_size_append, hl2Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 132 (by decide)) (mv3Fn87_op_c3 12 (by decide))
    apply rt_cat hcfg hact (ip87 133 (by decide)) (mv3Fn87_op_c3 13 (by decide)) (by change ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00])).size ≤ 10000; simp only [mrh3_ba_size_append, hl2Sz, hl3Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 134 (by decide)) (mv3Fn87_op_c3 14 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip87 135 (by decide)) (mv3Fn87_op_c3 15 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (ip87 136 (by decide)) (mv3Fn87_op_c3 16 (by decide)) (by change (h.extract 7 14 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh3_ba_size_append, hl1Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 137 (by decide)) (mv3Fn87_op_c3 17 (by decide))
    apply rt_cat hcfg hact (ip87 138 (by decide)) (mv3Fn87_op_c3 18 (by decide)) (by change ((h.extract 7 14 ++ ByteArray.mk #[0x00]) ++ ((h.extract 14 21 ++ ByteArray.mk #[0x00]) ++ (h.extract 21 28 ++ ByteArray.mk #[0x00]))).size ≤ 10000; simp only [mrh3_ba_size_append, hl1Sz, hl2Sz, hl3Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 139 (by decide)) (mv3Fn87_op_c3 19 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip87 140 (by decide)) (mv3Fn87_op_c3 20 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (ip87 141 (by decide)) (mv3Fn87_op_c3 21 (by decide)) (by change (h.extract 0 7 ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh3_ba_size_append, hl0Sz, hzeroSz]; decide)
    apply rt_swap hact (ip87 142 (by decide)) (mv3Fn87_op_c3 22 (by decide))
    apply rt_cat hcfg hact (ip87 143 (by decide)) (mv3Fn87_op_c3 23 (by decide)) (by change (ctxHashToLanes32 h).size ≤ 10000; rw [hctSz]; decide)
    apply rt_push (.direct 32) mv3InitStBytes hcfg hact (ip87 144 (by decide)) (mv3Fn87_op_c3 24 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (ip87 145 (by decide)) (mv3Fn87_op_c3 25 (by decide)) (by decide) (by decide)
    apply rt_cat hcfg hact (ip87 146 (by decide)) (mv3Fn87_op_c3 26 (by decide)) (by change (mv3InitStBytes ++ ByteArray.mk #[0x00]).size ≤ 10000; rw [mrh3_ba_size_append, hinitSz, hzeroSz]; decide)
    apply rt_smallInt 4 hact (ip87 147 (by decide)) (mv3Fn87_op_c3 27 (by decide))
    apply rt_pick hcfg hact (ip87 148 (by decide)) (mv3Fn87_op_c3 28 (by decide)) hf4 (n := 4) rfl
    apply rt_cat hcfg hact (ip87 149 (by decide)) (mv3Fn87_op_c3 29 (by decide)) (by change ((mv3InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96).size ≤ 10000; simp only [mrh3_ba_size_append, hinitSz, hpubSz, hzeroSz]; decide)
    apply rt_swap hact (ip87 150 (by decide)) (mv3Fn87_op_c3 30 (by decide))
    apply rt_cat hcfg hact (ip87 151 (by decide)) (mv3Fn87_op_c3 31 (by decide)) (by change (((mv3InitStBytes ++ ByteArray.mk #[0x00]) ++ pub96) ++ ctxHashToLanes32 h).size ≤ 10000; simp only [mrh3_ba_size_append, hinitSz, hpubSz, hctSz, hzeroSz]; decide)
    apply rt_sha256 hact (ip87 152 (by decide)) (mv3Fn87_op_c3 32 (by decide))
    exact runsTo_refl _
  exact ⟨_, runsTo_trans hCtx hLanes⟩

/-! ## Section 2: Phase 3 (`ip = 153 → 218`, Zero-Check `SC_DEG8` + `outerEvals`) -/

private theorem mv3_fn87_sqz6_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (ks : List Nat) (st acc : ByteArray),
      ks ≠ [] → ks.length ≤ 16 → st.size = 32 → (sqzEfVec ks st acc).1 →
      RunsTo (sqzEfVec ks st acc).2.2
        { ops := mv3FnOps_87, ip := 167, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ks.length) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 166 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 181, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat 0) :: (sqzEfVec ks st acc).2.1.2 :: (sqzEfVec ks st acc).2.1.1 :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 166 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk47 := mv3FnLookup_of_hasTable htbl mv3FnLookup_47
  have hlk43 := mrh3_lk_small htbl 4 0x04 mv3FnBody_43 mrh3_enc_4 mv3FnLookup_43
  have hf3 := fitsNum_small 3 (by decide)
  intro ks; induction ks with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons k rem ih =>
    intro st acc _ hksLe hstSz hok
    simp only [sqzEfVec] at hok ⊢
    rcases hok with ⟨hacc, hacc1Sz, hokRem⟩
    let st1 := (sqzEfIter k st).1; let r := (sqzEfIter k st).2
    let acc1 := acc ++ encodeEF3_24 r
    have hst1Sz : st1.size = 32 := mrh3_sqzEfIter_st_size k st
    have hrC : r.canonical := sqzEfIter_canonical k st hacc
    have hfLen := fitsNum_small (rem.length + 1) (by simp only [List.length_cons] at hksLe; omega)
    have hfRem := fitsNum_small rem.length (by simp only [List.length_cons] at hksLe; omega)
    have hStepPre : RunsTo (34 + 39 * (k + 1))
        { ops := mv3FnOps_87, ip := 167, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: st :: rest,
          altStack := alt, controlStack := .loop 166 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 180, codeSep := cs,
          stack := encodeBool (rem.length == 0) :: encodeScriptNum (Int.ofNat rem.length) :: acc1 :: st1 :: rest,
          altStack := alt, controlStack := .loop 166 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 39 * (k + 1)) + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by omega)
      apply rt_rot hactL (ip87 167 (by decide)) (mv3Fn87_op_c4 7 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hactL (ip87 168 (by decide)) (mv3Fn87_op_c4 8 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn47_SQZ_EF hactL (ip87 169 (by decide)) (mv3Fn87_op_c4 9 (by decide)) hlk47 decode_mv3FnBody_47
        ⟨hcfg, rfl, rfl, k, st, encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, by omega, hacc, rfl, rfl, rfl⟩
      apply rt_smallInt 4 hactL (ip87 170 (by decide)) (mv3Fn87_op_c4 10 (by decide))
      apply rt_invoke cert_mv3_fn43_PK_EF hactL (ip87 171 (by decide)) (mv3Fn87_op_c4 11 (by decide)) hlk43 decode_mv3FnBody_43
        ⟨hcfg, rfl, rfl, rfl, r, st1 :: encodeScriptNum (Int.ofNat (rem.length + 1)) :: acc :: rest, hrC, rfl, rfl⟩
      apply rt_smallInt 3 hactL (ip87 172 (by decide)) (mv3Fn87_op_c4 12 (by decide))
      apply rt_roll hcfg hactL (ip87 173 (by decide)) (mv3Fn87_op_c4 13 (by decide)) hf3 (n := 3) rfl
      apply rt_swap hactL (ip87 174 (by decide)) (mv3Fn87_op_c4 14 (by decide))
      apply rt_cat hcfg hactL (ip87 175 (by decide)) (mv3Fn87_op_c4 15 (by decide)) (by exact hacc1Sz)
      apply rt_rot hactL (ip87 176 (by decide)) (mv3Fn87_op_c4 16 (by decide))
      apply rt_1sub hcfg hactL (ip87 177 (by decide)) (mv3Fn87_op_c4 17 (by decide)) hfLen (by rw [mrh3_ofNat_succ_sub_one]; exact hfRem)
      rw [mrh3_ofNat_succ_sub_one]
      apply rt_dup hactL (ip87 178 (by decide)) (mv3Fn87_op_c4 18 (by decide))
      apply rt_not hcfg hactL (ip87 179 (by decide)) (mv3Fn87_op_c4 19 (by decide)) hfRem
      rw [mrh3_encodeNotInt_nat rem.length]
      exact runsTo_refl _
    cases rem with
    | nil =>
      simp only [List.length_nil, sqzEfVec] at hStepPre ⊢
      exact rt_cast_cost (by omega) (runsTo_trans hStepPre (mrh3_until_true hactL (ip87 180 (by decide)) (mv3Fn87_op_c4 20 (by decide))))
    | cons k2 rem2 =>
      have hF : ((k2 :: rem2).length == 0) = false := rfl
      rw [hF] at hStepPre
      have hRest := ih st1 acc1 (List.cons_ne_nil _ _) (by simp only [List.length_cons] at hksLe ⊢; omega) hst1Sz hokRem
      exact rt_cast_cost (by change (34 + 39 * (k + 1) + 1) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2 = (35 + 39 * (k + 1)) + (sqzEfVec (k2 :: rem2) st1 acc1).2.2; omega)
        (runsTo_trans (runsTo_trans hStepPre (mrh3_until_false hactL (ip87 180 (by decide)) (mv3Fn87_op_c4 20 (by decide)))) hRest)

private theorem mrh3_cost_p3pre (kAlpha cZc : Nat) :
    1+(1+(1+(1+(1+(1+(1+(1+(1+6+(1+(1+(40+39*(kAlpha+1))+(1+(1+(1+(cZc+(1+(1+0)))))))))))))))) =
    62 + 39 * (kAlpha + 1) + cZc := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

theorem mv3_fn87_phase3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st0 rt0 g0 outerEvals pRem4 shared pub96 : ByteArray) (alt : List ByteArray)
    (kAlpha : Nat) (ksZc : List Nat) (kEtaZc : Nat) (wsDeg8 : List ScDeg8RoundWitness)
    (hst0Sz : st0.size = 32) (hrt0Sz : rt0.size = 32) (hg0Sz : g0.size = 24)
    (hg0Can : (decodeEF3_24 g0).canonical) (houterSz : outerEvals.size = 1584)
    (hp2Le : (g0 ++ (scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4))).size ≤ 10000)
    (hksLen : ksZc.length = 6) (hwsLen : wsDeg8.length = 7)
    (haccAlpha : SqzAcceptsAt kAlpha (obsSpec (obsSpec st0 rt0) g0))
    (hokZc : (sqzEfVec ksZc (sqzEfIter kAlpha (obsSpec (obsSpec st0 rt0) g0)).1 ByteArray.empty).1)
    (haccEta : SqzAcceptsAt kEtaZc (sqzEfVec ksZc (sqzEfIter kAlpha (obsSpec (obsSpec st0 rt0) g0)).1 ByteArray.empty).2.1.1)
    (hokDeg8 :
      let r2 := sqzEfIter kAlpha (obsSpec (obsSpec st0 rt0) g0)
      let r3 := sqzEfVec ksZc r2.1 ByteArray.empty
      let r4 := sqzEfIter kEtaZc r3.2.1.1
      (scDeg8Spec wsDeg8 r4.1 (EF3.mul r4.2 (decodeEF3_24 g0)) ByteArray.empty).1) :
    let st1 := obsSpec st0 rt0
    let st1' := obsSpec st1 g0
    let r2 := sqzEfIter kAlpha st1'
    let r3 := sqzEfVec ksZc r2.1 ByteArray.empty
    let r4 := sqzEfIter kEtaZc r3.2.1.1
    let clZc0 := EF3.mul r4.2 (decodeEF3_24 g0)
    let r5 := scDeg8Spec wsDeg8 r4.1 clZc0 ByteArray.empty
    let st6 := obsSpec r5.2.1.1 outerEvals
    ∃ c3, RunsTo c3
      { ops := mv3FnOps_87, ip := 153, codeSep := cs,
        stack := [st0, shared, (rt0 ++ g0 ++ (scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4))), pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 218, codeSep := cs,
        stack := [st6, pRem4, outerEvals, r5.2.1.2.2,
                  encodeScriptNum r5.2.1.2.1.c2, encodeScriptNum r5.2.1.2.1.c1, encodeScriptNum r5.2.1.2.1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 r4.2 :: r3.2.1.2 :: encodeEF3_24 r2.2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let pRem2 := scDeg8Stream wsDeg8 ++ (outerEvals ++ pRem4)
  let st1 := obsSpec st0 rt0
  let st1' := obsSpec st1 g0
  let st2 := (sqzEfIter kAlpha st1').1; let alpha := (sqzEfIter kAlpha st1').2
  let st3 := (sqzEfVec ksZc st2 ByteArray.empty).2.1.1
  let zcR6 := (sqzEfVec ksZc st2 ByteArray.empty).2.1.2
  let st4 := (sqzEfIter kEtaZc st3).1; let etaZc := (sqzEfIter kEtaZc st3).2
  let clZc0 := EF3.mul etaZc (decodeEF3_24 g0)
  let st5 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.1
  let clZc1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.1
  let rx1 := (scDeg8Spec wsDeg8 st4 clZc0 ByteArray.empty).2.1.2.2
  have hst1Sz : st1.size = 32 := sha256_size _
  have hst2Sz : st2.size = 32 := mrh3_sqzEfIter_st_size kAlpha st1'
  have hksNe : ksZc ≠ [] := by intro h; rw [h] at hksLen; simp at hksLen
  have hwsNe : wsDeg8 ≠ [] := by intro h; rw [h] at hwsLen; simp at hwsLen
  have hEmptyCan : ∀ i, 24 * (i + 1) ≤ ByteArray.empty.size → (decodeEF3_24 (ByteArray.empty.extract (24 * i) (24 * (i + 1)))).canonical :=
    fun _ hi => absurd hi (by change ¬ (24 * (_ + 1) ≤ 0); omega)
  have hEmptyMod : ByteArray.empty.size % 24 = 0 := rfl
  have hZcP := mrh3_sqzEfVec_props ksZc st2 ByteArray.empty hokZc hEmptyCan hEmptyMod
  have hst3Sz : st3.size = 32 := hZcP.1 hksNe
  have hetaC : etaZc.canonical := sqzEfIter_canonical kEtaZc st3 haccEta
  have hst4Sz : st4.size = 32 := mrh3_sqzEfIter_st_size kEtaZc st3
  have hcl0C : clZc0.canonical := EF3.mul_canonical etaZc (decodeEF3_24 g0)
  have hDegP := mrh3_scDeg8Spec_props wsDeg8 st4 clZc0 ByteArray.empty hokDeg8 hEmptyCan hEmptyMod
  have hst5Sz : st5.size = 32 := (hDegP.1 hwsNe).1
  have hlk46 := mv3FnLookup_of_hasTable htbl mv3FnLookup_46
  have hlk9 := mv3FnLookup_of_hasTable htbl mv3FnLookup_9
  have hlk47 := mv3FnLookup_of_hasTable htbl mv3FnLookup_47
  have hlk43 := mrh3_lk_small htbl 4 0x04 mv3FnBody_43 mrh3_enc_4 mv3FnLookup_43
  have hlk42 := mrh3_lk_small htbl 9 0x09 mv3FnBody_42 mrh3_enc_9 mv3FnLookup_42
  have hlk35 := mrh3_lk_small htbl 1 0x01 mv3FnBody_35 mrh3_enc_1 mv3FnLookup_35
  have hlk80 := mv3FnLookup_of_hasTable htbl mv3FnLookup_80
  have hlk3 := mv3FnLookup_of_hasTable htbl mv3FnLookup_3
  have hf2 := fitsNum_small 2 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf32 := fitsNum_small 32 (by decide); have hf1584 := fitsNum_small 1584 (by decide)
  have hp1Eq : (rt0 ++ g0 ++ pRem2) = rt0 ++ (g0 ++ pRem2) := mrh3_ba_append_assoc rt0 g0 pRem2
  have hp1Sz : 32 ≤ (rt0 ++ g0 ++ pRem2).size := by rw [hp1Eq, mrh3_ba_size_append, hrt0Sz]; omega
  obtain ⟨cDeg8, hDeg8⟩ := cert_mv3_fn80_SC_DEG8 tx idx cfg hcfg fn htbl cs
    (.callFrame mv3FnOps_87 213 cs :: ctrl) (by simpa [executionIsActive] using hact)
    wsDeg8 st4 (outerEvals ++ pRem4) clZc0 [g0, rt0, shared, pub96]
    (encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt)
    (by omega) (by omega) (by omega) hcl0C hokDeg8
  rw [hwsLen] at hDeg8
  have hInv80 := invoke_spec
    { ops := mv3FnOps_87, ip := 212, codeSep := cs,
      stack := ByteArray.mk #[0x55] :: encodeScriptNum clZc0.c2 :: encodeScriptNum clZc0.c1 :: encodeScriptNum clZc0.c0 ::
               st4 :: pRem2 :: encodeScriptNum (Int.ofNat 7) :: g0 :: rt0 :: shared :: pub96 :: [],
      altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
      controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    (ByteArray.mk #[0x55]) mv3FnBody_80 mv3FnOps_80
    _ _ _ fn cDeg8 rfl hact (ip87 212 (by decide)) (mv3Fn87_op_c5 12 (by decide)) rfl hlk80 decode_mv3FnBody_80 hDeg8
  dsimp only at hInv80
  have hP3Pre : RunsTo (62 + 39 * (kAlpha + 1) + (sqzEfVec ksZc st2 ByteArray.empty).2.2)
      { ops := mv3FnOps_87, ip := 153, codeSep := cs,
        stack := [st0, shared, (rt0 ++ g0 ++ pRem2), pub96],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 183, codeSep := cs,
        stack := [st3, pRem2, g0, rt0, shared, pub96],
        altStack := zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (mrh3_cost_p3pre kAlpha (sqzEfVec ksZc st2 ByteArray.empty).2.2)
    apply rt_smallInt 2 hact (ip87 153 (by decide)) (mv3Fn87_op_c3 33 (by decide))
    apply rt_roll hcfg hact (ip87 154 (by decide)) (mv3Fn87_op_c3 34 (by decide)) hf2 (n := 2) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (ip87 155 (by decide)) (mv3Fn87_op_c3 35 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_32]
    apply rt_split hcfg hact (ip87 156 (by decide)) (mv3Fn87_op_c3 36 (by decide)) hf32 hp1Sz
    rw [hp1Eq, mrh3_ba_extract_left hrt0Sz, mrh3_ba_extract_right hrt0Sz]
    apply rt_rot hact (ip87 157 (by decide)) (mv3Fn87_op_c3 37 (by decide))
    apply rt_smallInt 2 hact (ip87 158 (by decide)) (mv3Fn87_op_c3 38 (by decide))
    apply rt_pick hcfg hact (ip87 159 (by decide)) (mv3Fn87_op_c3 39 (by decide)) hf2 (n := 2) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (ip87 160 (by decide)) (mv3Fn87_op_c4 0 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn46_OBS hact (ip87 161 (by decide)) (mv3Fn87_op_c4 1 (by decide)) hlk46 decode_mv3FnBody_46
      ⟨hcfg, rfl, rfl, rfl, rt0, st0, [g0 ++ pRem2, rt0, shared, pub96], by rw [hst0Sz, hrt0Sz]; decide, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (ip87 162 (by decide)) (mv3Fn87_op_c4 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn9_SWAP_SPLIT24_OBS_SQZ hact (ip87 163 (by decide)) (mv3Fn87_op_c4 3 (by decide)) hlk9 decode_mv3FnBody_9
      ⟨hcfg, htbl, rfl, st1, g0, pRem2, kAlpha, [rt0, shared, pub96], by rw [hst1Sz]; decide, hg0Sz, hp2Le, haccAlpha, rfl, rfl, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (ip87 164 (by decide)) (mv3Fn87_op_c4 4 (by decide)) (by decide) (by decide)
    apply rt_smallInt 6 hact (ip87 165 (by decide)) (mv3Fn87_op_c4 5 (by decide))
    apply mrh3_rt_begin hact (ip87 166 (by decide)) (mv3Fn87_op_c4 6 (by decide))
    rw [← hksLen]
    refine runsTo_trans (mv3_fn87_sqz6_loop tx idx cfg fn hcfg htbl cs ctrl hact [pRem2, g0, rt0, shared, pub96] (encodeEF3_24 alpha :: alt) ksZc st2 ByteArray.empty hksNe (by omega) hst2Sz hokZc) ?_
    apply rt_drop hact (ip87 181 (by decide)) (mv3Fn87_op_c4 21 (by decide))
    apply rt_toAlt hact (ip87 182 (by decide)) (mv3Fn87_op_c4 22 (by decide))
    exact runsTo_refl _
  have hP3Mid : RunsTo (120 + 39 * (kEtaZc + 1))
      { ops := mv3FnOps_87, ip := 183, codeSep := cs,
        stack := [st3, pRem2, g0, rt0, shared, pub96],
        altStack := zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 212, codeSep := cs,
        stack := ByteArray.mk #[0x55] :: encodeScriptNum clZc0.c2 :: encodeScriptNum clZc0.c1 :: encodeScriptNum clZc0.c0 ::
                 st4 :: pRem2 :: encodeScriptNum (Int.ofNat 7) :: g0 :: rt0 :: shared :: pub96 :: [],
        altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+39*(kEtaZc+1))+(1+(1+(1+(1+(1+(1+(1+(1+20+(1+(1+(1+(1+(1+24+(1+(1+46+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))) (by omega)
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (ip87 183 (by decide)) (mv3Fn87_op_c4 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn47_SQZ_EF hact (ip87 184 (by decide)) (mv3Fn87_op_c4 24 (by decide)) hlk47 decode_mv3FnBody_47
      ⟨hcfg, rfl, rfl, kEtaZc, st3, [pRem2, g0, rt0, shared, pub96], by omega, haccEta, rfl, rfl, rfl⟩
    apply rt_smallInt 2 hact (ip87 185 (by decide)) (mv3Fn87_op_c4 25 (by decide))
    apply rt_pick hcfg hact (ip87 186 (by decide)) (mv3Fn87_op_c4 26 (by decide)) hf2 (n := 2) rfl
    apply rt_smallInt 2 hact (ip87 187 (by decide)) (mv3Fn87_op_c4 27 (by decide))
    apply rt_pick hcfg hact (ip87 188 (by decide)) (mv3Fn87_op_c4 28 (by decide)) hf2 (n := 2) rfl
    apply rt_smallInt 2 hact (ip87 189 (by decide)) (mv3Fn87_op_c4 29 (by decide))
    apply rt_pick hcfg hact (ip87 190 (by decide)) (mv3Fn87_op_c4 30 (by decide)) hf2 (n := 2) rfl
    apply rt_smallInt 4 hact (ip87 191 (by decide)) (mv3Fn87_op_c4 31 (by decide))
    apply rt_invoke cert_mv3_fn43_PK_EF hact (ip87 192 (by decide)) (mv3Fn87_op_c4 32 (by decide)) hlk43 decode_mv3FnBody_43
      ⟨hcfg, rfl, rfl, rfl, etaZc, _, hetaC, rfl, rfl⟩
    apply rt_toAlt hact (ip87 193 (by decide)) (mv3Fn87_op_c4 33 (by decide))
    apply rt_smallInt 5 hact (ip87 194 (by decide)) (mv3Fn87_op_c4 34 (by decide))
    apply rt_pick hcfg hact (ip87 195 (by decide)) (mv3Fn87_op_c4 35 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 9 hact (ip87 196 (by decide)) (mv3Fn87_op_c4 36 (by decide))
    apply rt_invoke cert_mv3_fn42_UNP_EF hact (ip87 197 (by decide)) (mv3Fn87_op_c4 37 (by decide)) hlk42 decode_mv3FnBody_42
      ⟨hcfg, rfl, rfl, rfl, g0, _, hg0Sz, hg0Can, rfl, rfl⟩
    apply rt_smallInt 1 hact (ip87 198 (by decide)) (mv3Fn87_op_c4 38 (by decide))
    apply rt_invoke cert_mv3_fn35_MULE hact (ip87 199 (by decide)) (mv3Fn87_op_c4 39 (by decide)) hlk35 decode_mv3FnBody_35
      ⟨hcfg, htbl, rfl, rfl, rfl, etaZc, decodeEF3_24 g0, _, hetaC, hg0Can, rfl, rfl⟩
    apply rt_smallInt 7 hact (ip87 200 (by decide)) (mv3Fn87_op_c5 0 (by decide))
    apply rt_smallInt 5 hact (ip87 201 (by decide)) (mv3Fn87_op_c5 1 (by decide))
    apply rt_roll hcfg hact (ip87 202 (by decide)) (mv3Fn87_op_c5 2 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 5 hact (ip87 203 (by decide)) (mv3Fn87_op_c5 3 (by decide))
    apply rt_roll hcfg hact (ip87 204 (by decide)) (mv3Fn87_op_c5 4 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 5 hact (ip87 205 (by decide)) (mv3Fn87_op_c5 5 (by decide))
    apply rt_roll hcfg hact (ip87 206 (by decide)) (mv3Fn87_op_c5 6 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 5 hact (ip87 207 (by decide)) (mv3Fn87_op_c5 7 (by decide))
    apply rt_roll hcfg hact (ip87 208 (by decide)) (mv3Fn87_op_c5 8 (by decide)) hf5 (n := 5) rfl
    apply rt_smallInt 5 hact (ip87 209 (by decide)) (mv3Fn87_op_c5 9 (by decide))
    apply rt_roll hcfg hact (ip87 210 (by decide)) (mv3Fn87_op_c5 10 (by decide)) hf5 (n := 5) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x55]) hcfg hact (ip87 211 (by decide)) (mv3Fn87_op_c5 11 (by decide)) (by decide) (by decide)
    exact runsTo_refl _
  have hP3Post : RunsTo 18
      { ops := mv3FnOps_87, ip := 213, codeSep := cs,
        stack := [rx1, encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  st5, outerEvals ++ pRem4, g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 218, codeSep := cs,
        stack := [obsSpec st5 outerEvals, pRem4, outerEvals, rx1,
                  encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+13+0))))) (by decide)
    apply rt_smallInt 5 hact (ip87 213 (by decide)) (mv3Fn87_op_c5 13 (by decide))
    apply rt_roll hcfg hact (ip87 214 (by decide)) (mv3Fn87_op_c5 14 (by decide)) hf5 (n := 5) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x30, 0x06]) hcfg hact (ip87 215 (by decide)) (mv3Fn87_op_c5 15 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_1584]
    apply rt_push (.direct 1) (ByteArray.mk #[0x29]) hcfg hact (ip87 216 (by decide)) (mv3Fn87_op_c5 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn3_SPLIT_ROLL6_OBS hact (ip87 217 (by decide)) (mv3Fn87_op_c5 17 (by decide)) hlk3 decode_mv3FnBody_3
      ⟨hcfg, htbl, rfl, rfl, rfl, 1584, outerEvals ++ pRem4, rx1,
       encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, st5, [g0, rt0, shared, pub96],
       by rw [mrh3_ba_size_append, houterSz]; omega, hf1584, by rw [hst5Sz]; decide, rfl,
       by rw [mrh3_ba_extract_left houterSz, mrh3_ba_extract_right houterSz]⟩
    exact runsTo_refl _
  exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans hP3Pre hP3Mid) hInv80) hP3Post⟩

/-! ## Section 3: Phase 4 (`ip = 218 → 355`, `eqVal`, 12+32 `CUPK`, 22-Digit Loop & ZC Check) -/

private theorem mrh3_pack17_horner_add (x : EF3) (hx : x.canonical) :
    FitsNum x.c0 ∧ FitsNum x.c1 ∧ FitsNum x.c2 ∧ FitsNum (x.c2 * B136) ∧
    FitsNum (x.c1 + x.c2 * B136) ∧ FitsNum ((x.c1 + x.c2 * B136) * B136) ∧
    FitsNum (x.c0 + (x.c1 + x.c2 * B136) * B136) ∧
    x.c0 + (x.c1 + x.c2 * B136) * B136 = pack17 x := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hB2' : B272 = B136 * B136 := by decide
  have heq : x.c0 + (x.c1 + x.c2 * B136) * B136 = pack17 x := by
    unfold pack17; rw [hB2', Int.add_mul, Int.mul_assoc]; omega
  have hf0 := fitsNum_canon hx.1; have hf1 := fitsNum_canon hx.2.1; have hf2 := fitsNum_canon hx.2.2
  have h2B : FitsNum (x.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hx.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hx.2.2.2 (by decide)) (by decide)
  have h12 : FitsNum (x.c1 + x.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P + P * B136)
      (Int.add_nonneg hx.2.1.1 (Int.mul_nonneg hx.2.2.1 (by decide)))
      (by have := Int.mul_lt_mul_of_pos_right hx.2.2.2 (show 0 < B136 by decide); have := hx.2.1.2; omega)
      (by decide)
  have h12B : FitsNum ((x.c1 + x.c2 * B136) * B136) :=
    fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
      (Int.mul_nonneg (Int.add_nonneg hx.2.1.1 (Int.mul_nonneg hx.2.2.1 (by decide))) (by decide))
      (Int.mul_lt_mul_of_pos_right
        (by have := Int.mul_lt_mul_of_pos_right hx.2.2.2 (show 0 < B136 by decide); have := hx.2.1.2; omega)
        (by decide))
      (by decide)
  have hpk := mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound x hx)
  exact ⟨hf0, hf1, hf2, h2B, h12, h12B, by rw [heq]; exact hpk, heq⟩

private theorem mrh3_two_mul_fold_canon (a b c d : EF3)
    (ha : a.canonical) (hb : b.canonical) (hc : c.canonical) (hd : d.canonical) :
    ∃ lo hi r0 r1 r2 : Nat,
      lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
      r0 < 128 * 256 ^ 16 ∧ r1 < 128 * 256 ^ 16 ∧ r2 < 128 * 256 ^ 16 ∧
      FitsNum (pack17 a * pack17 b) ∧ FitsNum (pack17 c * pack17 d) ∧
      FitsNum (pack17 a * pack17 b + pack17 c * pack17 d) ∧
      FitsNum (Int.ofNat lo + Int.ofNat hi * 7) ∧
      pack17 a * pack17 b + pack17 c * pack17 d = Int.ofNat (lo + 256 ^ 51 * hi) ∧
      Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
      (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) =
        EF3.add (EF3.mul a b) (EF3.mul c d) := by
  have h1p : ∀ (x y : EF3), x.canonical → y.canonical →
      let a0 := x.c0.toNat; let a1 := x.c1.toNat; let a2 := x.c2.toNat
      let b0 := y.c0.toNat; let b1 := y.c1.toNat; let b2 := y.c2.toNat
      let u0 := a0 * b0; let u1 := a0 * b1 + a1 * b0; let u2 := a0 * b2 + a1 * b1 + a2 * b0
      let v0 := a1 * b2 + a2 * b1; let v1 := a2 * b2
      u0 < PNat ^ 2 ∧ u1 < 2 * PNat ^ 2 ∧ u2 < 3 * PNat ^ 2 ∧ v0 < 2 * PNat ^ 2 ∧ v1 < PNat ^ 2 ∧
      pack17 x * pack17 y = Int.ofNat ((u0 + 256 ^ 17 * (u1 + 256 ^ 17 * u2)) + 256 ^ 51 * (v0 + 256 ^ 17 * v1)) ∧
      FitsNum (pack17 x * pack17 y) := by
    intro x y hx hy
    rcases pack17_packedBound x hx with ⟨a0, a1, a2, ha0, ha1, ha2, hxE⟩
    rcases pack17_packedBound y hy with ⟨b0, b1, b2, hb0, hb1, hb2, hyE⟩
    have hPlt : PNat < 256 ^ 17 := by decide
    have hxU : unpack17 (pack17 x) = ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
      rw [hxE]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have hyU : unpack17 (pack17 y) = ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ := by
      rw [hyE]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have hxe : x = ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := (unpack17_pack17 x hx).symm.trans hxU
    have hye : y = ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ := (unpack17_pack17 y hy).symm.trans hyU
    have hPeq : P = Int.ofNat PNat := by decide
    have ha0' : x.c0.toNat = a0 := by rw [hxe]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr ha0)]; rfl
    have ha1' : x.c1.toNat = a1 := by rw [hxe]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr ha1)]; rfl
    have ha2' : x.c2.toNat = a2 := by rw [hxe]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr ha2)]; rfl
    have hb0' : y.c0.toNat = b0 := by rw [hye]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr hb0)]; rfl
    have hb1' : y.c1.toNat = b1 := by rw [hye]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr hb1)]; rfl
    have hb2' : y.c2.toNat = b2 := by rw [hye]; dsimp; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hPeq]; exact Int.ofNat_lt.mpr hb2)]; rfl
    have hml : ∀ p q : Nat, p < PNat → q < PNat → p * q < PNat ^ 2 := fun p q hp hq => by
      have h1 : p * q ≤ (PNat - 1) * q := Nat.mul_le_mul_right q (by omega)
      have h2 : (PNat - 1) * q ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (PNat - 1) * (PNat - 1) < PNat ^ 2 := by decide
      omega
    have ⟨hlo, hhi, _, _, _, hprod, _, _, _, _⟩ :=
      mule_fold85_algebra_4P1P a0 a1 a2 b0 b1 b2 (by omega) (by omega) (by omega) hb0 hb1 hb2
    have hlt85 : ((a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
        256 ^ 51 * ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2))) < 256 ^ 85 := by
      have h1 : a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 256 ^ 51 :=
        Nat.lt_trans hlo (by rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
                             exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
      have h2 : ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)) + 1 ≤ 128 * 256 ^ 33 := by omega
      have hm := Nat.mul_le_mul_left (256 ^ 51) h2
      have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    dsimp only; rw [ha0', ha1', ha2', hb0', hb1', hb2', hxE, hyE, hprod]
    exact ⟨hml _ _ ha0 hb0,
           by have := hml _ _ ha0 hb1; have := hml _ _ ha1 hb0; omega,
           by have := hml _ _ ha0 hb2; have := hml _ _ ha1 hb1; have := hml _ _ ha2 hb0; omega,
           by have := hml _ _ ha1 hb2; have := hml _ _ ha2 hb1; omega,
           hml _ _ ha2 hb2, rfl, fitsNum_of_natAbs_lt _ 85 (by decide) hlt85⟩
  obtain ⟨hu0, hu1, hu2, hv0, hv1, hp1, hfit1⟩ := h1p a b ha hb
  obtain ⟨hu0', hu1', hu2', hv0', hv1', hp2, hfit2⟩ := h1p c d hc hd
  let a0 := a.c0.toNat; let a1 := a.c1.toNat; let a2 := a.c2.toNat
  let b0 := b.c0.toNat; let b1 := b.c1.toNat; let b2 := b.c2.toNat
  let c0 := c.c0.toNat; let c1 := c.c1.toNat; let c2 := c.c2.toNat
  let d0 := d.c0.toNat; let d1 := d.c1.toNat; let d2 := d.c2.toNat
  let U0 := a0 * b0 + c0 * d0
  let U1 := (a0 * b1 + a1 * b0) + (c0 * d1 + c1 * d0)
  let U2 := (a0 * b2 + a1 * b1 + a2 * b0) + (c0 * d2 + c1 * d1 + c2 * d0)
  let V0 := (a1 * b2 + a2 * b1) + (c1 * d2 + c2 * d1)
  let V1 := a2 * b2 + c2 * d2
  let lo := U0 + 256 ^ 17 * (U1 + 256 ^ 17 * U2)
  let hi := V0 + 256 ^ 17 * V1
  let r0 := U0 + 7 * V0
  let r1 := U1 + 7 * V1
  let r2 := U2
  have h6p : 6 * PNat ^ 2 < 64 * 256 ^ 16 := by decide
  have h30p : 30 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hU0 : U0 < 2 * PNat ^ 2 := by dsimp [U0, a0, b0, c0, d0]; omega
  have hU1 : U1 < 4 * PNat ^ 2 := by dsimp [U1, a0, a1, b0, b1, c0, c1, d0, d1]; omega
  have hU2 : U2 < 6 * PNat ^ 2 := by dsimp [U2, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]; omega
  have hV0 : V0 < 4 * PNat ^ 2 := by dsimp [V0, a1, a2, b1, b2, c1, c2, d1, d2]; omega
  have hV1 : V1 < 2 * PNat ^ 2 := by dsimp [V1, a2, b2, c2, d2]; omega
  have hloLt : lo < 128 * 256 ^ 50 := by
    have hB1 : 256 ^ 17 = 256 * 256 ^ 16 := by rw [Nat.pow_succ, Nat.mul_comm]
    have h64 : 64 * 256 ^ 16 < 256 ^ 17 := by rw [hB1]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    have h1 : U1 + 256 ^ 17 * U2 < 64 * 256 ^ 16 * 256 ^ 17 := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) (by omega : U2 + 1 ≤ 64 * 256 ^ 16)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (256 ^ 17)] at hm; omega
    have h2 : lo < 64 * 256 ^ 16 * 256 ^ 17 * 256 ^ 17 := by
      have hm := Nat.mul_le_mul_left (256 ^ 17) h1
      rw [Nat.mul_comm (256 ^ 17) (64 * 256 ^ 16 * 256 ^ 17)] at hm
      dsimp only [lo]; omega
    have hpow : 64 * 256 ^ 16 * 256 ^ 17 * 256 ^ 17 = 64 * 256 ^ 50 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    rw [hpow] at h2
    have : 64 * 256 ^ 50 < 128 * 256 ^ 50 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    omega
  have hhiLt : hi < 128 * 256 ^ 33 := by
    have hB1 : 256 ^ 17 = 256 * 256 ^ 16 := by rw [Nat.pow_succ, Nat.mul_comm]
    have h64 : 64 * 256 ^ 16 < 256 ^ 17 := by rw [hB1]; exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    have hm := Nat.mul_le_mul_left (256 ^ 17) (by omega : V1 + 1 ≤ 64 * 256 ^ 16)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (256 ^ 17)] at hm
    have h1 : hi < 64 * 256 ^ 16 * 256 ^ 17 := by dsimp only [hi]; omega
    have hpow : 64 * 256 ^ 16 * 256 ^ 17 = 64 * 256 ^ 33 := by rw [Nat.mul_assoc, ← Nat.pow_add]
    rw [hpow] at h1
    have : 64 * 256 ^ 33 < 128 * 256 ^ 33 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    omega
  have hsumEq : pack17 a * pack17 b + pack17 c * pack17 d = Int.ofNat (lo + 256 ^ 51 * hi) := by
    rw [hp1, hp2]; change Int.ofNat _ = Int.ofNat _; apply congrArg Int.ofNat
    dsimp only [lo, hi, U0, U1, U2, V0, V1, a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2]; simp only [Nat.mul_add]; omega
  have hfoldEq : Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    change Int.ofNat (lo + hi * 7) = Int.ofNat _; apply congrArg Int.ofNat
    dsimp only [lo, hi, r0, r1, r2]
    have h1 : (V0 + 256 ^ 17 * V1) * 7 = 7 * V0 + 256 ^ 17 * (7 * V1) := by
      rw [Nat.add_mul, Nat.mul_comm V0 7, Nat.mul_assoc, Nat.mul_comm V1 7]
    rw [h1]; simp only [Nat.mul_add]; omega
  have hsumFit : FitsNum (pack17 a * pack17 b + pack17 c * pack17 d) := by
    rw [hsumEq]
    have hlt85 : lo + 256 ^ 51 * hi < 256 ^ 85 := by
      have h1 : lo < 256 ^ 51 := Nat.lt_trans hloLt
        (by rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
            exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
      have hm := Nat.mul_le_mul_left (256 ^ 51) (by omega : hi + 1 ≤ 128 * 256 ^ 33)
      have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
        rw [Nat.mul_left_comm, ← Nat.pow_add, show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      rw [Nat.mul_add, Nat.mul_one] at hm; omega
    exact fitsNum_of_natAbs_lt _ 85 (by decide) hlt85
  have hfoldFit : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfoldEq]
    exact mv3_fitsNum_packedBound (M := 30 * PNat ^ 2) h30p ⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, rfl⟩
  have hmodEq : (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) = EF3.add (EF3.mul a b) (EF3.mul c d) := by
    unfold EF3.add EF3.mul fAdd; simp only [EF3.mk.injEq]
    have hfa : (a0 : Int) = a.c0 ∧ (a1 : Int) = a.c1 ∧ (a2 : Int) = a.c2 :=
      ⟨ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1⟩
    have hfb : (b0 : Int) = b.c0 ∧ (b1 : Int) = b.c1 ∧ (b2 : Int) = b.c2 :=
      ⟨ofNat_toNat_eq hb.1.1, ofNat_toNat_eq hb.2.1.1, ofNat_toNat_eq hb.2.2.1⟩
    have hfc : (c0 : Int) = c.c0 ∧ (c1 : Int) = c.c1 ∧ (c2 : Int) = c.c2 :=
      ⟨ofNat_toNat_eq hc.1.1, ofNat_toNat_eq hc.2.1.1, ofNat_toNat_eq hc.2.2.1⟩
    have hfd : (d0 : Int) = d.c0 ∧ (d1 : Int) = d.c1 ∧ (d2 : Int) = d.c2 :=
      ⟨ofNat_toNat_eq hd.1.1, ofNat_toNat_eq hd.2.1.1, ofNat_toNat_eq hd.2.2.1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Int.add_emod]; apply congrArg (· % P)
      dsimp only [r0, U0, V0]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [hfa.1, hfa.2.1, hfa.2.2, hfb.1, hfb.2.1, hfb.2.2, hfc.1, hfc.2.1, hfc.2.2, hfd.1, hfd.2.1, hfd.2.2]; omega
    · rw [← Int.add_emod]; apply congrArg (· % P)
      dsimp only [r1, U1, V1]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [hfa.1, hfa.2.1, hfa.2.2, hfb.1, hfb.2.1, hfb.2.2, hfc.1, hfc.2.1, hfc.2.2, hfd.1, hfd.2.1, hfd.2.2]; omega
    · rw [← Int.add_emod]; apply congrArg (· % P)
      dsimp only [r2, U2]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [hfa.1, hfa.2.1, hfa.2.2, hfb.1, hfb.2.1, hfb.2.2, hfc.1, hfc.2.1, hfc.2.2, hfd.1, hfd.2.1, hfd.2.2]
  exact ⟨lo, hi, r0, r1, r2, hloLt, hhiLt, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega,
         hfit1, hfit2, hsumFit, hfoldFit, hsumEq, hfoldEq, hmodEq⟩

private theorem mv3_fn87_chk12_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (hbufSz : buf.size = 288)
    (hbufCan : ∀ i < 12, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical)
    (rest alt : List ByteArray) :
    ∀ rem : Nat, rem ≤ 12 → 1 ≤ rem →
      let k := 12 - rem
      RunsTo (41 * rem)
        { ops := mv3FnOps_87, ip := 253, codeSep := cs,
          stack := buf.extract (24 * k) 288 :: rest,
          altStack := alt, controlStack := .loop 252 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 262, codeSep := cs,
          stack := ByteArray.empty :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 252 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk68 := mv3FnLookup_of_hasTable htbl mv3FnLookup_68
  have hf24 := fitsNum_small 24 (by decide)
  intro rem; induction rem with
  | zero => intro _ h1; omega
  | succ r ih =>
    intro hle _
    let k := 12 - (r + 1)
    let cur := buf.extract (24 * k) 288
    let chunk := buf.extract (24 * k) (24 * (k + 1))
    let nxt := buf.extract (24 * (k + 1)) 288
    have hcurSz : cur.size = 24 * (r + 1) := by dsimp only [cur]; rw [ba_size_extract buf (24 * k) 288 (by omega), hbufSz]; omega
    have hchunkSz : chunk.size = 24 := by dsimp only [chunk]; rw [ba_size_extract buf (24 * k) (24 * (k + 1)) (by omega), hbufSz]; omega
    have hnxtSz : nxt.size = 24 * r := by dsimp only [nxt]; rw [ba_size_extract buf (24 * (k + 1)) 288 (by omega), hbufSz]; omega
    have hspL : cur.extract 0 24 = chunk := by
      have h := ba_extract_extract buf (24 * k) 288 0 24 (by omega) (by omega)
      simpa only [Nat.add_zero, show 24 * k + 24 = 24 * (k + 1) by omega] using h
    have hspR : cur.extract 24 cur.size = nxt := by
      rw [hcurSz]; have h := ba_extract_extract buf (24 * k) 288 24 (24 * r) (by omega) (by omega)
      simpa only [show 24 + 24 * r = 24 * (r + 1) by omega, show 24 * k + 24 = 24 * (k + 1) by omega,
                  show 24 * (k + 1) + 24 * r = 288 by omega] using h
    have hPre : RunsTo 40
        { ops := mv3FnOps_87, ip := 253, codeSep := cs, stack := cur :: rest,
          altStack := alt, controlStack := .loop 252 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 261, codeSep := cs, stack := encodeBool (24 * r == 0) :: nxt :: rest,
          altStack := alt, controlStack := .loop 252 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 32 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip87 253 (by decide)) (mv3Fn87_op_c6 13 (by decide)) (by decide) (by decide)
      rw [← mrh3_enc_24]
      apply rt_split hcfg hactL (ip87 254 (by decide)) (mv3Fn87_op_c6 14 (by decide)) hf24 (by omega)
      rw [hspL, hspR]
      apply rt_swap hactL (ip87 255 (by decide)) (mv3Fn87_op_c6 15 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hactL (ip87 256 (by decide)) (mv3Fn87_op_c6 16 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn68_CUPK hactL (ip87 257 (by decide)) (mv3Fn87_op_c6 17 (by decide)) hlk68 decode_mv3FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, chunk, nxt :: rest, hchunkSz, hbufCan k (by omega), rfl, rfl⟩
      apply rt_drop hactL (ip87 258 (by decide)) (mv3Fn87_op_c6 18 (by decide))
      apply rt_size hactL (ip87 259 (by decide)) (mv3Fn87_op_c6 19 (by decide))
      change RunsTo _ { ops := mv3FnOps_87, ip := 260, codeSep := cs, stack := encodeScriptNum (Int.ofNat nxt.size) :: nxt :: rest, altStack := alt, controlStack := .loop 252 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      rw [hnxtSz]
      apply rt_not hcfg hactL (ip87 260 (by decide)) (mv3Fn87_op_c6 20 (by decide)) (fitsNum_small (24 * r) (by omega))
      rw [mrh3_encodeNotInt_nat (24 * r)]
      exact runsTo_refl _
    cases r with
    | zero =>
      have hne : nxt = ByteArray.empty := by
        apply ba_ext; dsimp only [nxt]; rw [show 24 * (k + 1) = 288 by omega, ba_data_extract buf 288 288 (Nat.le_refl _)]
        apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      rw [hne] at hPre
      exact rt_cast_cost (by decide) (runsTo_trans hPre (mrh3_until_true hactL (ip87 261 (by decide)) (mv3Fn87_op_c6 21 (by decide))))
    | succ r' =>
      have hF : (24 * (r' + 1) == 0) = false := beq_false_of_ne (by omega)
      rw [hF] at hPre
      have hnext := ih (by omega) (by omega)
      have hkeq : 24 * (k + 1) = 24 * (12 - (r' + 1)) := by omega
      have hStep := runsTo_trans hPre (mrh3_until_false hactL (ip87 261 (by decide)) (mv3Fn87_op_c6 21 (by decide)))
      dsimp only [nxt] at hStep; rw [hkeq] at hStep
      exact rt_cast_cost (by omega) (runsTo_trans hStep hnext)

private theorem mv3_fn87_stash32_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (hbufSz : buf.size = 768)
    (hbufCan : ∀ i < 32, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical)
    (rest : List ByteArray) :
    ∀ (rem : Nat) (altAcc : List ByteArray), rem ≤ 32 → 1 ≤ rem →
      let k := 32 - rem
      RunsTo (41 * rem)
        { ops := mv3FnOps_87, ip := 267, codeSep := cs,
          stack := buf.extract (24 * k) 768 :: rest,
          altStack := altAcc, controlStack := .loop 266 false :: ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 276, codeSep := cs,
          stack := ByteArray.empty :: rest,
          altStack := (((List.range rem).map (fun j => encodeScriptNum (pack17 (decodeEF3_24 (buf.extract (24 * (k + j)) (24 * (k + j + 1))))))).reverse) ++ altAcc,
          controlStack := ctrl, fnTable := fn,
          tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 266 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk68 := mv3FnLookup_of_hasTable htbl mv3FnLookup_68
  have hf24 := fitsNum_small 24 (by decide)
  intro rem; induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro altAcc hle _
    let k := 32 - (r + 1)
    let cur := buf.extract (24 * k) 768
    let chunk := buf.extract (24 * k) (24 * (k + 1))
    let nxt := buf.extract (24 * (k + 1)) 768
    let pkChunk := encodeScriptNum (pack17 (decodeEF3_24 chunk))
    have hcurSz : cur.size = 24 * (r + 1) := by dsimp only [cur]; rw [ba_size_extract buf (24 * k) 768 (by omega), hbufSz]; omega
    have hchunkSz : chunk.size = 24 := by dsimp only [chunk]; rw [ba_size_extract buf (24 * k) (24 * (k + 1)) (by omega), hbufSz]; omega
    have hnxtSz : nxt.size = 24 * r := by dsimp only [nxt]; rw [ba_size_extract buf (24 * (k + 1)) 768 (by omega), hbufSz]; omega
    have hspL : cur.extract 0 24 = chunk := by
      have h := ba_extract_extract buf (24 * k) 768 0 24 (by omega) (by omega)
      simpa only [Nat.add_zero, show 24 * k + 24 = 24 * (k + 1) by omega] using h
    have hspR : cur.extract 24 cur.size = nxt := by
      rw [hcurSz]; have h := ba_extract_extract buf (24 * k) 768 24 (24 * r) (by omega) (by omega)
      simpa only [show 24 + 24 * r = 24 * (r + 1) by omega, show 24 * k + 24 = 24 * (k + 1) by omega,
                  show 24 * (k + 1) + 24 * r = 768 by omega] using h
    have hPre : RunsTo 40
        { ops := mv3FnOps_87, ip := 267, codeSep := cs, stack := cur :: rest,
          altStack := altAcc, controlStack := .loop 266 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_87, ip := 275, codeSep := cs, stack := encodeBool (24 * r == 0) :: nxt :: rest,
          altStack := pkChunk :: altAcc, controlStack := .loop 266 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 32 + (1 + (1 + (1 + 0)))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (ip87 267 (by decide)) (mv3Fn87_op_c6 27 (by decide)) (by decide) (by decide)
      rw [← mrh3_enc_24]
      apply rt_split hcfg hactL (ip87 268 (by decide)) (mv3Fn87_op_c6 28 (by decide)) hf24 (by omega)
      rw [hspL, hspR]
      apply rt_swap hactL (ip87 269 (by decide)) (mv3Fn87_op_c6 29 (by decide))
      apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hactL (ip87 270 (by decide)) (mv3Fn87_op_c6 30 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_mv3_fn68_CUPK hactL (ip87 271 (by decide)) (mv3Fn87_op_c6 31 (by decide)) hlk68 decode_mv3FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, chunk, nxt :: rest, hchunkSz, hbufCan k (by omega), rfl, rfl⟩
      apply rt_toAlt hactL (ip87 272 (by decide)) (mv3Fn87_op_c6 32 (by decide))
      apply rt_size hactL (ip87 273 (by decide)) (mv3Fn87_op_c6 33 (by decide))
      change RunsTo _ { ops := mv3FnOps_87, ip := 274, codeSep := cs, stack := encodeScriptNum (Int.ofNat nxt.size) :: nxt :: rest, altStack := pkChunk :: altAcc, controlStack := .loop 266 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      rw [hnxtSz]
      apply rt_not hcfg hactL (ip87 274 (by decide)) (mv3Fn87_op_c6 34 (by decide)) (fitsNum_small (24 * r) (by omega))
      rw [mrh3_encodeNotInt_nat (24 * r)]
      exact runsTo_refl _
    cases r with
    | zero =>
      have hne : nxt = ByteArray.empty := by
        apply ba_ext; dsimp only [nxt]; rw [show 24 * (k + 1) = 768 by omega, ba_data_extract buf 768 768 (Nat.le_refl _)]
        apply Array.toList_inj.mp; simp [ByteArray.empty, ByteArray.emptyWithCapacity]; rfl
      rw [hne] at hPre
      exact rt_cast_cost (by decide) (runsTo_trans hPre (mrh3_until_true hactL (ip87 275 (by decide)) (mv3Fn87_op_c6 35 (by decide))))
    | succ r' =>
      have hF : (24 * (r' + 1) == 0) = false := beq_false_of_ne (by omega)
      rw [hF] at hPre
      have hnext := ih (pkChunk :: altAcc) (by omega) (by omega)
      have hkeq : k + 1 = 32 - (r' + 1) := by omega
      have hStep := runsTo_trans hPre (mrh3_until_false hactL (ip87 275 (by decide)) (mv3Fn87_op_c6 35 (by decide)))
      dsimp only [nxt] at hStep; rw [hkeq] at hStep
      have hrange : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm =>
          calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
            _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
            _ = 0 :: (List.range m ++ [m]).map (· + 1) := by simp
            _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
      have haltEq :
          (((List.range (r' + 1)).map (fun j => encodeScriptNum (pack17 (decodeEF3_24 (buf.extract (24 * ((32 - (r' + 1)) + j)) (24 * ((32 - (r' + 1)) + j + 1))))))).reverse) ++
            (pkChunk :: altAcc) =
          (((List.range (r' + 2)).map (fun j => encodeScriptNum (pack17 (decodeEF3_24 (buf.extract (24 * (k + j)) (24 * (k + j + 1))))))).reverse) ++ altAcc := by
        let f : Nat → ByteArray := fun j => encodeScriptNum (pack17 (decodeEF3_24 (buf.extract (24 * (k + j)) (24 * (k + j + 1)))))
        have hstep : ((List.range (r' + 2)).map f).reverse = ((List.range (r' + 1)).map (fun j => f (j + 1))).reverse ++ [f 0] := by
          rw [hrange (r' + 1), List.map_cons, List.map_map, List.reverse_cons]; rfl
        have hcongr : (List.range (r' + 1)).map (fun j => encodeScriptNum (pack17 (decodeEF3_24 (buf.extract (24 * ((32 - (r' + 1)) + j)) (24 * ((32 - (r' + 1)) + j + 1)))))) =
            (List.range (r' + 1)).map (fun j => f (j + 1)) := by
          apply List.map_congr_left; intro j _
          dsimp only [f]; rw [show (32 - (r' + 1)) + j = k + (j + 1) by omega]
        have hf0 : f 0 = pkChunk := by dsimp only [f, pkChunk, chunk]; rw [Nat.add_zero]
        change (((List.range (r' + 1)).map _).reverse) ++ (pkChunk :: altAcc) = (((List.range (r' + 2)).map f).reverse) ++ altAcc
        rw [hstep, List.append_assoc, List.singleton_append, ← hcongr, hf0]
      dsimp only at hnext
      rw [haltEq] at hnext
      exact rt_cast_cost (by omega) (runsTo_trans hStep hnext)

private theorem mrh3_decodeEF3List_eq_range (bs : ByteArray) (n : Nat) :
    decodeEF3List bs n = (List.range n).map (fun i => decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1)))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact congrArg (· ++ _) ih

theorem mv3_fn87_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (st6 pRem4 outerEvals rx1 g0 rt0 shared pub96 zcR6 : ByteArray)
    (alpha etaZc clZc1 : EF3) (inp1 : TxInput) (aux48 : ByteArray) (alt : List ByteArray)
    (houterSz : outerEvals.size = 1584)
    (houterCan : ∀ i < 66, (decodeEF3_24 (outerEvals.extract (24 * i) (24 * (i + 1)))).canonical)
    (hzcSz : zcR6.size = 144)
    (hzcCan : ∀ i < 6, (decodeEF3_24 (zcR6.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrxSz : rx1.size = 168)
    (hrxCan : ∀ i < 7, (decodeEF3_24 (rx1.extract (24 * i) (24 * (i + 1)))).canonical)
    (halphaC : alpha.canonical) (hetaC : etaZc.canonical) (hcl1C : clZc1.canonical)
    (hin1 : tx.inputs[1]? = some inp1)
    (hin1Ge : 9019 ≤ inp1.unlockingBytecode.size) (hin1Le : inp1.unlockingBytecode.size ≤ 10000)
    (hin1Tag : inp1.unlockingBytecode.extract 8970 8971 = ByteArray.mk #[0x30])
    (hin1Aux : inp1.unlockingBytecode.extract 8971 9019 = aux48)
    (hairC : (decodeEF3_24 (aux48.extract 0 24)).canonical)
    (hbind :
      let eq6Val := evalEqListEF3 (decodeEF3List zcR6 6) (decodeEF3List (rx1.extract 0 144) 6)
      let eqVal := EF3.mul eq6Val (EF3.oneMinus (decodeEF3_24 (rx1.extract 144 168)))
      let air62 := decodeEF3_24 (aux48.extract 0 24)
      let digL := decodeEF3List (outerEvals.extract 1056 1584) 22
      let air84 := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) air62
      let outer11 := decodeEF3_24 (outerEvals.extract 264 288)
      EF3.add (EF3.mul eqVal air84) (EF3.mul etaZc outer11) = clZc1) :
    let trace54 := ((List.range 54).map (fun i =>
      decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse
    ∃ c4, RunsTo c4
      { ops := mv3FnOps_87, ip := 218, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1,
                  encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 355, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := trace54.map (fun x => encodeScriptNum (pack17 x)) ++ encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let rx0_5 := rx1.extract 0 144
  let rx6 := rx1.extract 144 168
  let rx6Val := decodeEF3_24 rx6
  let eq6Val := evalEqListEF3 (decodeEF3List zcR6 6) (decodeEF3List rx0_5 6)
  let eqVal := EF3.mul eq6Val (EF3.oneMinus rx6Val)
  let air62 := decodeEF3_24 (aux48.extract 0 24)
  let dig := outerEvals.extract 1056 1584
  let digL := decodeEF3List dig 22
  let air84 := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) air62
  let outer11 := decodeEF3_24 (outerEvals.extract 264 288)
  have hrx05Sz : rx0_5.size = 144 := by rw [ba_size_extract rx1 0 144 (by decide), hrxSz]; decide
  have hrx6Sz : rx6.size = 24 := by rw [ba_size_extract rx1 144 168 (by decide), hrxSz]; decide
  have hrx05Can : ∀ i < 6, (decodeEF3_24 (rx0_5.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have h := ba_extract_extract rx1 0 144 (24 * i) 24 (by omega) (by omega)
    rw [Nat.zero_add, show 24 * i + 24 = 24 * (i + 1) by omega] at h
    rw [show rx0_5.extract (24 * i) (24 * (i + 1)) = rx1.extract (24 * i) (24 * (i + 1)) from h]
    exact hrxCan i (by omega)
  have hrx6C : rx6Val.canonical := hrxCan 6 (by decide)
  have heq6C : eq6Val.canonical := mv3_evalEqList_canon _ _
  have heqC : eqVal.canonical := EF3.mul_canonical _ _
  have hair84C : air84.canonical := by
    have hgen : ∀ (l : List EF3) (a : EF3), a.canonical → (l.foldl (fun acc c => EF3.add (EF3.mul acc alpha) c) a).canonical := by
      intro l; induction l with | nil => intro a ha; exact ha | cons _ _ ih => intro _ _; exact ih _ (EF3.add_canonical _ _)
    exact hgen _ _ hairC
  have hout11C : outer11.canonical := houterCan 11 (by decide)
  have hauxSz : aux48.size = 48 := by rw [← hin1Aux, ba_size_extract _ 8971 9019 (by decide)]; omega
  have haux0Sz : (aux48.extract 0 24).size = 24 := by rw [ba_size_extract aux48 0 24 (by decide), hauxSz]; decide
  have haux0Enc : aux48.extract 0 24 = encodeEF3_24 air62 := (mrh3_encodeEF3_24_decode _ haux0Sz).symm
  have h12Sz : (outerEvals.extract 0 288).size = 288 := by rw [ba_size_extract outerEvals 0 288 (by decide), houterSz]; decide
  have hrem1Sz : (outerEvals.extract 288 1584).size = 1296 := by rw [ba_size_extract outerEvals 288 1584 (by decide), houterSz]; decide
  have h32Eq : (outerEvals.extract 288 1584).extract 0 768 = outerEvals.extract 288 1056 := by
    simpa [Nat.add_zero] using ba_extract_extract outerEvals 288 1584 0 768 (by decide) (by decide)
  have hdigEq : (outerEvals.extract 288 1584).extract 768 (outerEvals.extract 288 1584).size = dig := by
    rw [hrem1Sz]; simpa [show 288 + 768 = 1056 by rfl, show 768 + 528 = 1296 by rfl, show 1056 + 528 = 1584 by rfl] using
      ba_extract_extract outerEvals 288 1584 768 528 (by decide) (by decide)
  have h32Sz : (outerEvals.extract 288 1056).size = 768 := by rw [ba_size_extract outerEvals 288 1056 (by decide), houterSz]; decide
  have hdigSz : dig.size = 528 := by rw [ba_size_extract outerEvals 1056 1584 (by decide), houterSz]; decide
  have h12Can : ∀ i < 12, (decodeEF3_24 ((outerEvals.extract 0 288).extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have h := ba_extract_extract outerEvals 0 288 (24 * i) 24 (by omega) (by omega)
    rw [Nat.zero_add, show 24 * i + 24 = 24 * (i + 1) by omega] at h; rw [h]; exact houterCan i (by omega)
  have h32Can : ∀ i < 32, (decodeEF3_24 ((outerEvals.extract 288 1056).extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have h := ba_extract_extract outerEvals 288 1056 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 288 + 24 * i = 24 * (12 + i) by omega,
        show 24 * (12 + i) + 24 = 24 * (12 + i + 1) by omega] at h
    rw [h]; exact houterCan (12 + i) (by omega)
  have hdigCan : ∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have h := ba_extract_extract outerEvals 1056 1584 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 1056 + 24 * i = 24 * (44 + i) by omega,
        show 24 * (44 + i) + 24 = 24 * (44 + i + 1) by omega] at h
    rw [h]; exact houterCan (44 + i) (by omega)
  have ⟨h1mBd, h1mU⟩ := mv3_oneMinus_pack17_props rx6Val hrx6C
  have h1mBd4 : PackedBound (4 * PNat) (P_PACKED + 1 - pack17 rx6Val) := by
    rcases h1mBd with ⟨x0, x1, x2, h0, h1, h2, hv⟩
    exact ⟨x0, x1, x2, by omega, by omega, by omega, hv⟩
  have hPPkFit : FitsNum P_PACKED := mv3_fitsNum_packedBound (M := 2 * PNat) (by decide) mv3_P_PACKED_bound
  have hPPk1Fit : FitsNum (P_PACKED + 1) := by
    have h2 := mv2_packedBound_add mv3_P_PACKED_bound (⟨1, 0, 0, by decide, by decide, by decide, rfl⟩ : PackedBound 2 1)
    exact mv3_fitsNum_packedBound (M := 2 * PNat + 2) (by decide) h2
  have h1mFit : FitsNum (P_PACKED + 1 - pack17 rx6Val) := mv3_fitsNum_packedBound (M := 4 * PNat) (by decide) h1mBd4
  have hrx6PkFit : FitsNum (pack17 rx6Val) := mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound rx6Val hrx6C)
  have ⟨hfeq0, hfeq1, hfeq2, hfeq2B, hfeq12, hfeq12B, hfeqPk, heq6PkEq⟩ := mrh3_pack17_horner_add eq6Val heq6C
  have ⟨hfcl0, hfcl1, hfcl2, hfcl2B, hfcl12, hfcl12B, hfclPk, hcl1PkEq⟩ := mrh3_pack17_horner_add clZc1 hcl1C
  obtain ⟨lo, hi, r0, r1, r2, hloLt, hhiLt, hr0Lt, hr1Lt, hr2Lt, hmul1Fit, hmul2Fit, haddFit, hfoldFit, hsumEq, hfoldEq, hmodEq⟩ :=
    mrh3_two_mul_fold_canon eqVal air84 etaZc outer11 heqC hair84C hetaC hout11C
  have hlk81 := mv3FnLookup_of_hasTable htbl mv3FnLookup_81
  have hlk27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  have hlk67 := mv3FnLookup_of_hasTable htbl mv3FnLookup_67
  have hlk56 := mrh3_lk_small htbl 14 0x0e mv3FnBody_56 mrh3_enc_14 mv3FnLookup_56
  have hlk36 := mrh3_lk_small htbl 3 0x03 mv3FnBody_36 mrh3_enc_3 mv3FnLookup_36
  have hlk64 := mrh3_lk_small htbl 8 0x08 mv3FnBody_64 mrh3_enc_8 mv3FnLookup_64
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hlk14 := mv3FnLookup_of_hasTable htbl mv3FnLookup_14
  have hlk69 := mrh3_lk_small htbl 5 0x05 mv3FnBody_69 mrh3_enc_5 mv3FnLookup_69
  have hlk70 := mv3FnLookup_of_hasTable htbl mv3FnLookup_70
  have hlk54 := mv3FnLookup_of_hasTable htbl mv3FnLookup_54
  have hf4 := fitsNum_small 4 (by decide); have hf5 := fitsNum_small 5 (by decide)
  have hf7 := fitsNum_small 7 (by decide); have hf144 := fitsNum_small 144 (by decide)
  have hf264 := fitsNum_small 264 (by decide); have hf288 := fitsNum_small 288 (by decide)
  have hf768 := fitsNum_small 768 (by decide)
  have hcol32Alt := mv3_fn87_stash32_loop tx idx cfg fn hcfg htbl cs ctrl hact
    (outerEvals.extract 288 1056) h32Sz h32Can
    [dig, encodeScriptNum (colsk alpha).2.2, encodeScriptNum (colsk alpha).2.1, encodeScriptNum (colsk alpha).1,
     encodeScriptNum (pack17 eqVal), encodeEF3_24 etaZc, st6, pRem4, outerEvals, rx1,
     encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub96]
    32 (encodeEF3_24 alpha :: alt) (Nat.le_refl _) (by decide)
  dsimp only at hcol32Alt
  have h32Full : (outerEvals.extract 288 1056).extract (24 * (32 - 32)) 768 = outerEvals.extract 288 1056 := by
    rw [Nat.sub_self, Nat.mul_zero, ← h32Sz, mrh3_ba_extract_full]
  rw [h32Full] at hcol32Alt
  let alt32 := (((List.range 32).map (fun j => encodeScriptNum (pack17 (decodeEF3_24 ((outerEvals.extract 288 1056).extract (24 * (0 + j)) (24 * (0 + j + 1))))))).reverse) ++
    (encodeEF3_24 alpha :: alt)
  obtain ⟨cDig, _, hDig⟩ := mv3Fn87_digitLoop_runsTo tx idx cfg hcfg fn htbl cs ctrl hact alpha air62 dig
    [encodeScriptNum (pack17 eqVal), encodeEF3_24 etaZc, st6, pRem4, outerEvals, rx1,
     encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub96]
    alt32 halphaC hairC hdigSz hdigCan
  -- Show final altStack equals `trace54.map pk ++ encodeEF3_24 alpha :: alt`
  have halt54Eq :
      (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt32 =
      (((List.range 54).map (fun i =>
        decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse).map (fun x => encodeScriptNum (pack17 x)) ++
      encodeEF3_24 alpha :: alt := by
    dsimp only [alt32, digL, dig]
    rw [← List.append_assoc]
    apply congrArg (· ++ encodeEF3_24 alpha :: alt)
    rw [mrh3_decodeEF3List_eq_range, List.map_reverse (f := fun x => encodeScriptNum (pack17 x)),
        List.map_map, ← List.reverse_append]
    rw [List.map_reverse (f := fun x => encodeScriptNum (pack17 x)), List.map_map]
    apply congrArg List.reverse
    have hsplit54 : List.range 54 = List.range 32 ++ (List.range 22).map (· + 32) := by
      have h := @List.range_add 32 22
      rw [show 32 + 22 = 54 by rfl] at h
      rw [h]; apply congrArg (List.range 32 ++ ·); apply List.map_congr_left; intro j _; omega
    rw [hsplit54, List.map_append, List.map_map]
    refine congr (congrArg List.append ?_) ?_
    · apply List.map_congr_left; intro j hj
      have hjl : j < 32 := List.mem_range.mp hj
      dsimp only [Function.comp]
      have h := ba_extract_extract outerEvals 288 1056 (24 * j) 24 (by omega) (by omega)
      rw [Nat.zero_add, show 24 * (j + 1) = 24 * j + 24 by omega, h]
      apply congrArg (fun x => encodeScriptNum (pack17 (decodeEF3_24 x)))
      rw [show 288 + 24 * j + 24 = 288 + (24 * j + 24) by omega]
    · apply List.map_congr_left; intro j hj
      have hjl : j < 22 := List.mem_range.mp hj
      dsimp only [Function.comp]
      have h := ba_extract_extract outerEvals 1056 1584 (24 * j) 24 (by omega) (by omega)
      rw [show 24 * (j + 1) = 24 * j + 24 by omega, h]
      apply congrArg (fun x => encodeScriptNum (pack17 (decodeEF3_24 x)))
      rw [show 1056 + 24 * j = 288 + 24 * (j + 32) by omega, show 288 + 24 * (j + 32) + 24 = 288 + 24 * (j + 32 + 1) by omega]
  have h12Loop := mv3_fn87_chk12_loop tx idx cfg fn hcfg htbl cs ctrl hact (outerEvals.extract 0 288) h12Sz h12Can
    [outerEvals.extract 288 1584, encodeScriptNum (colsk alpha).2.2, encodeScriptNum (colsk alpha).2.1, encodeScriptNum (colsk alpha).1,
     encodeScriptNum (pack17 eqVal), encodeEF3_24 etaZc, st6, pRem4, outerEvals, rx1,
     encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0, g0, rt0, shared, pub96]
    (encodeEF3_24 alpha :: alt) 12 (Nat.le_refl _) (by decide)
  dsimp only at h12Loop
  have h12Full : (outerEvals.extract 0 288).extract (24 * (12 - 12)) 288 = outerEvals.extract 0 288 := by
    rw [Nat.sub_self, Nat.mul_zero]
    simpa only [h12Sz] using mrh3_ba_extract_full (outerEvals.extract 0 288)
  rw [h12Full] at h12Loop
  have hP4Pre : RunsTo 2868
      { ops := mv3FnOps_87, ip := 218, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1,
                  encodeScriptNum clZc1.c2, encodeScriptNum clZc1.c1, encodeScriptNum clZc1.c0,
                  g0, rt0, shared, pub96],
        altStack := encodeEF3_24 etaZc :: zcR6 :: encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 280, codeSep := cs,
        stack := encodeEF3_24 air62 :: dig ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 encodeScriptNum (pack17 eqVal) :: encodeEF3_24 etaZc :: st6 :: pRem4 :: outerEvals :: rx1 ::
                 encodeScriptNum clZc1.c2 :: encodeScriptNum clZc1.c1 :: encodeScriptNum clZc1.c0 ::
                 g0 :: rt0 :: shared :: pub96 :: [],
        altStack := alt32,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(25+142*6)+(1+(1+5+(1+(1+(1+(1+17+(1+(1+1+(1+(1+(1+(1+(1+34+(1+(1+(1+(1+(1+22+(1+(1+49+(1+(1+(1+(1+(1+(1+(41*12+(1+(1+(1+(1+(1+(41*32+(1+(1+(1+15+(1+0)))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_fromAlt hact (ip87 218 (by decide)) (mv3Fn87_op_c5 18 (by decide))
    apply rt_fromAlt hact (ip87 219 (by decide)) (mv3Fn87_op_c5 19 (by decide))
    apply rt_smallInt 5 hact (ip87 220 (by decide)) (mv3Fn87_op_c5 20 (by decide))
    apply rt_pick hcfg hact (ip87 221 (by decide)) (mv3Fn87_op_c5 21 (by decide)) hf5 (n := 5) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (ip87 222 (by decide)) (mv3Fn87_op_c5 22 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_144]
    apply rt_split hcfg hact (ip87 223 (by decide)) (mv3Fn87_op_c5 23 (by decide)) hf144 (by omega)
    rw [hrxSz]
    apply rt_toAlt hact (ip87 224 (by decide)) (mv3Fn87_op_c5 24 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (ip87 225 (by decide)) (mv3Fn87_op_c5 25 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn81_EQ_FOLD_LOOP hact (ip87 226 (by decide)) (mv3Fn87_op_c5 26 (by decide)) hlk81 decode_mv3FnBody_81
      ⟨hcfg, htbl, rfl, rfl, 6, zcR6, rx0_5, _, by decide, hzcSz, hrx05Sz, by decide, hzcCan, hrx05Can, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 227 (by decide)) (mv3Fn87_op_c5 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (ip87 228 (by decide)) (mv3Fn87_op_c5 28 (by decide)) hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, eq6Val.c1, eq6Val.c2, _, hfeq1, hfeq2, hfeq2B, hfeq12, hfeq12B, rfl, rfl⟩
    apply rt_add hcfg hact (ip87 229 (by decide)) (mv3Fn87_op_c5 29 (by decide)) hfeq0 hfeq12B hfeqPk
    rw [heq6PkEq]
    apply rt_fromAlt hact (ip87 230 (by decide)) (mv3Fn87_op_c5 30 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip87 231 (by decide)) (mv3Fn87_op_c5 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact (ip87 232 (by decide)) (mv3Fn87_op_c5 32 (by decide)) hlk67 decode_mv3FnBody_67
      ⟨hcfg, rfl, rfl, rfl, rx6, _, hrx6Sz, rfl, rfl⟩
    apply rt_smallInt 14 hact (ip87 233 (by decide)) (mv3Fn87_op_c5 33 (by decide))
    apply rt_invoke cert_mv3_fn56_P_PK hact (ip87 234 (by decide)) (mv3Fn87_op_c5 34 (by decide)) hlk56 decode_mv3FnBody_56
      ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (ip87 235 (by decide)) (mv3Fn87_op_c5 35 (by decide)) hPPkFit hPPk1Fit
    apply rt_swap hact (ip87 236 (by decide)) (mv3Fn87_op_c5 36 (by decide))
    apply rt_sub hcfg hact (ip87 237 (by decide)) (mv3Fn87_op_c5 37 (by decide)) hPPk1Fit hrx6PkFit h1mFit
    apply rt_smallInt 3 hact (ip87 238 (by decide)) (mv3Fn87_op_c5 38 (by decide))
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred1P4P hact (ip87 239 (by decide)) (mv3Fn87_op_c5 39 (by decide)) hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 eq6Val, P_PACKED + 1 - pack17 rx6Val, _, pack17_packedBound eq6Val heq6C, h1mBd4, rfl, rfl⟩
    rw [unpack17_pack17 eq6Val heq6C, h1mU]
    apply rt_fromAlt hact (ip87 240 (by decide)) (mv3Fn87_op_c6 0 (by decide))
    apply rt_dup hact (ip87 241 (by decide)) (mv3Fn87_op_c6 1 (by decide))
    apply rt_toAlt hact (ip87 242 (by decide)) (mv3Fn87_op_c6 2 (by decide))
    apply rt_smallInt 8 hact (ip87 243 (by decide)) (mv3Fn87_op_c6 3 (by decide))
    apply rt_invoke cert_mv3_fn64_UNPF_FAST hact (ip87 244 (by decide)) (mv3Fn87_op_c6 4 (by decide)) hlk64 decode_mv3FnBody_64
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 alpha, _, mrh3_encodeEF3_24_size alpha, rfl, rfl⟩
    rw [mrh3_decodeEF3_24_encode alpha halphaC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (ip87 245 (by decide)) (mv3Fn87_op_c6 5 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn50_COLSK hact (ip87 246 (by decide)) (mv3Fn87_op_c6 6 (by decide)) hlk50 decode_mv3FnBody_50
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
    apply rt_smallInt 7 hact (ip87 247 (by decide)) (mv3Fn87_op_c6 7 (by decide))
    apply rt_pick hcfg hact (ip87 248 (by decide)) (mv3Fn87_op_c6 8 (by decide)) hf7 (n := 7) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (ip87 249 (by decide)) (mv3Fn87_op_c6 9 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_288]
    apply rt_split hcfg hact (ip87 250 (by decide)) (mv3Fn87_op_c6 10 (by decide)) hf288 (by omega)
    rw [houterSz]
    apply rt_swap hact (ip87 251 (by decide)) (mv3Fn87_op_c6 11 (by decide))
    apply mrh3_rt_begin hact (ip87 252 (by decide)) (mv3Fn87_op_c6 12 (by decide))
    refine runsTo_trans h12Loop ?_
    apply rt_drop hact (ip87 262 (by decide)) (mv3Fn87_op_c6 22 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x03]) hcfg hact (ip87 263 (by decide)) (mv3Fn87_op_c6 23 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_768]
    apply rt_split hcfg hact (ip87 264 (by decide)) (mv3Fn87_op_c6 24 (by decide)) hf768 (by rw [hrem1Sz]; decide)
    rw [h32Eq, hdigEq]
    apply rt_swap hact (ip87 265 (by decide)) (mv3Fn87_op_c6 25 (by decide))
    apply mrh3_rt_begin hact (ip87 266 (by decide)) (mv3Fn87_op_c6 26 (by decide))
    refine runsTo_trans hcol32Alt ?_
    apply rt_drop hact (ip87 276 (by decide)) (mv3Fn87_op_c6 36 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (ip87 277 (by decide)) (mv3Fn87_op_c6 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn14_READ_IN1_AUX48 hact (ip87 278 (by decide)) (mv3Fn87_op_c6 38 (by decide)) hlk14 decode_mv3FnBody_14
      ⟨hcfg, rfl, rfl, rfl, inp1, aux48, hin1, hin1Le, hin1Ge, hin1Tag, hin1Aux, rfl⟩
    apply rt_drop hact (ip87 279 (by decide)) (mv3Fn87_op_c6 39 (by decide))
    rw [haux0Enc]
    exact runsTo_refl _
  have hP4Post : RunsTo 107
      { ops := mv3FnOps_87, ip := 327, codeSep := cs,
        stack := encodeScriptNum (pack17 air84) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 encodeScriptNum (pack17 eqVal) :: encodeEF3_24 etaZc :: st6 :: pRem4 :: outerEvals :: rx1 ::
                 encodeScriptNum clZc1.c2 :: encodeScriptNum clZc1.c1 :: encodeScriptNum clZc1.c0 ::
                 g0 :: rt0 :: shared :: pub96 :: [],
        altStack := (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt32,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_87, ip := 355, codeSep := cs,
        stack := [st6, pRem4, outerEvals, rx1, g0, rt0, shared, pub96],
        altStack := (((List.range 54).map (fun i =>
          decodeEF3_24 (outerEvals.extract (288 + 24 * i) (288 + 24 * (i + 1))))).reverse).map (fun x => encodeScriptNum (pack17 x)) ++
          encodeEF3_24 alpha :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [halt54Eq]
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+17+(1+(1+(1+(1+(1+24+(1+(1+(1+(1+10+(1+(1+23+(1+(1+(1+(1+(1+(1+(1+(1+5+(1+(1+0)))))))))))))))))))))))))))) (by decide)
    apply rt_nip hact (ip87 327 (by decide)) (mv3Fn87_op_c8 7 (by decide))
    apply rt_nip hact (ip87 328 (by decide)) (mv3Fn87_op_c8 8 (by decide))
    apply rt_nip hact (ip87 329 (by decide)) (mv3Fn87_op_c8 9 (by decide))
    apply rt_mul hcfg hact (ip87 330 (by decide)) (mv3Fn87_op_c8 10 (by decide))
      (mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound eqVal heqC))
      (mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound air84 hair84C)) hmul1Fit
    apply rt_swap hact (ip87 331 (by decide)) (mv3Fn87_op_c8 11 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (ip87 332 (by decide)) (mv3Fn87_op_c8 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact (ip87 333 (by decide)) (mv3Fn87_op_c8 13 (by decide)) hlk67 decode_mv3FnBody_67
      ⟨hcfg, rfl, rfl, rfl, encodeEF3_24 etaZc, _, mrh3_encodeEF3_24_size etaZc, rfl, rfl⟩
    rw [mrh3_decodeEF3_24_encode etaZc hetaC]
    apply rt_smallInt 4 hact (ip87 334 (by decide)) (mv3Fn87_op_c8 14 (by decide))
    apply rt_pick hcfg hact (ip87 335 (by decide)) (mv3Fn87_op_c8 15 (by decide)) hf4 (n := 4) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (ip87 336 (by decide)) (mv3Fn87_op_c8 16 (by decide)) (by decide) (by decide)
    rw [← mrh3_enc_264]
    apply rt_smallInt 5 hact (ip87 337 (by decide)) (mv3Fn87_op_c8 17 (by decide))
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (ip87 338 (by decide)) (mv3Fn87_op_c8 18 (by decide)) hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, outerEvals, 264, _, hf264, by omega, rfl, rfl⟩
    apply rt_mul hcfg hact (ip87 339 (by decide)) (mv3Fn87_op_c8 19 (by decide))
      (mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound etaZc hetaC))
      (mv3_fitsNum_packedBound (M := PNat) (by decide) (pack17_packedBound outer11 hout11C)) hmul2Fit
    apply rt_add hcfg hact (ip87 340 (by decide)) (mv3Fn87_op_c8 20 (by decide)) hmul1Fit hmul2Fit haddFit
    rw [hsumEq]
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (ip87 341 (by decide)) (mv3Fn87_op_c8 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn70_FOLD17 hact (ip87 342 (by decide)) (mv3Fn87_op_c8 22 (by decide)) hlk70 decode_mv3FnBody_70
      ⟨hcfg, rfl, rfl, rfl, lo, hi, _, hloLt, hhiLt, hfoldFit, rfl, rfl⟩
    rw [hfoldEq]
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (ip87 343 (by decide)) (mv3Fn87_op_c8 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn54_CANON17 hact (ip87 344 (by decide)) (mv3Fn87_op_c8 24 (by decide)) hlk54 decode_mv3FnBody_54
      ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, _, hr0Lt, hr1Lt, hr2Lt, rfl, rfl⟩
    rw [hmodEq, hbind]
    apply rt_smallInt 7 hact (ip87 345 (by decide)) (mv3Fn87_op_c8 25 (by decide))
    apply rt_roll hcfg hact (ip87 346 (by decide)) (mv3Fn87_op_c8 26 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 347 (by decide)) (mv3Fn87_op_c8 27 (by decide))
    apply rt_roll hcfg hact (ip87 348 (by decide)) (mv3Fn87_op_c8 28 (by decide)) hf7 (n := 7) rfl
    apply rt_smallInt 7 hact (ip87 349 (by decide)) (mv3Fn87_op_c8 29 (by decide))
    apply rt_roll hcfg hact (ip87 350 (by decide)) (mv3Fn87_op_c8 30 (by decide)) hf7 (n := 7) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (ip87 351 (by decide)) (mv3Fn87_op_c8 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (ip87 352 (by decide)) (mv3Fn87_op_c8 32 (by decide)) hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, clZc1.c1, clZc1.c2, _, hfcl1, hfcl2, hfcl2B, hfcl12, hfcl12B, rfl, rfl⟩
    apply rt_add hcfg hact (ip87 353 (by decide)) (mv3Fn87_op_c8 33 (by decide)) hfcl0 hfcl12B hfclPk
    rw [hcl1PkEq]
    apply rt_numEqVerify hcfg hact (ip87 354 (by decide)) (mv3Fn87_op_c8 34 (by decide))
      (by rw [← hcl1PkEq]; exact hfclPk) (by rw [← hcl1PkEq]; exact hfclPk) rfl
    exact runsTo_refl _
  exact ⟨_, runsTo_trans (runsTo_trans hP4Pre hDig) hP4Post⟩

end CashVM.MiniVmV3Cert
