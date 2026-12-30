import CashVM.HoareStep
import CashVM.WhirD13V2CertFold
import CashVM.WhirM2Blake3V2CertSumcheck

/-!
# CashVM.WhirM2Blake3V2CertFold

100% separate-specification Lean 4 CashVM bytecode certification of all **7 WHIR folding
functions** in `whir-m2-blake3-v2/code/blob1.hex`:

1. `fn29` (`0xb1`, 40 ops, cost `172`) — `T0_FOLD4` Level-2 pairs 0–2 + shift-36 setup.
2. `fn41` (`0xbd`, 40 ops, cost `172`) — reusable 3-pair butterfly (`shifts 24, 72, 48(neg)`),
   shared by Level-2 pairs 4–6 and Level-3 pairs 0–2.
3. `fn18` (`0xa6`, 40 ops, cost `256`) — `T0_FOLD4` Level-3 fold + Level-4 pair-0 setup.
4. `fn8`  (`0x9c`, 40 ops, cost `728`) — `T0_FOLD4` Level-2 + Level-3 + Level-4 pair-0 mod.
5. `fn0`  (`0x94`, 40 ops, cost `900`) — complete 4-level binary fold tree `T0_FOLD4` matching
   `WhirD13V2Spec.t0Fold4Spec` (with `t0Fold4Spec_packedBound` & `unpack17_t0Fold4Spec`).
6. `fn82` (`0x2f`, 223 ops, cost `2779`) — complete 6-level 64-element base-field WHIR leaf fold
   `FOLD_T0_BASE_K6` matching `(WhirD13V2Spec.foldT0BaseK6Spec ...).1`.
7. `fn83` (`0x30`, 35 ops, cost `1520`) — complete 4-level 16-element extension-field WHIR leaf
   fold `FOLD_EXT_K4` (384B → 16 × `UNP_EF_PK17` → `T0_FOLD4`) + free `u = ybi^16 mod P`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**, **ZERO warnings**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: Shared Fold Arithmetic & Lookup Helpers -/

private theorem fold_tmod_eq_emod (x : Int) (hx : 0 ≤ x) : Int.tmod x P = x % P :=
  Int.tmod_eq_emod_of_nonneg hx

private theorem fold_shift_fits (ybi : Int) (hybi : FpCanon ybi) (s : Nat) (hs : s ≤ 192) :
    FitsNum (ybi * Int.ofNat (2 ^ s)) := by
  have hy0 : 0 ≤ ybi := hybi.1
  have hy1 : ybi < P := hybi.2
  have hP64 : P < Int.ofNat (2 ^ 64) := by decide
  have hy2 : ybi < Int.ofNat (2 ^ 64) := Int.lt_trans hy1 hP64
  have hsLe : 2 ^ s ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hs
  have h2pos : (0 : Int) < Int.ofNat (2 ^ 192) := by decide
  have h0 : 0 ≤ ybi * Int.ofNat (2 ^ s) := Int.mul_nonneg hy0 (Int.natCast_nonneg _)
  have hmul1 : ybi * Int.ofNat (2 ^ s) ≤ ybi * Int.ofNat (2 ^ 192) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsLe) hy0
  have hmul2 : ybi * Int.ofNat (2 ^ 192) < Int.ofNat (2 ^ 64) * Int.ofNat (2 ^ 192) :=
    Int.mul_lt_mul_of_pos_right hy2 h2pos
  have hpow : Int.ofNat (2 ^ 64) * Int.ofNat (2 ^ 192) = Int.ofNat (256 ^ 32) := by decide
  have hlt : Int.ofNat (ybi * Int.ofNat (2 ^ s)).natAbs < Int.ofNat (256 ^ 32) := by
    have habs : Int.ofNat (ybi * Int.ofNat (2 ^ s)).natAbs = ybi * Int.ofNat (2 ^ s) :=
      Int.natAbs_of_nonneg h0
    rw [habs, ← hpow]; exact Int.lt_of_le_of_lt hmul1 hmul2
  exact fitsNum_of_natAbs_lt _ 32 (by decide) (Int.ofNat_lt.mp hlt)

private theorem fold_shift_mod_canon (ybi : Int) (s : Nat) :
    FpCanon ((ybi * Int.ofNat (2 ^ s)) % P) :=
  ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem fold_enc_u8 (n : Nat) (h1 : 17 ≤ n) (h2 : n ≤ 127) :
    ByteArray.mk #[UInt8.ofNat n] = encodeScriptNum (Int.ofNat n) := by
  have hall : ∀ k : Fin 128, 17 ≤ k.1 →
      ([UInt8.ofNat k.1] : List UInt8).getLast? ≠ some 0x00 ∧
      decodeNatLE [UInt8.ofNat k.1] = k.1 ∧
      ByteArray.mk (attachSign false [UInt8.ofNat k.1]).toArray = ByteArray.mk #[UInt8.ofNat k.1] := by decide
  have ⟨hl, hd, ho⟩ := hall ⟨n, by omega⟩ h1
  exact (encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
    (by simp) hl hd (by omega) ho).symm

private theorem fold_enc_b (b : UInt8) (n : Nat) (h1 : 17 ≤ n) (h2 : n ≤ 127) (hb : b = UInt8.ofNat n) :
    ByteArray.mk #[b] = encodeScriptNum (Int.ofNat n) := by
  subst hb; exact fold_enc_u8 n h1 h2

private theorem fold_enc_u8_hi (n : Nat) (h1 : 128 ≤ n) (h2 : n ≤ 255) :
    ByteArray.mk #[UInt8.ofNat n, 0x00] = encodeScriptNum (Int.ofNat n) := by
  have hlast : ([UInt8.ofNat n] : List UInt8).getLast? ≠ some 0x00 := by
    simp only [List.getLast?_singleton, Option.some.injEq, ne_eq]
    intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
  have hdec : decodeNatLE [UInt8.ofNat n] = n := by
    simp [decodeNatLE, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256)]
  have hge : (UInt8.ofNat n).toNat ≥ 128 := by
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256)]; exact h1
  have hout : ByteArray.mk (attachSign false [UInt8.ofNat n]).toArray =
      ByteArray.mk #[UInt8.ofNat n, 0x00] := by
    unfold attachSign
    simp only [List.getLast?_singleton, hge, ↓reduceIte, List.append_cons, List.append_nil,
               List.singleton_append]
    rfl
  exact (encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n, 0x00])
    (by simp) hlast hdec (by omega) hout).symm

private theorem fold_enc_128 : ByteArray.mk #[0x80, 0x00] = encodeScriptNum (Int.ofNat 128) :=
  fold_enc_u8_hi 128 (by decide) (by decide)

private theorem fold_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum (Int.ofNat 256) :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] (ByteArray.mk #[0x00, 0x01])
    (by decide) (by decide) (by simp [decodeNatLE]) (by omega) rfl).symm

private theorem fold_pairk_lk {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn) :
    fnLookup fn (ByteArray.mk #[0x2d]) = some m2v2FnBody_80 :=
  m2v2FnLookup_of_hasTable htbl m2v2FnLookup_80

private theorem fold_quad_lk {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn) :
    fnLookup fn (ByteArray.mk #[0x2e]) = some m2v2FnBody_81 :=
  m2v2FnLookup_of_hasTable htbl m2v2FnLookup_81

/-! ## Section 2: 5-Part `T0_FOLD4` (`fn29`, `fn41`, `fn18`, `fn8`, `fn0`) -/

/-- **Certified `m2v2FnOps_29` (`id = 0xb1`, 40 ops, cost `172`):**
    Executes the first 3 pairs of `T0_FOLD4` Level 2 (`(60,false), (12,true), (84,true)`)
    and sets up `P :: (ybi * 2^36)` for pair 3. -/
theorem cert_m2v2_fn29_T0_FOLD4_P1 :
    FnSpec m2v2FnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 172 ∧ fnOut = fn ∧
      ∃ (M : Nat) (r : EF3) (ybi w15 w14 w13 w12 w11 w10 : Int) (rest : List ByteArray),
        M ≤ 54 * PNat ^ 2 ∧ r.canonical ∧ FpCanon ybi ∧
        PackedBound M w15 ∧ PackedBound M w14 ∧ PackedBound M w13 ∧
        PackedBound M w12 ∧ PackedBound M w11 ∧ PackedBound M w10 ∧
        let hdr := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                   encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: rest
        sin = encodeScriptNum (ybi * Int.ofNat (2 ^ 60)) ::
              encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
              encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
              encodeScriptNum w15 :: encodeScriptNum w14 :: encodeScriptNum w13 ::
              encodeScriptNum w12 :: encodeScriptNum w11 :: encodeScriptNum w10 :: rest ∧
        sout = encodeScriptNum P :: encodeScriptNum (ybi * Int.ofNat (2 ^ 36)) :: hdr ∧
        altOut = encodeScriptNum (pairkSigned r ybi 84 true w10 w11) ::
                 encodeScriptNum (pairkSigned r ybi 12 true w12 w13) ::
                 encodeScriptNum (pairkSigned r ybi 60 false w14 w15) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, M, r, ybi, w15, w14, w13, w12, w11, w10, rest,
     hM, hr, hybi, hw15, hw14, hw13, hw12, hw11, hw10, hsin, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst haltOut
  have hlk := fold_pairk_lk htbl
  have htm60 : Int.tmod (ybi * Int.ofNat (2 ^ 60)) P = (ybi * Int.ofNat (2 ^ 60)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  have htm12 : Int.tmod (ybi * Int.ofNat (2 ^ 12)) P = (ybi * Int.ofNat (2 ^ 12)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  have htm84 : Int.tmod (ybi * Int.ofNat (2 ^ 84)) P = (ybi * Int.ofNat (2 ^ 84)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  rw [m2v2FnOps_29_size]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 172)
  -- Pair 0: (60, false) on (w14, w15)
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 60 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm60]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 60))
  rw [htm60]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 60)) % P, w14, w15, _, hM, hr,
     fold_shift_mod_canon ybi 60, hw14, hw15, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  -- Pair 1: (12, true) on (w12, w13)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 12 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 12 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 12 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm12]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 12))
  rw [htm12]
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 12)) % P, w13, w12, _, hM, hr,
     fold_shift_mod_canon ybi 12, hw13, hw12, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  -- Pair 2: (84, true) on (w10, w11)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x54]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x54 84 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 84 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 84 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 84 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm84]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 84))
  rw [htm84]
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 84)) % P, w11, w10, _, hM, hr,
     fold_shift_mod_canon ybi 84, hw11, hw10, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  -- Setup for Pair 3: (36, false)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x24 36 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 36 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 36 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_41` (`id = 0xbd`, 40 ops, cost `172`):**
    Reusable 3-pair butterfly (`(24,false), (72,false), (48,true)`) plus `OP_3` setup for shift-0 pair;
    shared by Level 2 pairs 4–6 and Level 3 pairs 0–2. -/
theorem cert_m2v2_fn41_T0_FOLD4_P2 :
    FnSpec m2v2FnOps_41 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 172 ∧ fnOut = fn ∧
      ∃ (M : Nat) (r : EF3) (ybi w7 w6 w5 w4 w3 w2 : Int) (rest : List ByteArray),
        M ≤ 54 * PNat ^ 2 ∧ r.canonical ∧ FpCanon ybi ∧
        PackedBound M w7 ∧ PackedBound M w6 ∧ PackedBound M w5 ∧
        PackedBound M w4 ∧ PackedBound M w3 ∧ PackedBound M w2 ∧
        let hdr := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
                   encodeScriptNum (colsk r).1 :: encodeScriptNum ybi :: rest
        sin = encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 ::
              encodeScriptNum (colsk r).1 :: encodeScriptNum ybi ::
              encodeScriptNum w7 :: encodeScriptNum w6 :: encodeScriptNum w5 ::
              encodeScriptNum w4 :: encodeScriptNum w3 :: encodeScriptNum w2 :: rest ∧
        sout = encodeScriptNum (Int.ofNat 3) :: hdr ∧
        altOut = encodeScriptNum (pairkSigned r ybi 48 true w2 w3) ::
                 encodeScriptNum (pairkSigned r ybi 72 false w4 w5) ::
                 encodeScriptNum (pairkSigned r ybi 24 false w6 w7) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, M, r, ybi, w7, w6, w5, w4, w3, w2, rest,
     hM, hr, hybi, hw7, hw6, hw5, hw4, hw3, hw2, hsin, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst haltOut
  have hlk := fold_pairk_lk htbl
  have htm24 : Int.tmod (ybi * Int.ofNat (2 ^ 24)) P = (ybi * Int.ofNat (2 ^ 24)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  have htm72 : Int.tmod (ybi * Int.ofNat (2 ^ 72)) P = (ybi * Int.ofNat (2 ^ 72)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  have htm48 : Int.tmod (ybi * Int.ofNat (2 ^ 48)) P = (ybi * Int.ofNat (2 ^ 48)) % P :=
    fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 (by decide))
  rw [m2v2FnOps_41_size]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+
    (1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 172)
  -- (24, false) on (w6, w7)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x18 24 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 24 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 24 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 24 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm24]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 24))
  rw [htm24]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 24)) % P, w6, w7, _, hM, hr,
     fold_shift_mod_canon ybi 24, hw6, hw7, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  -- (72, false) on (w4, w5)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x48 72 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 72 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 72 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 72 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm72]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 72))
  rw [htm72]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 72)) % P, w4, w5, _, hM, hr,
     fold_shift_mod_canon ybi 72, hw4, hw5, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  -- (48, true) on (w2, w3)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x30 48 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hybi) (fitsNum_small 48 (by decide)) (by decide)
    (fold_shift_fits ybi hybi 48 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi hybi 48 (by decide)) m2v2_fitsNum_P (by decide)
    (by rw [htm48]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi 48))
  rw [htm48]
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, r, (ybi * Int.ofNat (2 ^ 48)) % P, w3, w2, _, hM, hr,
     fold_shift_mod_canon ybi 48, hw3, hw2, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_18` (`id = 0xa6`, 40 ops, cost `256`):**
    Pops remaining Level-2 outputs + `ybi3`, runs all 4 Level-3 butterflies (`foldLevelPacked a3 ybi3 t0Sched3`),
    pops Level-3 outputs + `ybi4`, and sets up `P :: (ybi4 * 2^48)` for Level-4 pair 0. -/
theorem cert_m2v2_fn18_T0_FOLD4_L3 :
    FnSpec m2v2FnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 256 ∧ fnOut = fn ∧
      ∃ (M : Nat) (a2 a3 a4 a5 : EF3) (ybi3 ybi4 : Int) (u7 u6 u5 u4 u3 u2 u1 u0 : Int) (rest : List ByteArray),
        M ≤ 54 * PNat ^ 2 ∧ a3.canonical ∧ FpCanon ybi3 ∧ FpCanon ybi4 ∧
        PackedBound M u7 ∧ PackedBound M u6 ∧ PackedBound M u5 ∧ PackedBound M u4 ∧
        PackedBound M u3 ∧ PackedBound M u2 ∧ PackedBound M u1 ∧ PackedBound M u0 ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        let v3 := pairkSigned a3 ybi3 24 false u6 u7
        let v2 := pairkSigned a3 ybi3 72 false u4 u5
        let v1 := pairkSigned a3 ybi3 48 true u2 u3
        let v0 := pairkSigned a3 ybi3 0 false u0 u1
        sin = encodeScriptNum u2 :: encodeScriptNum u1 :: encodeScriptNum u0 :: hoisted ∧
        alt = encodeScriptNum u3 :: encodeScriptNum u4 :: encodeScriptNum u5 ::
              encodeScriptNum u6 :: encodeScriptNum u7 :: encodeScriptNum ybi3 ::
              encodeScriptNum ybi4 :: altOut ∧
        sout = encodeScriptNum P :: encodeScriptNum (ybi4 * Int.ofNat (2 ^ 48)) ::
               encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
               encodeScriptNum ybi4 ::
               encodeScriptNum v3 :: encodeScriptNum v2 :: encodeScriptNum v1 :: encodeScriptNum v0 :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, M, a2, a3, a4, a5, ybi3, ybi4, u7, u6, u5, u4, u3, u2, u1, u0, rest,
     hM, ha3, hy3, hy4, hu7, hu6, hu5, hu4, hu3, hu2, hu1, hu0, hsin, halt, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst halt; subst hsout
  have hlk41 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_41
  have hlk80 := fold_pairk_lk htbl
  rw [m2v2FnOps_18_size]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+172+(1+(1+(1+(1+(1+(1+(1+44+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 256)
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_17]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_17]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_17]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn41_T0_FOLD4_P2 hact (by decide) rfl hlk41 decode_m2v2FnBody_41
    ⟨hcfg, htbl, rfl, rfl, M, a3, ybi3, u7, u6, u5, u4, u3, u2, _, hM, ha3, hy3, hu7, hu6, hu5, hu4, hu3, hu2, rfl, rfl, rfl⟩
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
    ⟨hcfg, rfl, rfl, rfl, M, a3, ybi3, u0, u1, _, hM, ha3, hy3, hu0, hu1, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_2drop hact (by decide) rfl
  apply rt_2drop hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [fold_enc_b 0x30 48 (by decide) (by decide) rfl]
  apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hy4) (fitsNum_small 48 (by decide)) (by decide)
    (fold_shift_fits ybi4 hy4 48 (by decide))
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_P]
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_8` (`id = 0x9c`, 40 ops, cost `728`):**
    Executes Levels 2 and 3 of `T0_FOLD4` on 16 packed values `[w15, ..., w0]` (limb bound `≤ 4·P²`)
    and sets up `5 :: ((ybi4 * 2^48) % P)` for Level 4 pair 0. -/
theorem cert_m2v2_fn8_T0_FOLD4_L234 :
    FnSpec m2v2FnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 728 ∧ fnOut = fn ∧
      ∃ (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 : Int) (ws : List Int) (rest : List ByteArray),
        a2.canonical ∧ a3.canonical ∧ FpCanon ybi2 ∧ FpCanon ybi3 ∧ FpCanon ybi4 ∧
        ws.length = 16 ∧ (∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        let l2 := foldLevelPacked a2 ybi2 t0Sched4 ws
        let l3 := foldLevelPacked a3 ybi3 t0Sched3 l2
        sin = ws.map encodeScriptNum ++ hoisted ∧
        alt = encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: altOut ∧
        sout = encodeScriptNum (Int.ofNat 5) :: encodeScriptNum ((ybi4 * Int.ofNat (2 ^ 48)) % P) ::
               encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
               encodeScriptNum ybi4 :: (l3.map encodeScriptNum ++ hoisted)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, a2, a3, a4, a5, ybi2, ybi3, ybi4, ws, rest,
     ha2, ha3, hy2, hy3, hy4, hlen, hws, hsin, halt, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst halt; subst hsout
  match ws, hlen, hws with
  | [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], _, hws' =>
    have hw : ∀ x ∈ [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0],
        PackedBound (4 * PNat ^ 2) x := hws'
    have h4le54 : 4 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have h11le54 : 11 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have hpb : ∀ x ∈ [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0],
        PackedBound (4 * PNat ^ 2) x := hw
    have hpbU : ∀ (s : Nat) (neg : Bool) (lo hi : Int),
        PackedBound (4 * PNat ^ 2) lo → PackedBound (4 * PNat ^ 2) hi →
        PackedBound (11 * PNat ^ 2) (pairkSigned a2 ybi2 s neg lo hi) := fun s neg lo hi hlo hhi => by
      have h11 : 2 * (4 * PNat ^ 2) + 3 * PNat ^ 2 ≤ 11 * PNat ^ 2 := by unfold PNat; decide
      unfold pairkSigned; dsimp only
      split
      · exact packedBound_mono h11 (pairkSpec_packedBound ha2 hhi hlo)
      · exact packedBound_mono h11 (pairkSpec_packedBound ha2 hlo hhi)
    have hlk29 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_29
    have hlk41 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_41
    have hlk18 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_18
    have hlk80 := fold_pairk_lk htbl
    have htm36 : Int.tmod (ybi2 * Int.ofNat (2 ^ 36)) P = (ybi2 * Int.ofNat (2 ^ 36)) % P :=
      fold_tmod_eq_emod _ (Int.mul_nonneg hy2.1 (by decide))
    have htm48 : Int.tmod (ybi4 * Int.ofNat (2 ^ 48)) P = (ybi4 * Int.ofNat (2 ^ 48)) % P :=
      fold_tmod_eq_emod _ (Int.mul_nonneg hy4.1 (by decide))
    dsimp only [t0Sched4, t0Sched3, foldLevelPacked, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rw [m2v2FnOps_8_size]
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+172+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+172+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+256+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 728)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [fold_enc_b 0x1c 28 (by decide) (by decide) rfl]
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 28 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [fold_enc_b 0x1c 28 (by decide) (by decide) rfl]
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 28 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [fold_enc_b 0x1c 28 (by decide) (by decide) rfl]
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 28 (by decide)) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x3c]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [fold_enc_b 0x3c 60 (by decide) (by decide) rfl]
    apply rt_lshift hcfg hact (by decide) rfl (m2v2_fitsNum_canon hy2) (fitsNum_small 60 (by decide)) (by decide)
      (fold_shift_fits ybi2 hy2 60 (by decide))
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn29_T0_FOLD4_P1 hact (by decide) rfl hlk29 decode_m2v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, 4 * PNat ^ 2, a2, ybi2, w15, w14, w13, w12, w11, w10, _, h4le54, ha2, hy2,
       hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp),
       rfl, rfl, rfl⟩
    -- Pair 3: (36, false) on (w8, w9)
    apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi2 hy2 36 (by decide)) m2v2_fitsNum_P (by decide)
      (by rw [htm36]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi2 36))
    rw [htm36]
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
      ⟨hcfg, rfl, rfl, rfl, 4 * PNat ^ 2, a2, (ybi2 * Int.ofNat (2 ^ 36)) % P, w8, w9, _, h4le54, ha2,
       fold_shift_mod_canon ybi2 36, hpb _ (by simp), hpb _ (by simp), rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    -- Pairs 4,5,6 via fn41
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn41_T0_FOLD4_P2 hact (by decide) rfl hlk41 decode_m2v2FnBody_41
      ⟨hcfg, htbl, rfl, rfl, 4 * PNat ^ 2, a2, ybi2, w7, w6, w5, w4, w3, w2, _, h4le54, ha2, hy2,
       hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp), hpb _ (by simp),
       rfl, rfl, rfl⟩
    -- Pair 7: (0, false) on (w0, w1)
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
      ⟨hcfg, rfl, rfl, rfl, 4 * PNat ^ 2, a2, ybi2, w0, w1, _, h4le54, ha2, hy2,
       hpb _ (by simp), hpb _ (by simp), rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    -- Level 3 via fn18
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn18_T0_FOLD4_L3 hact (by decide) rfl hlk18 decode_m2v2FnBody_18
      ⟨hcfg, htbl, rfl, rfl, 11 * PNat ^ 2, a2, a3, a4, a5, ybi3, ybi4,
       pairkSigned a2 ybi2 60 false w14 w15, pairkSigned a2 ybi2 12 true w12 w13,
       pairkSigned a2 ybi2 84 true w10 w11, pairkSigned a2 ybi2 36 false w8 w9,
       pairkSigned a2 ybi2 24 false w6 w7, pairkSigned a2 ybi2 72 false w4 w5,
       pairkSigned a2 ybi2 48 true w2 w3, pairkSigned a2 ybi2 0 false w0 w1, rest,
       h11le54, ha3, hy3, hy4,
       hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)), hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)),
       hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)), hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)),
       hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)), hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)),
       hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)), hpbU _ _ _ _ (hpb _ (by simp)) (hpb _ (by simp)),
       rfl, rfl, rfl⟩
    apply rt_mod hcfg hact (by decide) rfl (fold_shift_fits ybi4 hy4 48 (by decide)) m2v2_fitsNum_P (by decide)
      (by rw [htm48]; exact m2v2_fitsNum_canon (fold_shift_mod_canon ybi4 48))
    rw [htm48]
    apply rt_smallInt 5 hact (by decide) rfl
    exact runsTo_refl _

/-- **Certified `m2v2FnOps_0` (`id = 0x94`, `T0_FOLD4`, 40 ops, cost `900`):**
    Complete 4-level binary Kronecker fold tree on 16 packed values (`4·P² → 11·P² → 25·P² → 53·P² → 109·P²`),
    matching `WhirD13V2Spec.t0Fold4Spec` (and `unpack17_t0Fold4Spec` / `t0Fold4Spec_packedBound`). -/
theorem cert_m2v2_fn0_T0_FOLD4 :
    FnSpec m2v2FnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 900 ∧ fnOut = fn ∧
      ∃ (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int) (rest : List ByteArray),
        a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        FpCanon ybi2 ∧ FpCanon ybi3 ∧ FpCanon ybi4 ∧ FpCanon ybi5 ∧
        ws.length = 16 ∧ (∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        alt = encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut ∧
        sin = ws.map encodeScriptNum ++ hoisted ∧
        sout = encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, a2, a3, a4, a5, ybi2, ybi3, ybi4, ybi5, ws, rest,
     ha2, ha3, ha4, ha5, hy2, hy3, hy4, hy5, hlen, hws, halt, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst halt; subst hsin; subst hsout
  match ws, hlen, hws with
  | [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], _, hws' =>
    have h4le54 : 4 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have h11le54 : 11 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have h25le54 : 25 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have h53le54 : 53 * PNat ^ 2 ≤ 54 * PNat ^ 2 := by omega
    have hstepPB : ∀ {M : Nat} {r : EF3} {ybi lo hi : Int} (s : Nat) (neg : Bool),
        r.canonical → PackedBound M lo → PackedBound M hi →
        PackedBound (2 * M + 3 * PNat ^ 2) (pairkSigned r ybi s neg lo hi) := fun s neg hr hlo hhi => by
      unfold pairkSigned; dsimp only
      split
      · exact pairkSpec_packedBound hr hhi hlo
      · exact pairkSpec_packedBound hr hlo hhi
    have hpb2 : ∀ (s : Nat) (neg : Bool) (lo hi : Int),
        PackedBound (4 * PNat ^ 2) lo → PackedBound (4 * PNat ^ 2) hi →
        PackedBound (11 * PNat ^ 2) (pairkSigned a2 ybi2 s neg lo hi) := fun s neg lo hi hlo hhi =>
      packedBound_mono (by unfold PNat; decide) (hstepPB s neg ha2 hlo hhi)
    have hpb3 : ∀ (s : Nat) (neg : Bool) (lo hi : Int),
        PackedBound (11 * PNat ^ 2) lo → PackedBound (11 * PNat ^ 2) hi →
        PackedBound (25 * PNat ^ 2) (pairkSigned a3 ybi3 s neg lo hi) := fun s neg lo hi hlo hhi =>
      packedBound_mono (by unfold PNat; decide) (hstepPB s neg ha3 hlo hhi)
    have hpb4 : ∀ (s : Nat) (neg : Bool) (lo hi : Int),
        PackedBound (25 * PNat ^ 2) lo → PackedBound (25 * PNat ^ 2) hi →
        PackedBound (53 * PNat ^ 2) (pairkSigned a4 ybi4 s neg lo hi) := fun s neg lo hi hlo hhi =>
      packedBound_mono (by unfold PNat; decide) (hstepPB s neg ha4 hlo hhi)
    have hlk8 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_8
    have hlk80 := fold_pairk_lk htbl
    let l2 := foldLevelPacked a2 ybi2 t0Sched4 [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    let l3 := foldLevelPacked a3 ybi3 t0Sched3 l2
    dsimp only [t0Fold4Spec, t0Sched4, t0Sched3, t0Sched2, t0Sched1, foldLevelPacked, List.headD] at l2 l3 ⊢
    rw [m2v2FnOps_0_size]
    apply rt_cast_cost (by omega : 1+(1+728+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+44+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 900)
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn8_T0_FOLD4_L234 hact (by decide) rfl hlk8 decode_m2v2FnBody_8
      ⟨hcfg, htbl, rfl, rfl, a2, a3, a4, a5, ybi2, ybi3, ybi4,
       [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0], rest,
       ha2, ha3, hy2, hy3, hy4, rfl, hws', rfl, rfl, rfl⟩
    dsimp only [t0Sched4, t0Sched3, foldLevelPacked, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have hv3 : PackedBound (25 * PNat ^ 2) (pairkSigned a3 ybi3 24 false (pairkSigned a2 ybi2 12 true w12 w13) (pairkSigned a2 ybi2 60 false w14 w15)) :=
      hpb3 24 false _ _ (hpb2 12 true w12 w13 (hws' w12 (by simp)) (hws' w13 (by simp))) (hpb2 60 false w14 w15 (hws' w14 (by simp)) (hws' w15 (by simp)))
    have hv2 : PackedBound (25 * PNat ^ 2) (pairkSigned a3 ybi3 72 false (pairkSigned a2 ybi2 36 false w8 w9) (pairkSigned a2 ybi2 84 true w10 w11)) :=
      hpb3 72 false _ _ (hpb2 36 false w8 w9 (hws' w8 (by simp)) (hws' w9 (by simp))) (hpb2 84 true w10 w11 (hws' w10 (by simp)) (hws' w11 (by simp)))
    have hv1 : PackedBound (25 * PNat ^ 2) (pairkSigned a3 ybi3 48 true (pairkSigned a2 ybi2 72 false w4 w5) (pairkSigned a2 ybi2 24 false w6 w7)) :=
      hpb3 48 true _ _ (hpb2 72 false w4 w5 (hws' w4 (by simp)) (hws' w5 (by simp))) (hpb2 24 false w6 w7 (hws' w6 (by simp)) (hws' w7 (by simp)))
    have hv0 : PackedBound (25 * PNat ^ 2) (pairkSigned a3 ybi3 0 false (pairkSigned a2 ybi2 0 false w0 w1) (pairkSigned a2 ybi2 48 true w2 w3)) :=
      hpb3 0 false _ _ (hpb2 0 false w0 w1 (hws' w0 (by simp)) (hws' w1 (by simp))) (hpb2 48 true w2 w3 (hws' w2 (by simp)) (hws' w3 (by simp)))
    -- Level 4 Pair 0: (48, true) on (v2, v3)
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
      ⟨hcfg, rfl, rfl, rfl, 25 * PNat ^ 2, a4, (ybi4 * Int.ofNat (2 ^ 48)) % P, _, _, _, h25le54, ha4,
       fold_shift_mod_canon ybi4 48, hv3, hv2, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    -- Level 4 Pair 1: (0, false) on (v0, v1)
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
      ⟨hcfg, rfl, rfl, rfl, 25 * PNat ^ 2, a4, ybi4, _, _, _, h25le54, ha4, hy4, hv0, hv1, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    -- Level 5 Pair 0: (0, false)
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn80_PAIRK hact (by decide) rfl hlk80 decode_m2v2FnBody_80
      ⟨hcfg, rfl, rfl, rfl, 53 * PNat ^ 2, a5, ybi5, _, _, _, h53le54, ha5, hy5,
       hpb4 0 false _ _ hv0 hv1, hpb4 48 true _ _ hv2 hv3, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_2drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_refl _

/-! ## Section 3: `fn82` (`FOLD_T0_BASE_K6`, `id = 0x2f`, 223 ops, cost `2779`) -/

private def fn82Get? (i : Nat) : Option Opcode :=
  match i / 40 with
  | 0 => m2v2Fn_82__c0[i % 40]?
  | 1 => m2v2Fn_82__c1[i % 40]?
  | 2 => m2v2Fn_82__c2[i % 40]?
  | 3 => m2v2Fn_82__c3[i % 40]?
  | 4 => m2v2Fn_82__c4[i % 40]?
  | 5 => m2v2Fn_82__c5[i % 40]?
  | _ => none

private theorem fn82_get_eq (i : Nat) (hi : i < 223) :
    m2v2FnOps_82[i]? = fn82Get? i := by
  have h1 : i < 160 ∨ 160 ≤ i := Nat.lt_or_ge i 160
  rcases h1 with hlt160 | hge160
  · rw [show m2v2FnOps_82 = m2v2Fn_82__t1_0 ++ m2v2Fn_82__t0_2 from rfl,
        Array.getElem?_append_left (by rw [m2v2Fn_82__sz_t1_0]; exact hlt160)]
    have h2 : i < 80 ∨ 80 ≤ i := Nat.lt_or_ge i 80
    rcases h2 with hlt80 | hge80
    · rw [show m2v2Fn_82__t1_0 = m2v2Fn_82__t0_0 ++ m2v2Fn_82__t0_1 from rfl,
          Array.getElem?_append_left (by rw [m2v2Fn_82__sz_t0_0]; exact hlt80)]
      have h3 : i < 40 ∨ 40 ≤ i := Nat.lt_or_ge i 40
      rcases h3 with hlt40 | hge40
      · rw [show m2v2Fn_82__t0_0 = m2v2Fn_82__c0 ++ m2v2Fn_82__c1 from rfl,
            Array.getElem?_append_left (by rw [m2v2Fn_82__sz_c0]; exact hlt40)]
        unfold fn82Get?; rw [show i / 40 = 0 by omega, show i % 40 = i by omega]; rfl
      · rw [show m2v2Fn_82__t0_0 = m2v2Fn_82__c0 ++ m2v2Fn_82__c1 from rfl,
            Array.getElem?_append_right (by rw [m2v2Fn_82__sz_c0]; exact hge40), m2v2Fn_82__sz_c0]
        unfold fn82Get?; rw [show i / 40 = 1 by omega, show i % 40 = i - 40 by omega]; rfl
    · rw [show m2v2Fn_82__t1_0 = m2v2Fn_82__t0_0 ++ m2v2Fn_82__t0_1 from rfl,
          Array.getElem?_append_right (by rw [m2v2Fn_82__sz_t0_0]; exact hge80), m2v2Fn_82__sz_t0_0]
      have h3 : i - 80 < 40 ∨ 40 ≤ i - 80 := Nat.lt_or_ge (i - 80) 40
      rcases h3 with hlt | hge
      · rw [show m2v2Fn_82__t0_1 = m2v2Fn_82__c2 ++ m2v2Fn_82__c3 from rfl,
            Array.getElem?_append_left (by rw [m2v2Fn_82__sz_c2]; exact hlt)]
        unfold fn82Get?; rw [show i / 40 = 2 by omega, show i % 40 = i - 80 by omega]; rfl
      · rw [show m2v2Fn_82__t0_1 = m2v2Fn_82__c2 ++ m2v2Fn_82__c3 from rfl,
            Array.getElem?_append_right (by rw [m2v2Fn_82__sz_c2]; exact hge), m2v2Fn_82__sz_c2]
        unfold fn82Get?; rw [show i / 40 = 3 by omega, show i % 40 = i - 80 - 40 by omega]; rfl
  · rw [show m2v2FnOps_82 = m2v2Fn_82__t1_0 ++ m2v2Fn_82__t0_2 from rfl,
        Array.getElem?_append_right (by rw [m2v2Fn_82__sz_t1_0]; exact hge160), m2v2Fn_82__sz_t1_0]
    have h3 : i - 160 < 40 ∨ 40 ≤ i - 160 := Nat.lt_or_ge (i - 160) 40
    rcases h3 with hlt | hge
    · rw [show m2v2Fn_82__t0_2 = m2v2Fn_82__c4 ++ m2v2Fn_82__c5 from rfl,
          Array.getElem?_append_left (by rw [m2v2Fn_82__sz_c4]; exact hlt)]
      unfold fn82Get?; rw [show i / 40 = 4 by omega, show i % 40 = i - 160 by omega]; rfl
    · rw [show m2v2Fn_82__t0_2 = m2v2Fn_82__c4 ++ m2v2Fn_82__c5 from rfl,
          Array.getElem?_append_right (by rw [m2v2Fn_82__sz_c4]; exact hge), m2v2Fn_82__sz_c4]
      unfold fn82Get?; rw [show i / 40 = 5 by omega, show i % 40 = i - 160 - 40 by omega]; rfl

private theorem fn82_op_of_get {i : Nat} {op : Opcode} (hi : i < 223) (hg : fn82Get? i = some op) :
    m2v2FnOps_82[i]'(by rw [m2v2FnOps_82_size]; exact hi) = op := by
  have h1 : m2v2FnOps_82[i]? = some op := (fn82_get_eq i hi).trans hg
  have h2 : m2v2FnOps_82[i]? = some (m2v2FnOps_82[i]'(by rw [m2v2FnOps_82_size]; exact hi)) :=
    Array.getElem?_eq_getElem (by rw [m2v2FnOps_82_size]; exact hi)
  exact Option.some.inj (h2.symm.trans h1)

private theorem fn82_scale_pack17_eq (a : EF3) (s : Int) (ha : a.canonical) (hs : FpCanon s) :
    ∃ x0 x1 x2 : Nat,
      x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
      s * pack17 a = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) ∧
      EF3.scale a s = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
  have hP16 : PNat * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
  have hs0 : 0 ≤ s := hs.1; have hs1 : s < P := hs.2
  have hsEq : s = Int.ofNat s.toNat := (Int.toNat_of_nonneg hs0).symm
  have hsLt : s.toNat < PNat := by have hPEq : P = Int.ofNat PNat := rfl; rw [hsEq, hPEq] at hs1; exact Int.ofNat_lt.mp hs1
  have hc0 : a.c0 = Int.ofNat a.c0.toNat := (Int.toNat_of_nonneg ha.1.1).symm
  have hc1 : a.c1 = Int.ofNat a.c1.toNat := (Int.toNat_of_nonneg ha.2.1.1).symm
  have hc2 : a.c2 = Int.ofNat a.c2.toNat := (Int.toNat_of_nonneg ha.2.2.1).symm
  have ha0 : a.c0.toNat < PNat := fpCanon_toNat_lt ha.1
  have ha1 : a.c1.toNat < PNat := fpCanon_toNat_lt ha.2.1
  have ha2 : a.c2.toNat < PNat := fpCanon_toNat_lt ha.2.2
  refine ⟨s.toNat * a.c0.toNat, s.toNat * a.c1.toNat, s.toNat * a.c2.toNat,
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hsLt ha0) hP16,
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hsLt ha1) hP16,
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hsLt ha2) hP16, ?_, ?_⟩
  · unfold pack17; rw [hsEq, hc0, hc1, hc2]
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by unfold B136; decide
    have hB2 : B272 = Int.ofNat (256 ^ 34) := by unfold B272; decide
    rw [hB1, hB2]
    have hnat : s.toNat * (a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * 256 ^ 34) =
        s.toNat * a.c0.toNat + 256 ^ 17 * (s.toNat * a.c1.toNat + 256 ^ 17 * (s.toNat * a.c2.toNat)) := by
      have hsq : 256 ^ 34 = 256 ^ 17 * 256 ^ 17 := by decide
      rw [hsq, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hm1 : s.toNat * (a.c1.toNat * 256 ^ 17) = 256 ^ 17 * (s.toNat * a.c1.toNat) := by
        rw [Nat.mul_comm (a.c1.toNat) (256 ^ 17), ← Nat.mul_assoc, Nat.mul_comm s.toNat (256 ^ 17), Nat.mul_assoc]
      have hm2 : s.toNat * (a.c2.toNat * (256 ^ 17 * 256 ^ 17)) = 256 ^ 17 * (256 ^ 17 * (s.toNat * a.c2.toNat)) := by
        rw [Nat.mul_comm (a.c2.toNat) (256 ^ 17 * 256 ^ 17), ← Nat.mul_assoc,
            Nat.mul_comm s.toNat (256 ^ 17 * 256 ^ 17), Nat.mul_assoc, Nat.mul_assoc]
      rw [hm1, hm2, Nat.add_assoc]
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat hnat
  · unfold EF3.scale fMul; rw [hsEq, hc0, hc1, hc2]
    simp only [EF3.mk.injEq]
    exact ⟨congrArg (· % P) (by rw [Int.mul_comm]; rfl),
           congrArg (· % P) (by rw [Int.mul_comm]; rfl),
           congrArg (· % P) (by rw [Int.mul_comm]; rfl)⟩

private theorem fn82_phaseA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (a0 a1 a2 a3 a4 a5 : EF3) (ha0 : a0.canonical) (ha1 : a1.canonical)
    (ybi : Int) (hybi : FpCanon ybi) (leaf : ByteArray) (rest alt : List ByteArray) :
    let ybi1 := (ybi * ybi) % P
    let ybi2 := (ybi1 * ybi1) % P
    let ybi3 := (ybi2 * ybi2) % P
    let ybi4 := (ybi3 * ybi3) % P
    let ybi5 := (ybi4 * ybi4) % P
    let c0 := EF3.scale a0 ybi
    let c1 := EF3.scale a1 ybi1
    let c01 := EF3.mul c0 c1
    let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                   encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                   encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                   encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                   encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
    RunsTo 129
      { ops := m2v2FnOps_82, ip := 0, codeSep := cs,
        stack := encodeScriptNum ybi :: leaf :: hoisted,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 25, codeSep := cs,
        stack := leaf :: hoisted,
        altStack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c01) ::
                    encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro ybi1 ybi2 ybi3 ybi4 ybi5 c0 c1 c01 hoisted
  have hsqFit : FitsNum (ybi * ybi) := by
    have h1 : ybi.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 ybi hybi
    have hyn : ybi = Int.ofNat ybi.toNat := (Int.toNat_of_nonneg hybi.1).symm
    have hlt : ybi.toNat * ybi.toNat < 256 ^ 16 := by
      have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      have h3 : 256 ^ 8 * 256 ^ 8 = 256 ^ 16 := by rw [← Nat.pow_add]
      omega
    rw [hyn]; exact fitsNum_of_natAbs_lt _ 16 (by decide) hlt
  have hy1 : FpCanon ybi1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have htm1 : Int.tmod (ybi * ybi) P = ybi1 := fold_tmod_eq_emod _ (Int.mul_nonneg hybi.1 hybi.1)
  have hlk25 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_25
  have hlk1 : fnLookup fn (encodeScriptNum 1) = some m2v2FnBody_47 :=
    m2v2_lk_small htbl 1 0x01 m2v2FnBody_47
      (encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_47
  have hlk0 : fnLookup fn ByteArray.empty = some m2v2FnBody_46 := m2v2_lk_0 htbl
  have ⟨x0, x1, x2, hx0, hx1, hx2, hxEq, hxC1⟩ := fn82_scale_pack17_eq a1 ybi1 ha1 hy1
  have ⟨z0, z1, z2, hz0, hz1, hz2, hzEq, hzC0⟩ := fn82_scale_pack17_eq a0 ybi ha0 hybi
  have hfitPkA1 : FitsNum (pack17 a1) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound a1 ha1)
  have hfitPkA0 : FitsNum (pack17 a0) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound a0 ha0)
  have hfitX : FitsNum (ybi1 * pack17 a1) := by
    rw [hxEq]; exact packedBound_fitsNum (M := 128 * 256 ^ 16) (Nat.le_refl _) ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have hfitZ : FitsNum (ybi * pack17 a0) := by
    rw [hzEq]; exact packedBound_fitsNum (M := 128 * 256 ^ 16) (Nat.le_refl _) ⟨z0, z1, z2, hz0, hz1, hz2, rfl⟩
  have hc0C : c0.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hc1C : c1.canonical := ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+24+(1+(1+(1+(1+(1+23+(1+(1+(1+(1+(1+(1+23+(1+(1+(1+(1+34+(1+(1+(1+0)))))))))))))))))))))))) = 129)
  apply rt_dup hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_dup hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_mul hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    (m2v2_fitsNum_canon hybi) (m2v2_fitsNum_canon hybi) hsqFit
  apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
  rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    hsqFit m2v2_fitsNum_P (by decide) (by rw [htm1]; exact m2v2_fitsNum_canon hy1)
  rw [htm1]
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn25_SQ4_TOALT hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    hlk25 decode_m2v2FnBody_25 ⟨hcfg, rfl, rfl, ybi1, _, hy1, rfl, rfl, rfl⟩
  apply rt_smallInt 15 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_pick hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 15 (by decide)) rfl
  apply rt_mul hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    (m2v2_fitsNum_canon hy1) hfitPkA1 hfitX
  apply rt_smallInt 1 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  rw [hxEq]
  apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, hx0, hx1, hx2, rfl, rfl⟩
  rw [← hxC1]
  apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_smallInt 16 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_pick hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 16 (by decide)) rfl
  apply rt_mul hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    (m2v2_fitsNum_canon hybi) hfitPkA0 hfitZ
  apply rt_smallInt 1 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  rw [hzEq]
  apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, z0, z1, z2, _, hz0, hz1, hz2, rfl, rfl⟩
  rw [← hzC0]
  apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_2dup hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, c0, c1, _, hc0C, hc1C, rfl, rfl⟩
  apply rt_toAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_toAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  apply rt_toAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
  exact runsTo_refl _

private theorem fn82_split4_32 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ip : Nat) (hip : ip + 10 ≤ 223)
    (ho0 : fn82Get? ip = some (.push (.direct 1) (ByteArray.mk #[0x40])))
    (ho1 : fn82Get? (ip + 1) = some .opSplit)
    (ho2 : fn82Get? (ip + 2) = some .opSwap)
    (ho3 : fn82Get? (ip + 3) = some (.push (.direct 1) (ByteArray.mk #[0x20])))
    (ho4 : fn82Get? (ip + 4) = some .opSplit)
    (ho5 : fn82Get? (ip + 5) = some .opRot)
    (ho6 : fn82Get? (ip + 6) = some (.push (.direct 1) (ByteArray.mk #[0x20])))
    (ho7 : fn82Get? (ip + 7) = some .opSplit)
    (chunk : ByteArray) (hsz : chunk.size = 128) (stk alt : List ByteArray) :
    RunsTo 8
      { ops := m2v2FnOps_82, ip, codeSep := cs, stack := chunk :: stk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := ip + 8, codeSep := cs,
        stack := chunk.extract 96 128 :: chunk.extract 64 96 :: chunk.extract 32 64 :: chunk.extract 0 32 :: stk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hloSz : (chunk.extract 0 64).size = 64 := by rw [ba_size_extract _ 0 64 (by omega)]; omega
  have hhiSz : (chunk.extract 64 chunk.size).size = 64 := by rw [ba_size_extract _ 64 _ (by omega)]; omega
  have hq0 : (chunk.extract 0 64).extract 0 32 = chunk.extract 0 32 := by
    have := ba_extract_extract chunk 0 64 0 32 (by omega) (by omega); simpa using this
  have hq1 : (chunk.extract 0 64).extract 32 (chunk.extract 0 64).size = chunk.extract 32 64 := by
    rw [hloSz]; have := ba_extract_extract chunk 0 64 32 32 (by omega) (by omega); simpa using this
  have hq2 : (chunk.extract 64 chunk.size).extract 0 32 = chunk.extract 64 96 := by
    have := ba_extract_extract chunk 64 chunk.size 0 32 (by omega) (by omega); simpa using this
  have hq3 : (chunk.extract 64 chunk.size).extract 32 (chunk.extract 64 chunk.size).size = chunk.extract 96 128 := by
    rw [hhiSz]; have := ba_extract_extract chunk 64 chunk.size 32 32 (by omega) (by omega); simpa [hsz] using this
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+0))))))) = 8)
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho0) (by decide) (by decide)
  rw [fold_enc_b 0x40 64 (by decide) (by decide) rfl]
  apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho1) (fitsNum_small 64 (by decide)) (by omega)
  apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho2)
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho3) (by decide) (by decide)
  rw [m2v2_enc_32]
  apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho4) (fitsNum_small 32 (by decide)) (by omega)
  rw [hq0, hq1]
  apply rt_rot hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho5)
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho6) (by decide) (by decide)
  rw [m2v2_enc_32]
  apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho7) (fitsNum_small 32 (by decide)) (by rw [hhiSz]; omega)
  rw [hq2, hq3, show ip + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ip + 8 by omega]
  exact runsTo_refl _

private theorem fn82_phaseB (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (leaf : ByteArray) (hsz : leaf.size = 512)
    (c0b c1b c01b : ByteArray) (stk alt : List ByteArray) :
    RunsTo 50
      { ops := m2v2FnOps_82, ip := 25, codeSep := cs, stack := leaf :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 75, codeSep := cs,
        stack := c01b :: c1b :: c0b ::
          leaf.extract (32 * 15) (32 * 16) :: leaf.extract (32 * 14) (32 * 15) ::
          leaf.extract (32 * 13) (32 * 14) :: leaf.extract (32 * 12) (32 * 13) ::
          leaf.extract (32 * 11) (32 * 12) :: leaf.extract (32 * 10) (32 * 11) ::
          leaf.extract (32 * 9) (32 * 10) :: leaf.extract (32 * 8) (32 * 9) ::
          leaf.extract (32 * 7) (32 * 8) :: leaf.extract (32 * 6) (32 * 7) ::
          leaf.extract (32 * 5) (32 * 6) :: leaf.extract (32 * 4) (32 * 5) ::
          leaf.extract (32 * 3) (32 * 4) :: leaf.extract (32 * 2) (32 * 3) ::
          leaf.extract (32 * 1) (32 * 2) :: leaf.extract (32 * 0) (32 * 1) :: stk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h256lo : (leaf.extract 0 256).size = 256 := by rw [ba_size_extract _ 0 256 (by omega)]; omega
  have h256hi : (leaf.extract 256 leaf.size).size = 256 := by rw [ba_size_extract _ 256 _ (by omega)]; omega
  have hc0 : (leaf.extract 0 256).extract 0 128 = leaf.extract 0 128 := by
    have := ba_extract_extract leaf 0 256 0 128 (by omega) (by omega); simpa using this
  have hc1 : (leaf.extract 0 256).extract 128 (leaf.extract 0 256).size = leaf.extract 128 256 := by
    rw [h256lo]; have := ba_extract_extract leaf 0 256 128 128 (by omega) (by omega); simpa using this
  have hc2 : (leaf.extract 256 leaf.size).extract 0 128 = leaf.extract 256 384 := by
    have := ba_extract_extract leaf 256 leaf.size 0 128 (by omega) (by omega); simpa using this
  have hc3 : (leaf.extract 256 leaf.size).extract 128 (leaf.extract 256 leaf.size).size = leaf.extract 384 512 := by
    rw [h256hi]; have := ba_extract_extract leaf 256 leaf.size 128 128 (by omega) (by omega); simpa [hsz] using this
  have hseg : ∀ (base a : Nat), base + 128 ≤ 512 → a + 32 ≤ 128 →
      (leaf.extract base (base + 128)).extract a (a + 32) = leaf.extract (base + a) (base + a + 32) := fun base a hb ha => by
    have := ba_extract_extract leaf base (base + 128) a 32 (by omega) (by omega)
    simpa [Nat.add_assoc] using this
  have hPre6 : RunsTo 6
      { ops := m2v2FnOps_82, ip := 25, codeSep := cs, stack := leaf :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 31, codeSep := cs,
        stack := leaf.extract 0 128 :: leaf.extract 128 256 :: leaf.extract 256 leaf.size :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+0))))) = 6)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fold_enc_256]
    apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 256 (by decide)) (by omega)
    apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fold_enc_128]
    apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 128 (by decide)) (by omega)
    rw [hc0, hc1]
    apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hS0 := fn82_split4_32 tx idx cfg hcfg fn cs ctrl hact 31 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (leaf.extract 0 128) (by rw [ba_size_extract _ 0 128 (by omega)]; omega)
    (leaf.extract 128 256 :: leaf.extract 256 leaf.size :: stk) (c0b :: c1b :: c01b :: alt)
  have hR1 : RunsTo 2
      { ops := m2v2FnOps_82, ip := 39, codeSep := cs,
        stack := (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 ::
                 leaf.extract 128 256 :: leaf.extract 256 leaf.size :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 41, codeSep := cs,
        stack := leaf.extract 128 256 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 ::
                 leaf.extract 256 leaf.size :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+0) = 2)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 4 (by decide)) rfl
    exact runsTo_refl _
  have hS1 := fn82_split4_32 tx idx cfg hcfg fn cs ctrl hact 41 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (leaf.extract 128 256) (by rw [ba_size_extract _ 128 256 (by omega)]; omega)
    ((leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
     (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 ::
     leaf.extract 256 leaf.size :: stk) (c0b :: c1b :: c01b :: alt)
  have hMid5 : RunsTo 5
      { ops := m2v2FnOps_82, ip := 49, codeSep := cs,
        stack := (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
                 (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 ::
                 leaf.extract 256 leaf.size :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 54, codeSep := cs,
        stack := leaf.extract 256 384 :: leaf.extract 384 512 ::
                 (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
                 (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+0)))) = 5)
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fold_enc_128]
    apply rt_split hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 128 (by decide)) (by omega)
    rw [hc2, hc3]
    apply rt_swap hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hS2 := fn82_split4_32 tx idx cfg hcfg fn cs ctrl hact 54 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (leaf.extract 256 384) (by rw [ba_size_extract _ 256 384 (by omega)]; omega)
    (leaf.extract 384 512 ::
     (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
     (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
     (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
     (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk)
    (c0b :: c1b :: c01b :: alt)
  have hR3 : RunsTo 2
      { ops := m2v2FnOps_82, ip := 62, codeSep := cs,
        stack := (leaf.extract 256 384).extract 96 128 :: (leaf.extract 256 384).extract 64 96 ::
                 (leaf.extract 256 384).extract 32 64 :: (leaf.extract 256 384).extract 0 32 ::
                 leaf.extract 384 512 ::
                 (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
                 (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 64, codeSep := cs,
        stack := leaf.extract 384 512 ::
                 (leaf.extract 256 384).extract 96 128 :: (leaf.extract 256 384).extract 64 96 ::
                 (leaf.extract 256 384).extract 32 64 :: (leaf.extract 256 384).extract 0 32 ::
                 (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
                 (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+0) = 2)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_roll hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (fitsNum_small 4 (by decide)) rfl
    exact runsTo_refl _
  have hS3 := fn82_split4_32 tx idx cfg hcfg fn cs ctrl hact 64 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    (leaf.extract 384 512) (by rw [ba_size_extract _ 384 512 (by omega)]; omega)
    ((leaf.extract 256 384).extract 96 128 :: (leaf.extract 256 384).extract 64 96 ::
     (leaf.extract 256 384).extract 32 64 :: (leaf.extract 256 384).extract 0 32 ::
     (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
     (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
     (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
     (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk)
    (c0b :: c1b :: c01b :: alt)
  have hPost3 : RunsTo 3
      { ops := m2v2FnOps_82, ip := 72, codeSep := cs,
        stack := (leaf.extract 384 512).extract 96 128 :: (leaf.extract 384 512).extract 64 96 ::
                 (leaf.extract 384 512).extract 32 64 :: (leaf.extract 384 512).extract 0 32 ::
                 (leaf.extract 256 384).extract 96 128 :: (leaf.extract 256 384).extract 64 96 ::
                 (leaf.extract 256 384).extract 32 64 :: (leaf.extract 256 384).extract 0 32 ::
                 (leaf.extract 128 256).extract 96 128 :: (leaf.extract 128 256).extract 64 96 ::
                 (leaf.extract 128 256).extract 32 64 :: (leaf.extract 128 256).extract 0 32 ::
                 (leaf.extract 0 128).extract 96 128 :: (leaf.extract 0 128).extract 64 96 ::
                 (leaf.extract 0 128).extract 32 64 :: (leaf.extract 0 128).extract 0 32 :: stk,
        altStack := c0b :: c1b :: c01b :: alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 75, codeSep := cs,
        stack := c01b :: c1b :: c0b ::
          leaf.extract (32 * 15) (32 * 16) :: leaf.extract (32 * 14) (32 * 15) ::
          leaf.extract (32 * 13) (32 * 14) :: leaf.extract (32 * 12) (32 * 13) ::
          leaf.extract (32 * 11) (32 * 12) :: leaf.extract (32 * 10) (32 * 11) ::
          leaf.extract (32 * 9) (32 * 10) :: leaf.extract (32 * 8) (32 * 9) ::
          leaf.extract (32 * 7) (32 * 8) :: leaf.extract (32 * 6) (32 * 7) ::
          leaf.extract (32 * 5) (32 * 6) :: leaf.extract (32 * 4) (32 * 5) ::
          leaf.extract (32 * 3) (32 * 4) :: leaf.extract (32 * 2) (32 * 3) ::
          leaf.extract (32 * 1) (32 * 2) :: leaf.extract (32 * 0) (32 * 1) :: stk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hseg 0 0 (by decide) (by decide), hseg 0 32 (by decide) (by decide),
        hseg 0 64 (by decide) (by decide), hseg 0 96 (by decide) (by decide),
        hseg 128 0 (by decide) (by decide), hseg 128 32 (by decide) (by decide),
        hseg 128 64 (by decide) (by decide), hseg 128 96 (by decide) (by decide),
        hseg 256 0 (by decide) (by decide), hseg 256 32 (by decide) (by decide),
        hseg 256 64 (by decide) (by decide), hseg 256 96 (by decide) (by decide),
        hseg 384 0 (by decide) (by decide), hseg 384 32 (by decide) (by decide),
        hseg 384 64 (by decide) (by decide), hseg 384 96 (by decide) (by decide)]
    apply rt_cast_cost (by decide : 1+(1+(1+0)) = 3)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans hPre6 (runsTo_trans hS0 (runsTo_trans hR1 (runsTo_trans hS1
      (runsTo_trans hMid5 (runsTo_trans hS2 (runsTo_trans hR3 (runsTo_trans hS3 hPost3))))))))

private def fn82PushNatOp (n : Nat) : Opcode :=
  if n ≤ 16 then .opSmallInt n
  else if n ≤ 127 then .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n])
  else .push (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00])

private theorem rt_fn82_pushNat {ops ip cs n r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 255)
    (hip : ip < ops.size) (hop : ops[ip]'hip = fn82PushNatOp n)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat n) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd := by
  unfold fn82PushNatOp at hop
  by_cases h16 : n ≤ 16
  · rw [ite_eq_left h16] at hop; exact rt_smallInt n hact hip hop hnext
  · rw [ite_eq_right h16] at hop
    by_cases h127 : n ≤ 127
    · rw [ite_eq_left h127] at hop
      have hmin : isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) = true := by
        have h : ∀ k : Fin 128, 17 ≤ k.1 → isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat k.1]) = true := by decide
        exact h ⟨n, by omega⟩ (show 17 ≤ n by omega)
      refine rt_push (.direct 1) _ hcfg hact hip hop hmin (by simp) ?_
      rw [fold_enc_u8 n (by omega) h127]; exact hnext
    · rw [ite_eq_right h127] at hop
      have hmin : isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat n, 0x00]) = true := rfl
      refine rt_push (.direct 2) _ hcfg hact hip hop hmin (by simp) ?_
      rw [fold_enc_u8_hi n (by omega) hn2]; exact hnext

private theorem fn82_quad_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (ip : Nat) (hip : ip + 8 ≤ 223)
    (c0 c1 c01 : EF3) (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (s1 s2 s0 : Nat) (hs1 : 1 ≤ s1 ∧ s1 ≤ 192) (hs2 : 1 ≤ s2 ∧ s2 ≤ 192) (hs0 : 1 ≤ s0 ∧ s0 ≤ 192)
    (ho0 : fn82Get? ip = some (fn82PushNatOp s1))
    (ho1 : fn82Get? (ip + 1) = some (fn82PushNatOp s2))
    (ho2 : fn82Get? (ip + 2) = some (fn82PushNatOp s0))
    (ho3 : fn82Get? (ip + 3) = some (.opSmallInt 6))
    (ho4 : fn82Get? (ip + 4) = some .opRoll)
    (ho5 : fn82Get? (ip + 5) = some (.push (.direct 1) (ByteArray.mk #[0x2e])))
    (ho6 : fn82Get? (ip + 6) = some .opInvoke)
    (ho7 : fn82Get? (ip + 7) = some .opToAltStack)
    (q : ByteArray) (hqSz : q.size = 32)
    (ha : FpCanon (readU64LE q 0)) (hb : FpCanon (readU64LE q 8))
    (hc : FpCanon (readU64LE q 16)) (hd : FpCanon (readU64LE q 24))
    (stk alt : List ByteArray) :
    RunsTo 105
      { ops := m2v2FnOps_82, ip, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: q :: stk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := ip + 8, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: stk,
        altStack := encodeScriptNum (quadStepSpec c0 c1 c01 s1 s2 s0 q) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk := fold_quad_lk htbl
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+97+(1+0))))))) = 105)
  apply rt_fn82_pushNat hcfg hact hs1.1 (by omega) (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho0)
  apply rt_fn82_pushNat hcfg hact hs2.1 (by omega) (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho1)
  apply rt_fn82_pushNat hcfg hact hs0.1 (by omega) (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho2)
  apply rt_smallInt 6 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho3)
  apply rt_roll hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho4) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho5) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn81_QUAD_STEP hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho6)
    hlk decode_m2v2FnBody_81 ⟨hcfg, rfl, rfl, rfl, c0, c1, c01, s1, s2, s0, q, stk,
      hc0, hc1, hc01, hs1.2, hs2.2, hs0.2, hqSz, ha, hb, hc, hd, rfl, rfl⟩
  apply rt_toAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by omega) ho7)
  rw [show ip + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ip + 8 by omega]
  exact runsTo_refl _

private theorem fn82_readU64LE_extract (leaf : ByteArray) (k m : Nat) (_hk : k < 16) (hm : m < 4)
    (_hsz : leaf.size = 512) :
    readU64LE (leaf.extract (32 * k) (32 * (k + 1))) (8 * m) = readU64LE leaf (8 * (4 * k + m)) := by
  unfold readU64LE
  have h := ba_extract_extract leaf (32 * k) (32 * (k + 1)) (8 * m) 8 (by omega) (by omega)
  rw [show 32 * k + 8 * m = 8 * (4 * k + m) by omega] at h
  rw [h]

private def fn82QStepOp (k r : Nat) : Opcode :=
  let (s1, s2, s0) := qshList.getD k (0, 0, 0)
  match r with
  | 0 => fn82PushNatOp s1
  | 1 => fn82PushNatOp s2
  | 2 => fn82PushNatOp s0
  | 3 => .opSmallInt 6
  | 4 => .opRoll
  | 5 => .push (.direct 1) (ByteArray.mk #[0x2e])
  | 6 => .opInvoke
  | _ => .opToAltStack

private theorem fn82_op_eq_of_enc (i : Nat) (b : Opcode)
    (hva : (match fn82Get? i with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true)
    (heq : (fn82Get? i).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode b).data.toList)
    (hvb : CashVM.WhirD13Bytes.validOpEncoding b = true) :
    fn82Get? i = some b := by
  cases hg : fn82Get? i with
  | none => rw [hg] at hva; simp at hva
  | some oa =>
    rw [hg] at hva heq
    have h1 : decodeBytecode (encodeOpcode oa) = some #[oa] :=
      CashVM.WhirD13Cert.decode_of_list_eq _ #[oa] (by simp) (by simp [hva])
    have h2 : decodeBytecode (encodeOpcode b) = some #[b] :=
      CashVM.WhirD13Cert.decode_of_list_eq _ #[b] (by simp) (by simp [hvb])
    have hba : encodeOpcode oa = encodeOpcode b := by
      apply ba_ext; exact Array.toList_inj.mp (Option.some.inj heq)
    rw [hba] at h1
    exact congrArg some (List.cons.inj (congrArg Array.toList (Option.some.inj (h1.symm.trans h2)))).1

private theorem fn82_quad_ops_match :
    ∀ k : Fin 16, ∀ r : Fin 8, fn82Get? (75 + 8 * k.1 + r.1) = some (fn82QStepOp k.1 r.1) := by
  have h0 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 0) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 0)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 0)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 0) = true := by decide
  have h1 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 1) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 1)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 1)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 1) = true := by decide
  have h2 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 2) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 2)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 2)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 2) = true := by decide
  have h3 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 3) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 3)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 3)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 3) = true := by decide
  have h4 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 4) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 4)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 4)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 4) = true := by decide
  have h5 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 5) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 5)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 5)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 5) = true := by decide
  have h6 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 6) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 6)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 6)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 6) = true := by decide
  have h7 : ∀ k : Fin 16,
      (match fn82Get? (75 + 8 * k.1 + 7) with | none => false | some op => CashVM.WhirD13Bytes.validOpEncoding op) = true ∧
      (fn82Get? (75 + 8 * k.1 + 7)).map (fun op => (encodeOpcode op).data.toList) = some (encodeOpcode (fn82QStepOp k.1 7)).data.toList ∧
      CashVM.WhirD13Bytes.validOpEncoding (fn82QStepOp k.1 7) = true := by decide
  intro k ⟨r, hr⟩
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fn82_op_eq_of_enc _ _ (h0 k).1 (h0 k).2.1 (h0 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h1 k).1 (h1 k).2.1 (h1 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h2 k).1 (h2 k).2.1 (h2 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h3 k).1 (h3 k).2.1 (h3 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h4 k).1 (h4 k).2.1 (h4 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h5 k).1 (h5 k).2.1 (h5 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h6 k).1 (h6 k).2.1 (h6 k).2.2
  · exact fn82_op_eq_of_enc _ _ (h7 k).1 (h7 k).2.1 (h7 k).2.2

private theorem fn82_quad_bounds : ∀ k : Fin 16,
    let (s1, s2, s0) := qshList.getD k.1 (0, 0, 0)
    (1 ≤ s1 ∧ s1 ≤ 192) ∧ (1 ≤ s2 ∧ s2 ≤ 192) ∧ (1 ≤ s0 ∧ s0 ≤ 192) := by decide

private def fn82QRem (leaf : ByteArray) : Nat → List ByteArray
  | 0 => []
  | n + 1 => leaf.extract (32 * n) (32 * (n + 1)) :: fn82QRem leaf n

private def fn82QRes (c0 c1 c01 : EF3) (leaf : ByteArray) : Nat → List ByteArray
  | 0 => []
  | k + 1 =>
    let t := qshList.getD k (0, 0, 0)
    encodeScriptNum (quadStepSpec c0 c1 c01 t.1 t.2.1 t.2.2 (leaf.extract (32 * (15 - k)) (32 * (16 - k)))) ::
      fn82QRes c0 c1 c01 leaf k

private theorem fn82_phaseC (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c01 : EF3) (hc0 : c0.canonical) (hc1 : c1.canonical) (hc01 : c01.canonical)
    (leaf : ByteArray) (hsz : leaf.size = 512) (hcanon : ∀ j < 64, FpCanon (readU64LE leaf (8 * j)))
    (stk alt : List ByteArray) :
    ∀ k, k ≤ 16 →
      RunsTo (105 * k)
        { ops := m2v2FnOps_82, ip := 75, codeSep := cs,
          stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                   (fn82QRem leaf 16 ++ stk),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_82, ip := 75 + 8 * k, codeSep := cs,
          stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) ::
                   (fn82QRem leaf (16 - k) ++ stk),
          altStack := fn82QRes c0 c1 c01 leaf k ++ alt,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro k; induction k with
  | zero => intro _; exact runsTo_refl _
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hqb := fn82_quad_bounds ⟨m, by omega⟩
    let t := qshList.getD m (0, 0, 0)
    have hsub : 16 - m = (15 - m) + 1 := by omega
    have hsub2 : 15 - m + 1 = 16 - m := by omega
    have hq := fn82_quad_step tx idx cfg hcfg fn htbl cs ctrl hact (75 + 8 * m) (by omega)
      c0 c1 c01 hc0 hc1 hc01 t.1 t.2.1 t.2.2 hqb.1 hqb.2.1 hqb.2.2
      (by simpa [fn82QStepOp, t] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨0, by decide⟩)
      (by simpa [fn82QStepOp, t, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨1, by decide⟩)
      (by simpa [fn82QStepOp, t, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨2, by decide⟩)
      (by simpa [fn82QStepOp, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨3, by decide⟩)
      (by simpa [fn82QStepOp, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨4, by decide⟩)
      (by simpa [fn82QStepOp, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨5, by decide⟩)
      (by simpa [fn82QStepOp, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨6, by decide⟩)
      (by simpa [fn82QStepOp, Nat.add_assoc] using fn82_quad_ops_match ⟨m, by omega⟩ ⟨7, by decide⟩)
      (leaf.extract (32 * (15 - m)) (32 * (16 - m)))
      (by rw [ba_size_extract _ _ _ (by omega)]; omega)
      (by rw [show 16 - m = (15 - m) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - m) 0 (by omega) (by decide) hsz; rw [show 8 * 0 = 0 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - m = (15 - m) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - m) 1 (by omega) (by decide) hsz; rw [show 8 * 1 = 8 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - m = (15 - m) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - m) 2 (by omega) (by decide) hsz; rw [show 8 * 2 = 16 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - m = (15 - m) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - m) 3 (by omega) (by decide) hsz; rw [show 8 * 3 = 24 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (fn82QRem leaf (15 - m) ++ stk) (fn82QRes c0 c1 c01 leaf m ++ alt)
    rw [show 75 + 8 * m + 8 = 75 + 8 * (m + 1) by omega] at hq
    have hstkEq : fn82QRem leaf (16 - m) ++ stk =
        leaf.extract (32 * (15 - m)) (32 * (16 - m)) :: (fn82QRem leaf (15 - m) ++ stk) := by
      rw [hsub]; simp only [fn82QRem, List.cons_append, hsub2]
    rw [hstkEq] at hprev
    have hfin := runsTo_trans hprev hq
    rw [show 15 - m = 16 - (m + 1) by omega] at hfin
    have haltEq :
        encodeScriptNum (quadStepSpec c0 c1 c01 t.1 t.2.1 t.2.2 (leaf.extract (32 * (16 - (m + 1))) (32 * (16 - m)))) ::
          (fn82QRes c0 c1 c01 leaf m ++ alt) =
        fn82QRes c0 c1 c01 leaf (m + 1) ++ alt := by
      change encodeScriptNum (quadStepSpec c0 c1 c01 t.1 t.2.1 t.2.2 (leaf.extract (32 * (16 - (m + 1))) (32 * (16 - m)))) ::
        (fn82QRes c0 c1 c01 leaf m ++ alt) =
        encodeScriptNum (quadStepSpec c0 c1 c01 t.1 t.2.1 t.2.2 (leaf.extract (32 * (15 - m)) (32 * (16 - m)))) ::
        (fn82QRes c0 c1 c01 leaf m ++ alt)
      rw [show 16 - (m + 1) = 15 - m by omega]
    rw [haltEq] at hfin
    have hcostEq : 105 * m + 105 = 105 * (m + 1) := by omega
    exact rt_cast_cost hcostEq hfin

/-- **Certified `m2v2FnOps_82` (`id = 0x2f`, `FOLD_T0_BASE_K6`, 223 ops, cost `2779`):**
    Complete 6-level 64-element base-field WHIR leaf fold matching
    `(WhirD13V2Spec.foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1` (with exact output limb bound
    `109·P² < 2^135` and `EF3` equivalence from `WhirD13V2CertFold`). -/
theorem cert_m2v2_fn82_FOLD_T0_BASE_K6 :
    FnSpec m2v2FnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 2779 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) (rest : List ByteArray),
        a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        leaf.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE leaf (8 * j))) ∧ FpCanon ybi ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                       encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
        sin = encodeScriptNum ybi :: leaf :: hoisted ∧
        sout = encodeScriptNum (foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi).1 :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a0, a1, a2, a3, a4, a5, leaf, ybi, rest,
     ha0, ha1, ha2, ha3, ha4, ha5, hsz, hcanon, hybi, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let ybi1 := (ybi * ybi) % P; let ybi2 := (ybi1 * ybi1) % P
  let ybi3 := (ybi2 * ybi2) % P; let ybi4 := (ybi3 * ybi3) % P
  let ybi5 := (ybi4 * ybi4) % P
  let c0 := EF3.scale a0 ybi; let c1 := EF3.scale a1 ybi1; let c01 := EF3.mul c0 c1
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hsc : ∀ (a : EF3) (s : Int), (EF3.scale a s).canonical := fun a s =>
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hc0C : c0.canonical := hsc _ _
  have hc1C : c1.canonical := hsc _ _
  have hc01C : c01.canonical := EF3.mul_canonical _ _
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                 encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
  have hA := fn82_phaseA tx idx cfg hcfg fnOut htbl cs ctrl hact a0 a1 a2 a3 a4 a5 ha0 ha1 ybi hybi leaf rest altOut
  have hB := fn82_phaseB tx idx cfg hcfg fnOut cs ctrl hact leaf hsz
    (encodeScriptNum (pack17 c0)) (encodeScriptNum (pack17 c1)) (encodeScriptNum (pack17 c01))
    hoisted (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut)
  have hC := fn82_phaseC tx idx cfg hcfg fnOut htbl cs ctrl hact c0 c1 c01 hc0C hc1C hc01C leaf hsz hcanon
    hoisted (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut)
    16 (Nat.le_refl 16)
  have hlk0 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_0
  have hws : ∀ k < 16,
      let (s1, s2, s0) := qshList.getD k (0, 0, 0)
      PackedBound (4 * PNat ^ 2) (quadStepSpec c0 c1 c01 s1 s2 s0 (leaf.extract (32 * (15 - k)) (32 * (16 - k)))) := by
    intro k hk
    exact quadStepSpec_packedBound c0 c1 c01 _ _ _ _ hc0C hc1C hc01C
      (by rw [show 16 - k = (15 - k) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - k) 0 (by omega) (by decide) hsz; rw [show 8 * 0 = 0 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - k = (15 - k) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - k) 1 (by omega) (by decide) hsz; rw [show 8 * 1 = 8 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - k = (15 - k) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - k) 2 (by omega) (by decide) hsz; rw [show 8 * 2 = 16 from rfl] at h; rw [h]; exact hcanon _ (by omega))
      (by rw [show 16 - k = (15 - k) + 1 by omega]; have h := fn82_readU64LE_extract leaf (15 - k) 3 (by omega) (by decide) hsz; rw [show 8 * 3 = 24 from rfl] at h; rw [h]; exact hcanon _ (by omega))
  let qList : List Int :=
    (List.range 16).map (fun k =>
      let (s1, s2, s0) := qshList.getD k (0, 0, 0)
      quadStepSpec c0 c1 c01 s1 s2 s0 (leaf.extract (32 * (15 - k)) (32 * (16 - k))))
  have hqListEq : qList = (qshList.zip (leafQuadsRev leaf)).map (fun ((s1, s2, s0), q) => quadStepSpec c0 c1 c01 s1 s2 s0 q) := by
    dsimp only [qList, leafQuadsRev, qshList]
    rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
    rfl
  have hPost : RunsTo 920
      { ops := m2v2FnOps_82, ip := 203, codeSep := cs,
        stack := encodeScriptNum (pack17 c01) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: hoisted,
        altStack := fn82QRes c0 c1 c01 leaf 16 ++
          (encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut),
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_82, ip := 223, codeSep := cs,
        stack := encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 qList) :: hoisted,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    dsimp only [fn82QRes, qList, List.cons_append, List.nil_append]
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+900+0))))))))))))))))))) = 920)
    apply rt_2drop hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_drop hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn0_T0_FOLD4 hact (by rw [m2v2FnOps_82_size]; omega) (fn82_op_of_get (by decide) rfl)
      hlk0 decode_m2v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, a2, a3, a4, a5, ybi2, ybi3, ybi4, ybi5, qList,
       encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest,
       ha2, ha3, ha4, ha5, hy _, hy _, hy _, hy _, by simp [qList],
       fun w hw => by
         simp only [qList, List.mem_map, List.mem_range] at hw
         rcases hw with ⟨k, hk, rfl⟩; exact hws k hk,
       rfl, by
         dsimp only [qList]
         rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
         rfl,
       rfl⟩
    exact runsTo_refl _
  rw [m2v2FnOps_82_size]
  have hAll := runsTo_trans hA (runsTo_trans hB (runsTo_trans hC hPost))
  dsimp only [foldT0BaseK6Spec]
  rw [← hqListEq]
  exact rt_cast_cost (by omega) hAll

/-! ## Section 4: `fn83` (`FOLD_EXT_K4`, `id = 0x30`, 35 ops, cost `1520`) -/

/-- Pure 4-level 16-element extension-field WHIR leaf fold specification for `FOLD_EXT_K4` (`fn83`):
    decodes `16` canonical 24B `EF3` elements from `leaf` (384B), packs them into `pack17`,
    folds with `t0Fold4Spec` using `(a2, a3, a4, a5)` and `(ybi, ybi^2, ybi^4, ybi^8)`, and
    returns `(foldedPk, ybi^16 mod P)`. -/
def foldExtK4Spec (a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) : Int × Int :=
  let y2 := (ybi * ybi) % P
  let y4 := (y2 * y2) % P
  let y8 := (y4 * y4) % P
  let y16 := (y8 * y8) % P
  let ws := (m2v2DecodeEF3Slice leaf 0 16).reverse.map pack17
  (t0Fold4Spec a2 a3 a4 a5 ybi y2 y4 y8 ws, y16)

private theorem fn83_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  fold_enc_u8 96 (by decide) (by decide)

private theorem fn83_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rem : ByteArray) (hrem : 96 ≤ rem.size) (hremHi : rem.size ≤ 384)
    (hC0 : (decodeEF3_24 (rem.extract 0 24)).canonical)
    (hC1 : (decodeEF3_24 (rem.extract 24 48)).canonical)
    (hC2 : (decodeEF3_24 (rem.extract 48 72)).canonical)
    (hC3 : (decodeEF3_24 (rem.extract 72 96)).canonical)
    (stk alt : List ByteArray) :
    RunsTo 146
      { ops := m2v2FnOps_83, ip := 4, codeSep := cs, stack := rem :: stk,
        altStack := alt, controlStack := .loop 3 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_83, ip := 30, codeSep := cs,
        stack := encodeBool (rem.size - 96 == 0) :: rem.extract 96 rem.size ::
                 encodeScriptNum (pack17 (decodeEF3_24 (rem.extract 72 96))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (rem.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (rem.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (rem.extract 0 24))) :: stk,
        altStack := alt, controlStack := .loop 3 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk4 : fnLookup fn (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
  have h96sz : (rem.extract 0 96).size = 96 := by rw [ba_size_extract _ 0 96 (by omega)]; omega
  have h72sz : ((rem.extract 0 96).extract 24 96).size = 72 := by rw [ba_size_extract _ 24 96 (by omega)]; omega
  have h48sz : (((rem.extract 0 96).extract 24 96).extract 24 72).size = 48 := by rw [ba_size_extract _ 24 72 (by omega)]; omega
  have he0 : (rem.extract 0 96).extract 0 24 = rem.extract 0 24 := by
    have := ba_extract_extract rem 0 96 0 24 (by omega) (by omega); simpa using this
  have htail1 : (rem.extract 0 96).extract 24 (rem.extract 0 96).size = rem.extract 24 96 := by
    rw [h96sz]; have := ba_extract_extract rem 0 96 24 72 (by omega) (by omega); simpa using this
  have he1 : (rem.extract 24 96).extract 0 24 = rem.extract 24 48 := by
    have := ba_extract_extract rem 24 96 0 24 (by omega) (by omega); simpa using this
  have htail2 : (rem.extract 24 96).extract 24 (rem.extract 24 96).size = rem.extract 48 96 := by
    have hsz72 : (rem.extract 24 96).size = 72 := by rw [ba_size_extract _ 24 96 (by omega)]; omega
    rw [hsz72]; have := ba_extract_extract rem 24 96 24 48 (by omega) (by omega); simpa using this
  have he2 : (rem.extract 48 96).extract 0 24 = rem.extract 48 72 := by
    have := ba_extract_extract rem 48 96 0 24 (by omega) (by omega); simpa using this
  have he3 : (rem.extract 48 96).extract 24 (rem.extract 48 96).size = rem.extract 72 96 := by
    have hsz48 : (rem.extract 48 96).size = 48 := by rw [ba_size_extract _ 48 96 (by omega)]; omega
    rw [hsz48]; have := ba_extract_extract rem 48 96 24 24 (by omega) (by omega); simpa using this
  have hremTailSz : (rem.extract 96 rem.size).size = rem.size - 96 := by
    rw [ba_size_extract _ 96 _ (by omega)]; omega
  have hnotBool : encodeScriptNum (if (Int.ofNat (rem.size - 96) == 0) = true then 1 else 0) =
      encodeBool (rem.size - 96 == 0) := by
    cases h : rem.size - 96 with
    | zero =>
      change encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01]
      exact encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl
    | succ m =>
      have h1 : (Int.ofNat (m + 1) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact Nat.succ_ne_zero m (Int.ofNat.inj heq)
      have h2 : ((m + 1) == 0) = false := by
        rw [beq_eq_false_iff_ne]; exact Nat.succ_ne_zero m
      rw [h1, h2]; rfl
  have hactL : executionIsActive (.loop 3 false :: ctrl) = true := by simp [executionIsActive, hact]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+(1+(1+(1+30+
    (1+(1+(1+30+(1+(1+(1+0))))))))))))))))))))))))) = 146)
  apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hactL (by decide) rfl (by decide) (by decide)
  rw [fn83_enc_96]
  apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 96 (by decide)) (by omega)
  apply rt_toAlt hactL (by decide) rfl
  -- e0
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
  rw [he0, htail1]
  apply rt_swap hactL (by decide) rfl
  apply rt_smallInt 4 hactL (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, rem.extract 0 24, _, by rw [ba_size_extract _ 0 24 (by omega)]; omega, hC0, rfl, rfl⟩
  apply rt_swap hactL (by decide) rfl
  -- e1
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [ba_size_extract _ 24 96 (by omega)]; omega)
  rw [he1, htail2]
  apply rt_swap hactL (by decide) rfl
  apply rt_smallInt 4 hactL (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, rem.extract 24 48, _, by rw [ba_size_extract _ 24 48 (by omega)]; omega, hC1, rfl, rfl⟩
  apply rt_swap hactL (by decide) rfl
  -- e2
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hactL (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hactL (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [ba_size_extract _ 48 96 (by omega)]; omega)
  rw [he2, he3]
  apply rt_swap hactL (by decide) rfl
  apply rt_smallInt 4 hactL (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, rem.extract 48 72, _, by rw [ba_size_extract _ 48 72 (by omega)]; omega, hC2, rfl, rfl⟩
  apply rt_swap hactL (by decide) rfl
  -- e3
  apply rt_smallInt 4 hactL (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, rem.extract 72 96, _, by rw [ba_size_extract _ 72 96 (by omega)]; omega, hC3, rfl, rfl⟩
  -- loop check
  apply rt_fromAlt hactL (by decide) rfl
  apply rt_size hactL (by decide) rfl
  rw [show (rem.extract 96 rem.size).data.size = rem.size - 96 from hremTailSz]
  apply rt_not hcfg hactL (by decide) rfl (fitsNum_of_natAbs_lt (Int.ofNat (rem.size - 96)) 8 (by decide) (by change rem.size - 96 < 256 ^ 8; omega))
  rw [hnotBool]
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_83` (`id = 0x30`, `FOLD_EXT_K4`, 35 ops, cost `1520`):**
    Complete 4-level 16-element extension-field WHIR leaf fold (`384 B → 16 × UNP_EF_PK17 → T0_FOLD4`)
    plus free `u = ybi^16 mod P`, matching `foldExtK4Spec`. -/
theorem cert_m2v2_fn83_FOLD_EXT_K4 :
    FnSpec m2v2FnOps_83 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 1520 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) (rest : List ByteArray),
        a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        leaf.size = 384 ∧ (∀ j < 16, (decodeEF3_24 (leaf.extract (24 * j) (24 * (j + 1)))).canonical) ∧
        FpCanon ybi ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        let (finalPk, u) := foldExtK4Spec a2 a3 a4 a5 leaf ybi
        sin = encodeScriptNum ybi :: leaf :: hoisted ∧
        sout = encodeScriptNum u :: encodeScriptNum finalPk :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a2, a3, a4, a5, leaf, ybi, rest,
     ha2, ha3, ha4, ha5, hsz, hCan, hybi, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let y2 := (ybi * ybi) % P; let y4 := (y2 * y2) % P
  let y8 := (y4 * y4) % P; let y16 := (y8 * y8) % P
  have hy : ∀ x : Int, FpCanon ((x * x) % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                 encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                 encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                 encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
  let altY := encodeScriptNum ybi :: encodeScriptNum y2 :: encodeScriptNum y4 ::
              encodeScriptNum y8 :: encodeScriptNum y16 :: altOut
  have hlk25 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_25
  have hlk0 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_0
  have hPre : RunsTo 28
      { ops := m2v2FnOps_83, ip := 0, codeSep := cs, stack := encodeScriptNum ybi :: leaf :: hoisted,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_83, ip := 4, codeSep := cs, stack := leaf :: hoisted,
        altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+24+(1+(1+0))) = 28)
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn25_SQ4_TOALT hact (by decide) rfl hlk25 decode_m2v2FnBody_25
      ⟨hcfg, rfl, rfl, ybi, leaf :: hoisted, hybi, rfl, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; decide) (by dsimp only; rfl)
  have hseg : ∀ (off a b lo hi : Nat), a + 24 = b → off + a = lo → off + b = hi → hi ≤ 384 →
      (leaf.extract off leaf.size).extract a b = leaf.extract lo hi := fun off a b lo hi h1 h2 h3 h4 => by
    subst h1; subst h2; subst h3
    have := ba_extract_extract leaf off leaf.size a 24 (by omega) (by omega)
    simpa [Nat.add_assoc] using this
  have htail : ∀ (off nxt : Nat), off + 96 = nxt → nxt ≤ 384 →
      (leaf.extract off leaf.size).extract 96 (leaf.extract off leaf.size).size = leaf.extract nxt leaf.size := fun off nxt h1 h2 => by
    subst h1
    have hsz1 : (leaf.extract off leaf.size).size = 384 - off := by rw [ba_size_extract _ off _ (by omega)]; omega
    rw [hsz1]
    have := ba_extract_extract leaf off leaf.size 96 (384 - off - 96) (by omega) (by omega)
    rw [show off + 96 + (384 - off - 96) = leaf.size by omega, show 96 + (384 - off - 96) = 384 - off by omega] at this
    exact this
  have hI0 := fn83_iter tx idx cfg hcfg fnOut htbl cs ctrl hact leaf (by omega) (by omega)
    (hCan 0 (by decide)) (hCan 1 (by decide)) (hCan 2 (by decide)) (hCan 3 (by decide)) hoisted altY
  rw [show (leaf.size - 96 == 0) = false by rw [hsz]; decide] at hI0
  have hU0 := runsTo_until_continue
    { ops := m2v2FnOps_83, ip := 30, codeSep := cs,
      stack := encodeBool false :: leaf.extract 96 leaf.size ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
      altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    3 ctrl (encodeBool false) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
  have hI1 := fn83_iter tx idx cfg hcfg fnOut htbl cs ctrl hact (leaf.extract 96 leaf.size)
    (by rw [ba_size_extract _ 96 _ (by omega)]; omega) (by rw [ba_size_extract _ 96 _ (by omega)]; omega)
    (by rw [hseg 96 0 24 96 120 rfl rfl rfl (by omega)]; exact hCan 4 (by decide))
    (by rw [hseg 96 24 48 120 144 rfl rfl rfl (by omega)]; exact hCan 5 (by decide))
    (by rw [hseg 96 48 72 144 168 rfl rfl rfl (by omega)]; exact hCan 6 (by decide))
    (by rw [hseg 96 72 96 168 192 rfl rfl rfl (by omega)]; exact hCan 7 (by decide))
    (encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted) altY
  rw [hseg 96 0 24 96 120 rfl rfl rfl (by omega), hseg 96 24 48 120 144 rfl rfl rfl (by omega),
      hseg 96 48 72 144 168 rfl rfl rfl (by omega), hseg 96 72 96 168 192 rfl rfl rfl (by omega),
      htail 96 192 rfl (by omega),
      show ((leaf.extract 96 leaf.size).size - 96 == 0) = false by
        rw [ba_size_extract _ 96 _ (by omega), hsz]; decide] at hI1
  have hU1 := runsTo_until_continue
    { ops := m2v2FnOps_83, ip := 30, codeSep := cs,
      stack := encodeBool false :: leaf.extract 192 leaf.size ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
      altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    3 ctrl (encodeBool false) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
  have hI2 := fn83_iter tx idx cfg hcfg fnOut htbl cs ctrl hact (leaf.extract 192 leaf.size)
    (by rw [ba_size_extract _ 192 _ (by omega)]; omega) (by rw [ba_size_extract _ 192 _ (by omega)]; omega)
    (by rw [hseg 192 0 24 192 216 rfl rfl rfl (by omega)]; exact hCan 8 (by decide))
    (by rw [hseg 192 24 48 216 240 rfl rfl rfl (by omega)]; exact hCan 9 (by decide))
    (by rw [hseg 192 48 72 240 264 rfl rfl rfl (by omega)]; exact hCan 10 (by decide))
    (by rw [hseg 192 72 96 264 288 rfl rfl rfl (by omega)]; exact hCan 11 (by decide))
    (encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted) altY
  rw [hseg 192 0 24 192 216 rfl rfl rfl (by omega), hseg 192 24 48 216 240 rfl rfl rfl (by omega),
      hseg 192 48 72 240 264 rfl rfl rfl (by omega), hseg 192 72 96 264 288 rfl rfl rfl (by omega),
      htail 192 288 rfl (by omega),
      show ((leaf.extract 192 leaf.size).size - 96 == 0) = false by
        rw [ba_size_extract _ 192 _ (by omega), hsz]; decide] at hI2
  have hU2 := runsTo_until_continue
    { ops := m2v2FnOps_83, ip := 30, codeSep := cs,
      stack := encodeBool false :: leaf.extract 288 leaf.size ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 264 288))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 240 264))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 216 240))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 192 216))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
      altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    3 ctrl (encodeBool false) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
  have hI3 := fn83_iter tx idx cfg hcfg fnOut htbl cs ctrl hact (leaf.extract 288 leaf.size)
    (by rw [ba_size_extract _ 288 _ (by omega)]; omega) (by rw [ba_size_extract _ 288 _ (by omega)]; omega)
    (by rw [hseg 288 0 24 288 312 rfl rfl rfl (by omega)]; exact hCan 12 (by decide))
    (by rw [hseg 288 24 48 312 336 rfl rfl rfl (by omega)]; exact hCan 13 (by decide))
    (by rw [hseg 288 48 72 336 360 rfl rfl rfl (by omega)]; exact hCan 14 (by decide))
    (by rw [hseg 288 72 96 360 384 rfl rfl rfl (by omega)]; exact hCan 15 (by decide))
    (encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 264 288))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 240 264))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 216 240))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 192 216))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
     encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted) altY
  rw [hseg 288 0 24 288 312 rfl rfl rfl (by omega), hseg 288 24 48 312 336 rfl rfl rfl (by omega),
      hseg 288 48 72 336 360 rfl rfl rfl (by omega), hseg 288 72 96 360 384 rfl rfl rfl (by omega),
      htail 288 384 rfl (by omega),
      show ((leaf.extract 288 leaf.size).size - 96 == 0) = true by
        rw [ba_size_extract _ 288 _ (by omega), hsz]; decide] at hI3
  have hU3 := runsTo_until_exit
    { ops := m2v2FnOps_83, ip := 30, codeSep := cs,
      stack := encodeBool true :: leaf.extract 384 leaf.size ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 360 384))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 336 360))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 312 336))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 288 312))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 264 288))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 240 264))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 216 240))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 192 216))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
      altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    3 ctrl (encodeBool true) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
  let ws := (m2v2DecodeEF3Slice leaf 0 16).reverse.map pack17
  have hwsLen : ws.length = 16 := by simp [ws, m2v2DecodeEF3Slice]
  have hwsPB : ∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w := by
    intro w hw
    simp only [ws, m2v2DecodeEF3Slice, List.mem_map, List.mem_reverse, List.mem_range] at hw
    rcases hw with ⟨e, ⟨i, hi, rfl⟩, rfl⟩
    have h1 : PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
    exact packedBound_mono h1 (pack17_packedBound _ (by simpa [Nat.zero_add, Nat.mul_add] using hCan i hi))
  have hwsMap : ws.map encodeScriptNum =
      [encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 360 384))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 336 360))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 312 336))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 288 312))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 264 288))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 240 264))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 216 240))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 192 216))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))),
       encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24)))] := by
    unfold ws m2v2DecodeEF3Slice
    rw [show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hPost : RunsTo 904
      { ops := m2v2FnOps_83, ip := 31, codeSep := cs,
        stack := leaf.extract 384 leaf.size :: (ws.map encodeScriptNum ++ hoisted),
        altStack := altY, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_83, ip := 35, codeSep := cs,
        stack := encodeScriptNum y16 :: encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi y2 y4 y8 ws) :: hoisted,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+900+(1+0))) = 904)
    apply rt_drop hact (by decide) rfl
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn0_T0_FOLD4 hact (by decide) rfl hlk0 decode_m2v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, a2, a3, a4, a5, ybi, y2, y4, y8, ws, rest,
       ha2, ha3, ha4, ha5, hybi, hy _, hy _, hy _, hwsLen, hwsPB, rfl, rfl, rfl⟩
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_refl _
  rw [hwsMap] at hPost; simp only [List.cons_append, List.nil_append] at hPost
  rw [m2v2FnOps_83_size]
  have h01 : RunsTo 322
      { ops := m2v2FnOps_83, ip := 0, codeSep := cs, stack := encodeScriptNum ybi :: leaf :: hoisted,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_83, ip := 4, codeSep := cs,
        stack := leaf.extract 192 leaf.size ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
        altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h1 := runsTo_trans hI1 hU1
    have h2 := runsTo_trans hU0 h1
    have h3 := runsTo_trans hI0 h2
    exact rt_cast_cost (by omega) (runsTo_trans hPre h3)
  have h23 : RunsTo 1198
      { ops := m2v2FnOps_83, ip := 4, codeSep := cs,
        stack := leaf.extract 192 leaf.size ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 168 192))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 144 168))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 120 144))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 96 120))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 72 96))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (leaf.extract 0 24))) :: hoisted,
        altStack := altY, controlStack := .loop 3 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_83, ip := 35, codeSep := cs,
        stack := encodeScriptNum y16 :: encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi y2 y4 y8 ws) :: hoisted,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hU3P := runsTo_trans hU3 hPost
    have hI3P := runsTo_trans hI3 hU3P
    have hU2P := runsTo_trans hU2 hI3P
    exact rt_cast_cost (by omega) (runsTo_trans hI2 hU2P)
  exact rt_cast_cost (by omega) (runsTo_trans h01 h23)

end CashVM.WhirM2Blake3V2Cert
