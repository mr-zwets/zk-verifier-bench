import CashVM.WhirM2Blake3V2CertBlob3Part1

/-!
# CashVM.WhirM2Blake3V2CertBlob3Macros

100% separate-specification CashVM certification of the **9 layer-composition macros**
of **`blob3.hex`** (`1,096 B`, Libra §4.3 ZK-GKR4), built directly on top of the 10
foundational primitives & loops certified in `WhirM2Blake3V2CertBlob3Part1.lean`:

1. `cert_m2v2_b3Fn3_LAYER_U` (`id = 0x3e`, 21 ops, cost `131`): observe & unpack layer mask `u_k`, accumulate `etaPow * u_k`, advance `etaPow *= eta`
2. `cert_m2v2_b3Fn9_LAYER_CHECK_SQZ` (`id = 0x43`, 36 ops, cost `142 + 47*(k0+k1+k2+3)`): verify `canon(t + vg) = finClaim`, observe `bnd`, accumulate `etaPow * vg`, squeeze `(s0, s1, mu')`
3. `cert_m2v2_b3Fn1_LAYER_VERIFY` (`id = 0x3f`, 18 ops, cost `210 + 101*n + 47*(k0+k1+k2+3)`): compute `t = eq51(rCur, rSc) * (pComb + muCur * qComb)` and invoke `b3Fn9`
4. `cert_m2v2_b3Fn8_LAYER_ACCUM` (`id = 0x44`, 24 ops, cost `234 + 101*n + 47*(k0+k1+k2+3)`): run `b3Fn1` and append `rSc`, `s0 || s1`, and prepare `mu'` for accumulator buffers
5. `cert_m2v2_b3Fn7_LAYER_NEXT_SHAT` (`id = 0x45`, 36 ops, cost `424`): evaluate bilinear `DOT4_PQ` + `FMA` for `sHat'`, build `rNext = s0 || s1 || rSc`
6. `cert_m2v2_b3Fn6_LAYER_NEXT_U` (`id = 0x46`, 17 ops, cost `595`): run `b3Fn7`, split & process `u_{k+1}` via `b3Fn3`, compute next claim `sHat' + u_{k+1}`
7. `cert_m2v2_b3Fn4_LAYER_TRANSITION` (`id = 0x40`, 24 ops, cost `1801 + 101*n + 47*(k0+k1+k2+k9+4)`): full layer-k → layer-(k+1) transition (`b3Fn8` + `b3Fn6` + `b3Fn17` deg-9 round)
8. `cert_m2v2_b3Fn5_LAYER_DEG5_BND` (`id = 0x10`, 28 ops, cost `703 + cTot`): run deg-5 rounds (`b3Fn18`), assemble `rSc`, unpack 9-element boundary (`b3Fn13`), 4-way combine (`b3Fn11`)
9. `cert_m2v2_b3Fn2_LAYER_FULL` (`id = 0x0d`, 5 ops, cost `2509 + cTot + 101*n + 47*(k0+k1+k2+k9+4)`): complete middle-layer step (`b3Fn5` + `b3Fn4`)

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

set_option maxRecDepth 4000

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

/-! ## Section 1: Small Push Encoding Helpers -/

theorem b3_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b3_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem b3_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem b3_obs_size (st msg : ByteArray) : (obsSpec st msg).size = 32 := sha256_size _

private theorem b3_pack17_pb1 (e : EF3) (he : e.canonical) : PackedBound (1 * PNat) (pack17 e) := by
  simpa using pack17_packedBound e he

private theorem b3_add_pack17_canon (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    FitsNum (pack17 a + pack17 b) ∧
    PackedBound (128 * 256 ^ 16) (pack17 a + pack17 b) ∧
    unpack17 (pack17 a + pack17 b) = EF3.add a b := by
  have hB := sc_packedBound_add (pack17_packedBound a ha) (pack17_packedBound b hb)
  have hL : PNat + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  refine ⟨packedBound_fitsNum hL hB, sc_packedBound_mono hL hB, ?_⟩
  rw [m2v2_unpack17_add (pack17_packedBound a ha) (pack17_packedBound b hb) (by unfold PNat; decide),
      sc_unpack17_pack17 ha, sc_unpack17_pack17 hb]

private theorem b3_mulUnred_add_canon (a b c : EF3) (ha : a.canonical) (hb : b.canonical) (hc : c.canonical) :
    let u := m2v2MulUnredPk (pack17 a) (pack17 b)
    FitsNum u ∧ FitsNum (u + pack17 c) ∧
    PackedBound (128 * 256 ^ 16) (u + pack17 c) ∧
    unpack17 (u + pack17 c) = EF3.add (EF3.mul a b) c ∧
    FitsNum (pack17 c + u) ∧
    PackedBound (128 * 256 ^ 16) (pack17 c + u) ∧
    unpack17 (pack17 c + u) = EF3.add c (EF3.mul a b) := by
  have ⟨hUB, hUU'⟩ := b3_mulUnredPk_props (pack17 a) (pack17 b) 1 1 (by decide) (by decide) (by decide)
    (b3_pack17_pb1 a ha) (b3_pack17_pb1 b hb)
  have hUU : unpack17 (m2v2MulUnredPk (pack17 a) (pack17 b)) = EF3.mul a b := by
    rw [hUU', sc_unpack17_pack17 ha, sc_unpack17_pack17 hb]
  have hL1 : 15 * (1 * 1) * PNat ^ 2 + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hL2 : PNat + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hS1 := sc_packedBound_add hUB (pack17_packedBound c hc)
  have hS2 := sc_packedBound_add (pack17_packedBound c hc) hUB
  refine ⟨packedBound_fitsNum (by unfold PNat; decide) hUB,
    packedBound_fitsNum hL1 hS1, sc_packedBound_mono hL1 hS1,
    by rw [m2v2_unpack17_add hUB (pack17_packedBound c hc) (by unfold PNat; decide), hUU, sc_unpack17_pack17 hc],
    packedBound_fitsNum hL2 hS2, sc_packedBound_mono hL2 hS2,
    by rw [m2v2_unpack17_add (pack17_packedBound c hc) hUB (by unfold PNat; decide), hUU, sc_unpack17_pack17 hc]⟩

/-! ## Section 2: `b3Fn3` (`0x3e`, 21 ops) & `b3Fn9` (`0x43`, 36 ops) -/

/-- **Certified `m2v2B3FnOps_3` (`id = 0x3e`, `LAYER_U`, 21 ops, exact cost `131`):**
    Rolls `st` from depth `k`, observes `u24` (`24 B`), unpacks `u = decodeEF3_24 u24`,
    accumulates `gkrAcc' = gkrAcc + u * etaPow`, and advances `etaPow' = etaPow * eta`. -/
theorem cert_m2v2_b3Fn3_LAYER_U :
    FnSpec m2v2B3FnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 131 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (st proofRem u24 m0 m1 m2 m3 m4 m5 : ByteArray)
        (etaPow gkrAcc eta : EF3) (inTail rest : List ByteArray),
        k ≤ 16 ∧ st.size = 32 ∧ u24.size = 24 ∧
        (decodeEF3_24 u24).canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ eta.canonical ∧
        removeAt k inTail = some (st, proofRem :: u24 :: m0 :: m1 :: m2 :: m3 :: m4 :: m5 ::
          encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
          encodeScriptNum (pack17 eta) :: rest) ∧
        sin = encodeScriptNum (Int.ofNat k) :: inTail ∧
        let u := decodeEF3_24 u24
        sout = encodeScriptNum (pack17 (EF3.mul etaPow eta)) ::
               encodeScriptNum (pack17 (EF3.add gkrAcc (EF3.mul u etaPow))) ::
               encodeScriptNum (pack17 u) ::
               obsSpec st u24 :: proofRem :: m0 :: m1 :: m2 :: m3 :: m4 :: m5 ::
               encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, k, st, proofRem, u24, m0, m1, m2, m3, m4, m5,
    etaPow, gkrAcc, eta, inTail, rest, hk, hstSz, hu24Sz, huC, hepC, haccC, hetaC, hrem, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk9 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_55
  have hlk4 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_50
  have hlk0 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_46
  have hlk11 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_0
  apply rt_cast_cost (by decide : 1+(1+(1+(1+((1+6)+(1+(1+((1+30)+(1+(1+(1+(1+(1+(1+((1+40)+(1+(1+(1+(1+(1+((1+34)+0)))))))))))))))))))) = 131)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k (by omega)) hrem
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  rw [m2v2_enc_small 9 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn55_OBS hact (by decide) rfl hlk9 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, u24, st, _, by omega, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  rw [m2v2_enc_small 4 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, u24, _, hu24Sz, huC, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  have h11 := m2v2_enc_small 11 (by decide) (by decide)
  rw [show encodeScriptNum (Int.ofNat 11) :: encodeScriptNum (Int.ofNat 11) ::
      encodeScriptNum (pack17 (decodeEF3_24 u24)) :: encodeScriptNum (pack17 gkrAcc) ::
      encodeScriptNum (pack17 (decodeEF3_24 u24)) :: obsSpec st u24 :: proofRem ::
      m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: encodeScriptNum (pack17 etaPow) ::
      encodeScriptNum (pack17 eta) :: rest =
      ByteArray.mk #[UInt8.ofNat 11] :: encodeScriptNum (Int.ofNat 11) ::
      encodeScriptNum (pack17 (decodeEF3_24 u24)) :: encodeScriptNum (pack17 gkrAcc) ::
      encodeScriptNum (pack17 (decodeEF3_24 u24)) :: obsSpec st u24 :: proofRem ::
      m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: encodeScriptNum (pack17 etaPow) ::
      encodeScriptNum (pack17 eta) :: rest from congrArg (· :: _) h11]
  apply rt_invoke cert_m2v2_b3Fn0_FMA_PICK hact (by decide) rfl hlk11 decode_m2v2B3FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, 11, decodeEF3_24 u24, gkrAcc, etaPow, _, fitsNum_small 11 (by decide), huC, haccC, hepC, rfl, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 11 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 etaPow, pack17 eta, _, by decide, by decide, by decide,
     b3_pack17_pb1 etaPow hepC, b3_pack17_pb1 eta hetaC, rfl,
     by rw [sc_unpack17_pack17 hepC, sc_unpack17_pack17 hetaC]⟩
  exact runsTo_refl _

private theorem b3m_cost_1 (k0 k1 k2 : Nat) :
    1+(1+(1+(1+((1+23)+(1+(1+(1+(1+(1+(1+(1+(1+((1+6)+(1+(1+(1+(1+(1+(1+((1+40)+(1+(1+(1+(1+(1+((1+34)+(1+(1+((1+(1+47*(k0+1)))+(1+(1+((1+(1+47*(k1+1)))+(1+(1+((1+(1+47*(k2+1)))+0))))))))))))))))))))))))))))))))))) =
    142 + 47 * (k0 + k1 + k2 + 3) := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem b3m_cost_2 (n k0 k1 k2 : Nat) :
    1+(1+((1+11)+(1+(1+((1+23)+(1+(1+(1+(1+(1+((1+(5+101*n))+(1+(1+((1+11)+(1+(1+((1+(142+47*(k0+k1+k2+3)))+0))))))))))))))))) =
    210 + 101 * n + 47 * (k0 + k1 + k2 + 3) := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

private theorem b3m_cost_3 (n k0 k1 k2 k9 : Nat) :
    1+((1+(234+101*n+47*(k0+k1+k2+3)))+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+595)+(1+(1+(1+(1+(1+(1+(1+(1+((1+(948+47*(k9+1)))+(1+(1+0))))))))))))))))))))))) =
    1801 + 101 * n + 47 * (k0 + k1 + k2 + k9 + 4) := by
  simp only [Nat.add_zero, Nat.add_assoc]; omega

/-- **Certified `m2v2B3FnOps_9` (`id = 0x43`, `LAYER_CHECK_SQZ`, 36 ops, exact cost `142 + 47*(k0+k1+k2+3)`):**
    Verifies `EF3.add (unpack17 tUnred) vg = finClaim`, observes `bnd` (`216 B`) into `st`,
    accumulates `gkrAcc' = gkrAcc + vg * etaPow`, advances `etaPow' = etaPow * eta`, and
    squeezes `(s0, s1, mu')` from `obsSpec st bnd`. -/
theorem cert_m2v2_b3Fn9_LAYER_CHECK_SQZ :
    FnSpec m2v2B3FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k0 k1 k2 : Nat) (tUnred : Int) (vg finClaim etaPow gkrAcc eta : EF3)
        (b7 b6 b5 b4 b3 b2 b1 b0 proofRem bnd rSc st : ByteArray) (rPr sPa muN : ByteArray) (rest : List ByteArray),
        PackedBound (15 * PNat ^ 2) tUnred ∧
        vg.canonical ∧ finClaim.canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ eta.canonical ∧
        st.size = 32 ∧ bnd.size = 216 ∧
        EF3.add (unpack17 tUnred) vg = finClaim ∧
        let stB := obsSpec st bnd
        SqzAcceptsAt k0 stB ∧
        let (stS0, s0) := sqzEfIter k0 stB
        SqzAcceptsAt k1 stS0 ∧
        let (stS1, s1) := sqzEfIter k1 stS0
        SqzAcceptsAt k2 stS1 ∧
        let (stMu, mu') := sqzEfIter k2 stS1
        cost = 142 + 47 * (k0 + k1 + k2 + 3) ∧
        sin = encodeScriptNum (pack17 vg) :: encodeScriptNum tUnred ::
              b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
              proofRem :: bnd :: rSc :: encodeScriptNum (pack17 finClaim) :: st ::
              encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
              muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest ∧
        sout = encodeScriptNum (pack17 mu') :: stMu :: encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
               encodeScriptNum (pack17 (EF3.mul etaPow eta)) ::
               encodeScriptNum (pack17 (EF3.add gkrAcc (EF3.mul vg etaPow))) ::
               b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
               proofRem :: rSc :: muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, k0, k1, k2, tUnred, vg, finClaim, etaPow, gkrAcc, eta,
    b7, b6, b5, b4, b3, b2, b1, b0, proofRem, bnd, rSc, st, rPr, sPa, muN, rest,
    htB, hvgC, hfcC, hepC, haccC, hetaC, hstSz, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, rfl, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have hlk9 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_55
  have hlk0 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_46
  have hlk32 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_64
  have hlk11 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_0
  have hSumB := sc_packedBound_add htB (pack17_packedBound vg hvgC)
  have hLim : 15 * PNat ^ 2 + PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfT : FitsNum tUnred := packedBound_fitsNum (by unfold PNat; decide) htB
  have hfSum : FitsNum (tUnred + pack17 vg) := packedBound_fitsNum hLim hSumB
  have hSumU : unpack17 (tUnred + pack17 vg) = finClaim := by
    rw [m2v2_unpack17_add htB (pack17_packedBound vg hvgC) (by unfold PNat; decide), sc_unpack17_pack17 hvgC, hCheckEq]
  let stB := obsSpec st bnd
  have hstBSz : stB.size = 32 := b3_obs_size st bnd
  let stS0 := (sqzEfIter k0 stB).1
  let s0 := (sqzEfIter k0 stB).2
  have hstS0Sz : stS0.size = 32 := b3_sqzEfIter_size k0 stB
  let stS1 := (sqzEfIter k1 stS0).1
  let s1 := (sqzEfIter k1 stS0).2
  have hstS1Sz : stS1.size = 32 := b3_sqzEfIter_size k1 stS0
  apply rt_cast_cost (b3m_cost_1 k0 k1 k2)
  apply rt_dup hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hfT (b3_pack17_fits vg hvgC) hfSum
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, tUnred + pack17 vg, _, sc_packedBound_mono hLim hSumB, rfl, by rw [hSumU]⟩
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 12 (by decide)) rfl
  apply rt_numEqVerify hcfg hact (by decide) rfl (b3_pack17_fits finClaim hfcC) (b3_pack17_fits finClaim hfcC) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 11 (by decide)) rfl
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  rw [m2v2_enc_small 9 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn55_OBS hact (by decide) rfl hlk9 decode_m2v2FnBody_55
    ⟨hcfg, rfl, rfl, rfl, bnd, st, _, by omega, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  rw [m2v2_enc_small 11 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn0_FMA_PICK hact (by decide) rfl hlk11 decode_m2v2B3FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, 13, vg, gkrAcc, etaPow, _, fitsNum_small 13 (by decide), hvgC, haccC, hepC, rfl, rfl, rfl⟩
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 etaPow, pack17 eta, _, by decide, by decide, by decide,
     b3_pack17_pb1 etaPow hepC, b3_pack17_pb1 eta hetaC, rfl,
     by rw [sc_unpack17_pack17 hepC, sc_unpack17_pack17 hetaC]⟩
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by decide) rfl hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, k0, stB, _, hstBSz, hSqz0, rfl, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by decide) rfl hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, k1, stS0, _, hstS0Sz, hSqz1, rfl, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn64_SQZ_EF_PK17 hact (by decide) rfl hlk32 decode_m2v2FnBody_64
    ⟨hcfg, rfl, rfl, k2, stS1, _, hstS1Sz, hSqz2, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 3: `b3Fn1` (`0x3f`, 18 ops) & `b3Fn8` (`0x44`, 24 ops) -/

/-- **Certified `m2v2B3FnOps_1` (`id = 0x3f`, `LAYER_VERIFY`, 18 ops, exact cost `210 + 101*n + 47*(k0+k1+k2+3)`):**
    Rolls `muCur` from depth `k` (17 for Layer 0, 21 for Layers 1..5), computes
    `t = eq(rCur, rSc) * (pComb + qComb * muCur)`, pops `vg` from alt, and verifies
    `t + vg = finClaim` + observes `bnd` + squeezes `(s0, s1, mu')` via `b3Fn9`. -/
theorem cert_m2v2_b3Fn1_LAYER_VERIFY :
    FnSpec m2v2B3FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ fnOut = fn ∧
      ∃ (k k0 k1 k2 : Nat) (pComb qComb muCur vg finClaim etaPow gkrAcc eta : EF3)
        (rCur rSc : List EF3) (b7 b6 b5 b4 b3 b2 b1 b0 proofRem bnd st rPr sPa muN : ByteArray)
        (inTail rest altRest : List ByteArray),
        k ≤ 21 ∧ rCur.length ≥ 1 ∧ rCur.length = rSc.length ∧ 51 * rCur.length ≤ 10000 ∧
        (∀ e ∈ rCur, e.canonical) ∧ (∀ e ∈ rSc, e.canonical) ∧
        pComb.canonical ∧ qComb.canonical ∧ muCur.canonical ∧ vg.canonical ∧
        finClaim.canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ eta.canonical ∧
        st.size = 32 ∧ bnd.size = 216 ∧
        EF3.add (EF3.mul (m2v2EvalEqList rCur rSc) (EF3.add pComb (EF3.mul qComb muCur))) vg = finClaim ∧
        let stB := obsSpec st bnd
        SqzAcceptsAt k0 stB ∧
        let (stS0, s0) := sqzEfIter k0 stB
        SqzAcceptsAt k1 stS0 ∧
        let (stS1, s1) := sqzEfIter k1 stS0
        SqzAcceptsAt k2 stS1 ∧
        let (stMu, mu') := sqzEfIter k2 stS1
        removeAt k inTail = some (encodeScriptNum (pack17 muCur),
          encodeScriptNum (pack17 qComb) :: encodeScriptNum (pack17 pComb) ::
          b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
          proofRem :: bnd :: m2v2Pack51EF3List rSc :: encodeScriptNum (pack17 finClaim) :: st ::
          encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
          m2v2Pack51EF3List rCur :: muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest) ∧
        cost = 210 + 101 * rCur.length + 47 * (k0 + k1 + k2 + 3) ∧
        sin = encodeScriptNum (Int.ofNat k) :: inTail ∧
        alt = encodeScriptNum (pack17 vg) :: altRest ∧
        altOut = altRest ∧
        sout = encodeScriptNum (pack17 mu') :: stMu :: encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
               encodeScriptNum (pack17 (EF3.mul etaPow eta)) ::
               encodeScriptNum (pack17 (EF3.add gkrAcc (EF3.mul vg etaPow))) ::
               b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
               proofRem :: m2v2Pack51EF3List rSc :: muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hFn, k, k0, k1, k2, pComb, qComb, muCur, vg, finClaim, etaPow, gkrAcc, eta,
    rCur, rSc, b7, b6, b5, b4, b3, b2, b1, b0, proofRem, bnd, st, rPr, sPa, muN, inTail, rest, altRest,
    hk, hrLen1, hrLenEq, hrMax, hrCurC, hrScC, hpC, hqC, hmuC, hvgC, hfcC, hepC, haccC, hetaC,
    hstSz, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, hrem, rfl, rfl, rfl, hAltOut, rfl⟩
  subst altOut; subst fnOut
  have hlk3 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_49
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  have hlk42 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_15
  have hlk43 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_9
  have hComb := b3_mulUnred_add_canon qComb muCur pComb hqC hmuC hpC
  let comb := EF3.add pComb (EF3.mul qComb muCur)
  have hCombC : comb.canonical := sc_ef3_add_canon _ _
  let eqV := m2v2EvalEqList rCur rSc
  have hEqC : eqV.canonical := by
    unfold eqV m2v2EvalEqList
    have hG : ∀ (ps : List (EF3 × EF3)) (z : EF3), z.canonical → (ps.foldl (fun a p => EF3.mul a (ef3EqBit p.1 p.2)) z).canonical := by
      intro ps; induction ps with | nil => exact fun _ h => h | cons _ _ ih => exact fun _ _ => ih _ (sc_ef3_mul_canon _ _)
    exact hG _ _ sc_ef3_one_canon
  have ⟨htB, htU'⟩ := b3_mulUnredPk_props (pack17 eqV) (pack17 comb) 1 1 (by decide) (by decide) (by decide)
    (b3_pack17_pb1 eqV hEqC) (b3_pack17_pb1 comb hCombC)
  have htB' : PackedBound (15 * PNat ^ 2) (m2v2MulUnredPk (pack17 eqV) (pack17 comb)) := by simpa using htB
  have htU : unpack17 (m2v2MulUnredPk (pack17 eqV) (pack17 comb)) = EF3.mul eqV comb := by
    rw [htU', sc_unpack17_pack17 hEqC, sc_unpack17_pack17 hCombC]
  apply rt_cast_cost (b3m_cost_2 rCur.length k0 k1 k2)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small k (by omega)) hrem
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 qComb, pack17 muCur, _, by decide, by decide, by decide,
     b3_pack17_pb1 qComb hqC, b3_pack17_pb1 muCur hmuC, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl (b3_pack17_fits pComb hpC) hComb.1 hComb.2.2.2.2.1
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, hComb.2.2.2.2.2.1, rfl, by rw [hComb.2.2.2.2.2.2]⟩
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 12 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn15_EQ_51_PROD hact (by decide) rfl hlk42 decode_m2v2B3FnBody_15
    ⟨hcfg, htbl, rfl, rfl, rCur, rSc, _, hrLen1, hrLenEq, hrMax, rfl, hrCurC, hrScC, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  rw [m2v2_enc_small 3 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 eqV, pack17 comb, _, by decide, by decide, by decide,
     b3_pack17_pb1 eqV hEqC, b3_pack17_pb1 comb hCombC, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn9_LAYER_CHECK_SQZ hact (by decide) rfl hlk43 decode_m2v2B3FnBody_9
    ⟨hcfg, htbl, rfl, rfl, k0, k1, k2, m2v2MulUnredPk (pack17 eqV) (pack17 comb), vg, finClaim, etaPow, gkrAcc, eta,
     b7, b6, b5, b4, b3, b2, b1, b0, proofRem, bnd, m2v2Pack51EF3List rSc, st, rPr, sPa, muN, rest,
     htB', hvgC, hfcC, hepC, haccC, hetaC, hstSz, hbndSz, by rw [htU]; exact hCheckEq, hSqz0, hSqz1, hSqz2, rfl, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_8` (`id = 0x44`, `LAYER_ACCUM`, 24 ops, exact cost `234 + 101*n + 47*(k0+k1+k2+3)`):**
    Executes `b3Fn1`, appends `rSc` to `rPr`, appends `s0 || s1` (`51 B` each) to `sPa`,
    and rolls `muN`, `mu'`, `51` to the top for `OP_NUM2BIN OP_CAT`. -/
theorem cert_m2v2_b3Fn8_LAYER_ACCUM :
    FnSpec m2v2B3FnOps_8 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ fnOut = fn ∧
      ∃ (k k0 k1 k2 : Nat) (pComb qComb muCur vg finClaim etaPow gkrAcc eta : EF3)
        (rCur rSc : List EF3) (b7 b6 b5 b4 b3 b2 b1 b0 proofRem bnd st rPr sPa muN : ByteArray)
        (inTail rest altRest : List ByteArray),
        k ≤ 21 ∧ rCur.length ≥ 1 ∧ rCur.length = rSc.length ∧ 51 * rCur.length ≤ 10000 ∧
        rPr.size + 51 * rSc.length ≤ 10000 ∧ sPa.size + 102 ≤ 10000 ∧
        (∀ e ∈ rCur, e.canonical) ∧ (∀ e ∈ rSc, e.canonical) ∧
        pComb.canonical ∧ qComb.canonical ∧ muCur.canonical ∧ vg.canonical ∧
        finClaim.canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ eta.canonical ∧
        st.size = 32 ∧ bnd.size = 216 ∧
        EF3.add (EF3.mul (m2v2EvalEqList rCur rSc) (EF3.add pComb (EF3.mul qComb muCur))) vg = finClaim ∧
        let stB := obsSpec st bnd
        SqzAcceptsAt k0 stB ∧
        let (stS0, s0) := sqzEfIter k0 stB
        SqzAcceptsAt k1 stS0 ∧
        let (stS1, s1) := sqzEfIter k1 stS0
        SqzAcceptsAt k2 stS1 ∧
        let (stMu, mu') := sqzEfIter k2 stS1
        removeAt k inTail = some (encodeScriptNum (pack17 muCur),
          encodeScriptNum (pack17 qComb) :: encodeScriptNum (pack17 pComb) ::
          b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
          proofRem :: bnd :: m2v2Pack51EF3List rSc :: encodeScriptNum (pack17 finClaim) :: st ::
          encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
          m2v2Pack51EF3List rCur :: muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest) ∧
        cost = 234 + 101 * rCur.length + 47 * (k0 + k1 + k2 + 3) ∧
        sin = encodeScriptNum (Int.ofNat k) :: inTail ∧
        alt = encodeScriptNum (pack17 vg) :: altRest ∧
        altOut = altRest ∧
        sout = encodeScriptNum (Int.ofNat 51) :: encodeScriptNum (pack17 mu') :: muN ::
               (sPa ++ m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1) ::
               (rPr ++ m2v2Pack51EF3List rSc) ::
               encodeScriptNum (pack17 mu') :: stMu :: encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
               encodeScriptNum (pack17 (EF3.mul etaPow eta)) ::
               encodeScriptNum (pack17 (EF3.add gkrAcc (EF3.mul vg etaPow))) ::
               b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 ::
               proofRem :: m2v2Pack51EF3List rSc :: encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hFn, k, k0, k1, k2, pComb, qComb, muCur, vg, finClaim, etaPow, gkrAcc, eta,
    rCur, rSc, b7, b6, b5, b4, b3, b2, b1, b0, proofRem, bnd, st, rPr, sPa, muN, inTail, rest, altRest,
    hk, hrLen1, hrLenEq, hrMax, hrPrMax, hsPaMax, hrCurC, hrScC, hpC, hqC, hmuC, hvgC, hfcC, hepC, haccC, hetaC,
    hstSz, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, hrem, rfl, rfl, rfl, hAltOut, rfl⟩
  subst altOut; subst fnOut
  have hlk3f := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_1
  let stB := obsSpec st bnd
  let stS0 := (sqzEfIter k0 stB).1; let s0 := (sqzEfIter k0 stB).2
  let stS1 := (sqzEfIter k1 stS0).1; let s1 := (sqzEfIter k1 stS0).2
  have hs0C : s0.canonical := sqzEfIter_canonical k0 stB hSqz0
  have hs1C : s1.canonical := sqzEfIter_canonical k1 stS0 hSqz1
  have hs0_51 := b3_pack17_fits51 s0 hs0C
  have hs1_51 := b3_pack17_fits51 s1 hs1C
  have hrScSz : (m2v2Pack51EF3List rSc).size = 51 * rSc.length := m2v2Pack51EF3List_size rSc hrScC
  apply rt_cast_cost (by omega : 1+((1+(210+101*rCur.length+47*(k0+k1+k2+3)))+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))) = 234 + 101 * rCur.length + 47 * (k0 + k1 + k2 + 3))
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn1_LAYER_VERIFY hact (by decide) rfl hlk3f decode_m2v2B3FnBody_1
    ⟨hcfg, htbl, rfl, k, k0, k1, k2, pComb, qComb, muCur, vg, finClaim, etaPow, gkrAcc, eta,
     rCur, rSc, b7, b6, b5, b4, b3, b2, b1, b0, proofRem, bnd, st, rPr, sPa, muN, inTail, rest, altRest,
     hk, hrLen1, hrLenEq, hrMax, hrCurC, hrScC, hpC, hqC, hmuC, hvgC, hfcC, hepC, haccC, hetaC,
     hstSz, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, hrem, rfl, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_18]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_cat hcfg hact (by decide) rfl (by change (rPr ++ m2v2Pack51EF3List rSc).size ≤ 10000; rw [m2v2_ba_size_append, hrScSz]; omega)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_18]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s0 hs0C) hs0_51.2.1
  apply rt_cat hcfg hact (by decide) rfl (by change (sPa ++ m2v2Pack51EF3 s0).size ≤ 10000; rw [m2v2_ba_size_append, hs0_51.2.2.1]; omega)
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s1 hs1C) hs1_51.2.1
  apply rt_cat hcfg hact (by decide) rfl (by change (sPa ++ m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1).size ≤ 10000; rw [m2v2_ba_size_append, m2v2_ba_size_append, hs0_51.2.2.1, hs1_51.2.2.1]; omega)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_18]
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 18 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  exact runsTo_refl _

/-! ## Section 4: `b3Fn7` (`0x45`, 36 ops), `b3Fn6` (`0x46`, 17 ops), `b3Fn4` (`0x40`, 24 ops) -/

/-- **Certified `m2v2B3FnOps_7` (`id = 0x45`, `LAYER_NEXT_SHAT`, 36 ops, exact cost `424`):**
    Computes `sHat' = dotP + dotQ * mu'` via `DOT4_PQ` + `FMA_PICK`, constructs
    `rNext = p51(s0) || p51(s1) || rSc`, and rolls `proofRem` + pushes `24` for splitting `u_{k+1}`. -/
theorem cert_m2v2_b3Fn7_LAYER_NEXT_SHAT :
    FnSpec m2v2B3FnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 424 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 q0 p1 q1 p2 q2 p3 q3 s0 s1 mu' : EF3)
        (muN' sPa' rPr' stMu etaPow' gkrAcc' proofRem rSc : ByteArray) (rest : List ByteArray),
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        p2.canonical ∧ q2.canonical ∧ p3.canonical ∧ q3.canonical ∧
        s0.canonical ∧ s1.canonical ∧ mu'.canonical ∧
        102 + rSc.size ≤ 10000 ∧
        let w := m2v2EvalEq2 s0 s1
        let sHat' := EF3.add (m2v2Dot4 w [p0, p1, p2, p3]) (EF3.mul (m2v2Dot4 w [q0, q1, q2, q3]) mu')
        sin = encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
              encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) ::
              muN' :: sPa' :: rPr' :: encodeScriptNum (pack17 mu') :: stMu ::
              encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
              etaPow' :: gkrAcc' ::
              encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
              encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
              proofRem :: rSc :: rest ∧
        sout = encodeScriptNum (Int.ofNat 24) :: proofRem ::
               (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ rSc) ::
               encodeScriptNum (pack17 sHat') ::
               muN' :: sPa' :: rPr' :: encodeScriptNum (pack17 mu') :: stMu ::
               etaPow' :: gkrAcc' :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, mu',
    muN', sPa', rPr', stMu, etaPow', gkrAcc', proofRem, rSc, rest,
    hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0, hs1, hmu', hrScMax, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk15 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_14
  have hlk11 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_0
  have hs0_51 := b3_pack17_fits51 s0 hs0
  have hs1_51 := b3_pack17_fits51 s1 hs1
  have hDotP_can : (m2v2Dot4 (m2v2EvalEq2 s0 s1) [p0, p1, p2, p3]).canonical := sc_ef3_add_canon _ _
  have hDotQ_can : (m2v2Dot4 (m2v2EvalEq2 s0 s1) [q0, q1, q2, q3]).canonical := sc_ef3_add_canon _ _
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+348)+(1+(1+(1+(1+((1+40)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))) = 424)
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 14 (by decide)) rfl
  apply rt_smallInt 14 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 14 (by decide)) rfl
  apply rt_smallInt 15 hact (by decide) rfl
  rw [m2v2_enc_small 15 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn14_DOT4_PQ hact (by decide) rfl hlk15 decode_m2v2B3FnBody_14
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, _,
     hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0, hs1, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_smallInt 11 hact (by decide) rfl
  rw [m2v2_enc_small 11 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn0_FMA_PICK hact (by decide) rfl hlk11 decode_m2v2B3FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, 5, m2v2Dot4 (m2v2EvalEq2 s0 s1) [q0, q1, q2, q3],
     m2v2Dot4 (m2v2EvalEq2 s0 s1) [p0, p1, p2, p3], mu', _, fitsNum_small 5 (by decide), hDotQ_can, hDotP_can, hmu', rfl, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s0 hs0) hs0_51.2.1
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits s1 hs1) hs1_51.2.1
  apply rt_swap hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by change (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1).size ≤ 10000; rw [m2v2_ba_size_append, hs0_51.2.2.1, hs1_51.2.2.1]; decide)
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_cat hcfg hact (by decide) rfl (by change (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ rSc).size ≤ 10000; rw [m2v2_ba_size_append, m2v2_ba_size_append, hs0_51.2.2.1, hs1_51.2.2.1]; omega)
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_6` (`id = 0x46`, `LAYER_NEXT_U`, 17 ops, exact cost `595`):**
    Runs `b3Fn7`, splits `u24` (`24 B`) from `proofRem`, processes `u` via `b3Fn3`,
    computes `claimNext = EF3.add sHat' u`, and pushes `216` for splitting `deg9Poly`. -/
theorem cert_m2v2_b3Fn6_LAYER_NEXT_U :
    FnSpec m2v2B3FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ cost = 595 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 q0 p1 q1 p2 q2 p3 q3 s0 s1 mu' etaPow' gkrAcc' eta : EF3)
        (muN' sPa' rPr' stMu proofRem rSc : ByteArray) (rest : List ByteArray),
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        p2.canonical ∧ q2.canonical ∧ p3.canonical ∧ q3.canonical ∧
        s0.canonical ∧ s1.canonical ∧ mu'.canonical ∧
        etaPow'.canonical ∧ gkrAcc'.canonical ∧ eta.canonical ∧
        stMu.size = 32 ∧ 24 ≤ proofRem.size ∧ 102 + rSc.size ≤ 10000 ∧
        let u24 := proofRem.extract 0 24
        let proofRest := proofRem.extract 24 proofRem.size
        let u := decodeEF3_24 u24
        u.canonical ∧
        let w := m2v2EvalEq2 s0 s1
        let sHat' := EF3.add (m2v2Dot4 w [p0, p1, p2, p3]) (EF3.mul (m2v2Dot4 w [q0, q1, q2, q3]) mu')
        sin = encodeScriptNum (Int.ofNat 16) ::
              encodeScriptNum (pack17 p1) :: encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) ::
              muN' :: sPa' :: rPr' :: encodeScriptNum (pack17 mu') :: stMu ::
              encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s0) ::
              encodeScriptNum (pack17 etaPow') :: encodeScriptNum (pack17 gkrAcc') ::
              encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
              encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
              encodeScriptNum (pack17 q1) :: proofRem :: rSc :: encodeScriptNum (pack17 eta) :: rest ∧
        sout = encodeScriptNum (Int.ofNat 216) :: proofRest ::
               encodeScriptNum (pack17 (EF3.add sHat' u)) ::
               encodeScriptNum (pack17 (EF3.mul etaPow' eta)) ::
               encodeScriptNum (pack17 (EF3.add gkrAcc' (EF3.mul u etaPow'))) ::
               obsSpec stMu u24 ::
               (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ rSc) ::
               muN' :: sPa' :: rPr' :: encodeScriptNum (pack17 mu') ::
               encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, hAlt, hFn, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, mu', etaPow', gkrAcc', eta,
    muN', sPa', rPr', stMu, proofRem, rSc, rest,
    hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0, hs1, hmu', hep', hacc', hetaC,
    hstMuSz, hprSz, hrScMax, huC, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk45 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_7
  have hlk3e := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_3
  have hlk1 := m2v2FnLookup_of_hasBlob3Table htbl (by decide) (by decide) m2v2FnLookup_47
  let w := m2v2EvalEq2 s0 s1
  let sHat' := EF3.add (m2v2Dot4 w [p0, p1, p2, p3]) (EF3.mul (m2v2Dot4 w [q0, q1, q2, q3]) mu')
  have hsHatC : sHat'.canonical := sc_ef3_add_canon _ _
  have hu24Sz : (proofRem.extract 0 24).size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
  have hAdd := b3_add_pack17_canon sHat' (decodeEF3_24 (proofRem.extract 0 24)) hsHatC huC
  apply rt_cast_cost (by decide : 1+(1+((1+424)+(1+(1+(1+((1+131)+(1+(1+(1+(1+(1+(1+((1+23)+(1+(1+(1+0)))))))))))))))) = 595)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn7_LAYER_NEXT_SHAT hact (by decide) rfl hlk45 decode_m2v2B3FnBody_7
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, mu',
     muN', sPa', rPr', stMu, encodeScriptNum (pack17 etaPow'), encodeScriptNum (pack17 gkrAcc'), proofRem, rSc,
     encodeScriptNum (pack17 eta) :: rest,
     hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0, hs1, hmu', hrScMax, rfl, rfl⟩
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) hprSz
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn3_LAYER_U hact (by decide) rfl hlk3e decode_m2v2B3FnBody_3
    ⟨hcfg, htbl, rfl, rfl, rfl, 8, stMu, proofRem.extract 24 proofRem.size, proofRem.extract 0 24,
     m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ rSc, encodeScriptNum (pack17 sHat'), muN', sPa', rPr',
     encodeScriptNum (pack17 mu'), etaPow', gkrAcc', eta, _, rest,
     by decide, hstMuSz, hu24Sz, huC, hep', hacc', hetaC, rfl, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (b3_pack17_fits sHat' hsHatC) (b3_pack17_fits _ huC) hAdd.1
  apply rt_smallInt 1 hact (by decide) rfl
  rw [m2v2_enc_small 1 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, _, _, hAdd.2.1, rfl, by rw [hAdd.2.2]⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_216]
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_4` (`id = 0x40`, `LAYER_TRANSITION`, 24 ops, exact cost `1801 + 101*n + 47*(k0+k1+k2+k9+4)`):**
    Verifies layer `k`, updates accumulators `(rPr, sPa, muN)`, evaluates `sHat'` & `u_{k+1}`,
    and runs round 0 (deg-9) of layer `k+1` via `b3Fn17`. -/
theorem cert_m2v2_b3Fn4_LAYER_TRANSITION :
    FnSpec m2v2B3FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ fnOut = fn ∧
      ∃ (k k0 k1 k2 k9 : Nat) (pComb qComb muCur vg finClaim etaPow gkrAcc eta : EF3)
        (p0 q0 p1 q1 p2 q2 p3 q3 : EF3)
        (rCur rSc : List EF3) (proofRem bnd st rPr sPa muN : ByteArray)
        (inTail rest altRest : List ByteArray),
        k ≤ 21 ∧ rCur.length ≥ 1 ∧ rCur.length = rSc.length ∧ 51 * rCur.length ≤ 10000 ∧
        rPr.size + 51 * rSc.length ≤ 10000 ∧ sPa.size + 102 ≤ 10000 ∧ muN.size + 51 ≤ 10000 ∧
        102 + 51 * rSc.length ≤ 10000 ∧ 240 ≤ proofRem.size ∧
        (∀ e ∈ rCur, e.canonical) ∧ (∀ e ∈ rSc, e.canonical) ∧
        pComb.canonical ∧ qComb.canonical ∧ muCur.canonical ∧ vg.canonical ∧
        finClaim.canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ eta.canonical ∧
        p0.canonical ∧ q0.canonical ∧ p1.canonical ∧ q1.canonical ∧
        p2.canonical ∧ q2.canonical ∧ p3.canonical ∧ q3.canonical ∧
        st.size = 32 ∧ bnd.size = 216 ∧
        EF3.add (EF3.mul (m2v2EvalEqList rCur rSc) (EF3.add pComb (EF3.mul qComb muCur))) vg = finClaim ∧
        let stB := obsSpec st bnd
        SqzAcceptsAt k0 stB ∧
        let (stS0, s0) := sqzEfIter k0 stB
        SqzAcceptsAt k1 stS0 ∧
        let (stS1, s1) := sqzEfIter k1 stS0
        SqzAcceptsAt k2 stS1 ∧
        let (stMu, mu') := sqzEfIter k2 stS1
        let u24 := proofRem.extract 0 24
        let u := decodeEF3_24 u24
        u.canonical ∧
        let deg9Poly := proofRem.extract 24 240
        (∀ i < 9, (decodeEF3_24 (deg9Poly.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let stU := obsSpec stMu u24
        let stObs9 := Sha256.sha256 (stU ++ ByteArray.mk #[0x00] ++ deg9Poly)
        SqzAcceptsAt k9 stObs9 ∧
        let (st9, r9) := sqzEfIter k9 stObs9
        let w := m2v2EvalEq2 s0 s1
        let sHat' := EF3.add (m2v2Dot4 w [p0, p1, p2, p3]) (EF3.mul (m2v2Dot4 w [q0, q1, q2, q3]) mu')
        let cl9 := m2v2Gkr4Deg9Eval (EF3.add sHat' u) (m2v2DecodeEF3Slice deg9Poly 0 9) r9
        removeAt k inTail = some (encodeScriptNum (pack17 muCur),
          encodeScriptNum (pack17 qComb) :: encodeScriptNum (pack17 pComb) ::
          encodeScriptNum (pack17 q3) :: encodeScriptNum (pack17 p3) ::
          encodeScriptNum (pack17 q2) :: encodeScriptNum (pack17 p2) ::
          encodeScriptNum (pack17 q1) :: encodeScriptNum (pack17 p1) ::
          encodeScriptNum (pack17 q0) :: encodeScriptNum (pack17 p0) ::
          proofRem :: bnd :: m2v2Pack51EF3List rSc :: encodeScriptNum (pack17 finClaim) :: st ::
          encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
          m2v2Pack51EF3List rCur :: muN :: sPa :: rPr :: encodeScriptNum (pack17 eta) :: rest) ∧
        cost = 1801 + 101 * rCur.length + 47 * (k0 + k1 + k2 + k9 + 4) ∧
        sin = encodeScriptNum (Int.ofNat k) :: inTail ∧
        alt = encodeScriptNum (pack17 vg) :: altRest ∧
        altOut = altRest ∧
        sout = proofRem.extract 240 proofRem.size ::
               encodeScriptNum (pack17 r9) :: encodeScriptNum (pack17 cl9) :: st9 ::
               encodeScriptNum (pack17 (EF3.mul (EF3.mul etaPow eta) eta)) ::
               encodeScriptNum (pack17 (EF3.add (EF3.add gkrAcc (EF3.mul vg etaPow)) (EF3.mul u (EF3.mul etaPow eta)))) ::
               (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ m2v2Pack51EF3List rSc) ::
               (muN ++ m2v2Pack51EF3 mu') ::
               (sPa ++ m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1) ::
               (rPr ++ m2v2Pack51EF3List rSc) ::
               encodeScriptNum (pack17 mu') :: encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hFn, k, k0, k1, k2, k9, pComb, qComb, muCur, vg, finClaim, etaPow, gkrAcc, eta,
    p0, q0, p1, q1, p2, q2, p3, q3, rCur, rSc, proofRem, bnd, st, rPr, sPa, muN, inTail, rest, altRest,
    hk, hrLen1, hrLenEq, hrMax, hrPrMax, hsPaMax, hmuNMax, hrNextMax, hprSz, hrCurC, hrScC,
    hpCombC, hqCombC, hmuCurC, hvgC, hfcC, hepC, haccC, hetaC,
    hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hstSz, hbndSz, hCheckEq,
    hSqz0, hSqz1, hSqz2, huC, hdeg9Can, hSqz9, hrem, rfl, rfl, rfl, hAltOut, rfl⟩
  subst altOut; subst fnOut
  have hlk44 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_8
  have hlk46 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_6
  have hlk3d := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_17
  let stB := obsSpec st bnd
  let stS0 := (sqzEfIter k0 stB).1; let s0 := (sqzEfIter k0 stB).2
  let stS1 := (sqzEfIter k1 stS0).1; let s1 := (sqzEfIter k1 stS0).2
  let stMu := (sqzEfIter k2 stS1).1; let mu' := (sqzEfIter k2 stS1).2
  have hs0C : s0.canonical := sqzEfIter_canonical k0 stB hSqz0
  have hs1C : s1.canonical := sqzEfIter_canonical k1 stS0 hSqz1
  have hmu'C : mu'.canonical := sqzEfIter_canonical k2 stS1 hSqz2
  have hstMuSz : stMu.size = 32 := b3_sqzEfIter_size k2 stS1
  have hmu'51 := b3_pack17_fits51 mu' hmu'C
  have hrScSz : (m2v2Pack51EF3List rSc).size = 51 * rSc.length := m2v2Pack51EF3List_size rSc hrScC
  have hRestSz : (proofRem.extract 24 proofRem.size).size = proofRem.size - 24 := by
    rw [ba_size_extract _ 24 proofRem.size (by omega)]; omega
  have hExDeg9 : (proofRem.extract 24 proofRem.size).extract 0 216 = proofRem.extract 24 240 := by
    have h := m2v2_ba_extract_shift proofRem 24 (proofRem.size - 24) 0 216 (by omega) (by omega) (by omega)
    rw [show 24 + (proofRem.size - 24) = proofRem.size by omega] at h; exact h
  have hExRem : (proofRem.extract 24 proofRem.size).extract 216 (proofRem.extract 24 proofRem.size).size =
      proofRem.extract 240 proofRem.size := by
    rw [hRestSz]
    have h := m2v2_ba_extract_shift proofRem 24 (proofRem.size - 24) 216 (proofRem.size - 24) (by omega) (by omega) (by omega)
    rw [show 24 + (proofRem.size - 24) = proofRem.size by omega] at h; exact h
  have hdeg9Sz : (proofRem.extract 24 240).size = 216 := by rw [ba_size_extract _ 24 240 (by omega)]; omega
  apply rt_cast_cost (b3m_cost_3 rCur.length k0 k1 k2 k9)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn8_LAYER_ACCUM hact (by decide) rfl hlk44 decode_m2v2B3FnBody_8
    ⟨hcfg, htbl, rfl, k, k0, k1, k2, pComb, qComb, muCur, vg, finClaim, etaPow, gkrAcc, eta,
     rCur, rSc, encodeScriptNum (pack17 q3), encodeScriptNum (pack17 p3),
     encodeScriptNum (pack17 q2), encodeScriptNum (pack17 p2),
     encodeScriptNum (pack17 q1), encodeScriptNum (pack17 p1),
     encodeScriptNum (pack17 q0), encodeScriptNum (pack17 p0),
     proofRem, bnd, st, rPr, sPa, muN, inTail, rest, altRest,
     hk, hrLen1, hrLenEq, hrMax, hrPrMax, hsPaMax, hrCurC, hrScC,
     hpCombC, hqCombC, hmuCurC, hvgC, hfcC, hepC, haccC, hetaC,
     hstSz, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, hrem, rfl, rfl, rfl, rfl, rfl⟩
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits mu' hmu'C) hmu'51.2.1
  apply rt_cat hcfg hact (by decide) rfl (by change (muN ++ m2v2Pack51EF3 mu').size ≤ 10000; rw [m2v2_ba_size_append, hmu'51.2.2.1]; omega)
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 16 (by decide)) rfl
  apply rt_smallInt 16 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn6_LAYER_NEXT_U hact (by decide) rfl hlk46 decode_m2v2B3FnBody_6
    ⟨hcfg, htbl, rfl, rfl, rfl, p0, q0, p1, q1, p2, q2, p3, q3, s0, s1, mu',
     EF3.mul etaPow eta, EF3.add gkrAcc (EF3.mul vg etaPow), eta,
     muN ++ m2v2Pack51EF3 mu', sPa ++ m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1, rPr ++ m2v2Pack51EF3List rSc,
     stMu, proofRem, m2v2Pack51EF3List rSc, rest,
     hp0, hq0, hp1, hq1, hp2, hq2, hp3, hq3, hs0C, hs1C, hmu'C,
     sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, hetaC,
     hstMuSz, by omega, by rw [hrScSz]; omega, huC, rfl, rfl⟩
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 216 (by decide)) (by omega)
  rw [hExDeg9, hExRem]
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn17_SC_DEG9_ROUND hact (by decide) rfl hlk3d decode_m2v2B3FnBody_17
    ⟨hcfg, htbl, rfl, rfl, k9, proofRem.extract 24 240, obsSpec stMu (proofRem.extract 0 24),
     EF3.add (EF3.add (m2v2Dot4 (m2v2EvalEq2 s0 s1) [p0, p1, p2, p3])
       (EF3.mul (m2v2Dot4 (m2v2EvalEq2 s0 s1) [q0, q1, q2, q3]) mu')) (decodeEF3_24 (proofRem.extract 0 24)), _,
     b3_obs_size _ _, hdeg9Sz, sc_ef3_add_canon _ _, hdeg9Can, hSqz9, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  exact runsTo_refl _

/-! ## Section 5: `b3Fn5` (`0x10`, 28 ops) & `b3Fn2` (`0x0d`, 5 ops) -/

/-- **Certified `m2v2B3FnOps_5` (`id = 0x10`, `LAYER_DEG5_BND`, 28 ops, exact cost `703 + cTot`):**
    Splits `deg5Polys` (`120*m B`), runs `SC_DEG5_ROUNDS`, prepends `p51(r0)` to `rs`,
    splits `bnd` (`216 B`), unpacks its 9 `EF3` elements (stashing `vg = bnd[8]` to altstack),
    and computes `(pComb, qComb) = m2v2Combine4Frac [b0,b2,b4,b6] [b1,b3,b5,b7]`. -/
theorem cert_m2v2_b3Fn5_LAYER_DEG5_BND :
    FnSpec m2v2B3FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ fnOut = fn ∧
      ∃ (rounds : List (ByteArray × Nat)) (proofRem bnd proofTail st : ByteArray)
        (r0 claim : EF3) (rest : List ByteArray),
        rounds.length ≥ 1 ∧ 120 * rounds.length ≤ 10000 ∧ 51 * (rounds.length + 1) ≤ 10000 ∧
        st.size = 32 ∧ r0.canonical ∧ claim.canonical ∧ bnd.size = 216 ∧
        proofRem = m2v2Gkr4Deg5Polys rounds ++ bnd ++ proofTail ∧
        m2v2Gkr4Deg5Valid st rounds ∧
        (∀ i < 9, (decodeEF3_24 (bnd.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let (stF, clF, rs, cTot) := m2v2Gkr4Deg5RoundsSpec st claim rounds
        let bs := m2v2DecodeEF3Slice bnd 0 9
        let bp := [bs.getD 0 EF3.zero, bs.getD 2 EF3.zero, bs.getD 4 EF3.zero, bs.getD 6 EF3.zero]
        let bq := [bs.getD 1 EF3.zero, bs.getD 3 EF3.zero, bs.getD 5 EF3.zero, bs.getD 7 EF3.zero]
        let (pComb, qComb) := m2v2Combine4Frac bp bq
        cost = 703 + cTot ∧
        sin = encodeScriptNum (Int.ofNat (120 * rounds.length)) ::
              proofRem :: encodeScriptNum (pack17 r0) :: encodeScriptNum (pack17 claim) :: st :: rest ∧
        altOut = encodeScriptNum (pack17 (bs.getD 8 EF3.zero)) :: alt ∧
        sout = encodeScriptNum (pack17 qComb) :: encodeScriptNum (pack17 pComb) ::
               encodeScriptNum (pack17 (bs.getD 7 EF3.zero)) :: encodeScriptNum (pack17 (bs.getD 6 EF3.zero)) ::
               encodeScriptNum (pack17 (bs.getD 5 EF3.zero)) :: encodeScriptNum (pack17 (bs.getD 4 EF3.zero)) ::
               encodeScriptNum (pack17 (bs.getD 3 EF3.zero)) :: encodeScriptNum (pack17 (bs.getD 2 EF3.zero)) ::
               encodeScriptNum (pack17 (bs.getD 1 EF3.zero)) :: encodeScriptNum (pack17 (bs.getD 0 EF3.zero)) ::
               proofTail :: bnd :: m2v2Pack51EF3List (r0 :: rs) ::
               encodeScriptNum (pack17 clF) :: stF :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hFn, rounds, proofRem, bnd, proofTail, st, r0, claim, rest,
    hrLen1, hrMaxP, hrMax51, hstSz, hr0C, hclC, hbndSz, rfl, hVal, hbndCan, rfl, rfl, hAltOut, rfl⟩
  subst altOut; subst fnOut
  have hlk41 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_18
  have hlk3c := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_13
  have hlk3b := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_11
  have hPolysSz : (m2v2Gkr4Deg5Polys rounds).size = 120 * rounds.length := by
    have hG : ∀ (s : ByteArray) (rs : List (ByteArray × Nat)), m2v2Gkr4Deg5Valid s rs → (m2v2Gkr4Deg5Polys rs).size = 120 * rs.length := by
      intro s rs; induction rs generalizing s with
      | nil => intro _; rfl
      | cons hd tl ih =>
        rcases hd with ⟨p, k⟩; intro ⟨hp, _, _, ht⟩
        simp only [m2v2Gkr4Deg5Polys, m2v2_ba_size_append, List.length_cons]; rw [hp, ih _ ht]; omega
    exact hG st rounds hVal
  have hRsLen : (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1.length = rounds.length ∧
      ∀ e ∈ (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1, e.canonical := by
    have hG : ∀ (rs : List (ByteArray × Nat)) (s : ByteArray) (cl : EF3), m2v2Gkr4Deg5Valid s rs →
        (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1.length = rs.length ∧
        ∀ e ∈ (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1, e.canonical := by
      intro rs; induction rs with
      | nil => intro _ _ _; exact ⟨rfl, fun _ h => by simp [m2v2Gkr4Deg5RoundsSpec] at h⟩
      | cons hd tl ih =>
        rcases hd with ⟨p, k⟩; intro s cl ⟨_, _, hsq, hvt⟩
        have hrec := ih _ (m2v2Gkr4Deg5Eval cl (decodeEF3_24 (p.extract 0 24)) (decodeEF3_24 (p.extract 24 48))
          (decodeEF3_24 (p.extract 48 72)) (decodeEF3_24 (p.extract 72 96)) (decodeEF3_24 (p.extract 96 120))
          (sqzEfIter k (Sha256.sha256 (s ++ ByteArray.mk #[0x00] ++ p))).2) hvt
        unfold m2v2Gkr4Deg5RoundsSpec; dsimp only
        refine ⟨by rw [List.length_cons, List.length_cons, hrec.1], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact sqzEfIter_canonical k _ hsq
        · exact hrec.2 e he'
    exact hG rounds st claim hVal
  have hr0_51 := b3_pack17_fits51 r0 hr0C
  have hRs51Sz : (m2v2Pack51EF3List (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1).size = 51 * rounds.length := by
    rw [m2v2Pack51EF3List_size _ hRsLen.2, hRsLen.1]
  have hSplit1L : (m2v2Gkr4Deg5Polys rounds ++ bnd ++ proofTail).extract 0 (120 * rounds.length) = m2v2Gkr4Deg5Polys rounds := by
    rw [b3_ba_append_assoc, ← hPolysSz]; exact m2v2_ba_extract_append_left _ _
  have hSplit1R : (m2v2Gkr4Deg5Polys rounds ++ bnd ++ proofTail).extract (120 * rounds.length)
      (m2v2Gkr4Deg5Polys rounds ++ bnd ++ proofTail).size = bnd ++ proofTail := by
    rw [b3_ba_append_assoc, ← hPolysSz]; exact m2v2_ba_extract_append_right _ _
  have hSplit2L : (bnd ++ proofTail).extract 0 216 = bnd := by rw [← hbndSz]; exact m2v2_ba_extract_append_left _ _
  have hSplit2R : (bnd ++ proofTail).extract 216 (bnd ++ proofTail).size = proofTail := by rw [← hbndSz]; exact m2v2_ba_extract_append_right _ _
  have hBndList : (m2v2DecodeEF3Slice bnd 0 9).reverse.map (fun e => encodeScriptNum (pack17 e)) =
      [encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 8 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 7 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 6 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 5 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 4 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 3 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 2 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 1 EF3.zero)),
       encodeScriptNum (pack17 ((m2v2DecodeEF3Slice bnd 0 9).getD 0 EF3.zero))] := by
    have hGen : ∀ (f : EF3 → ByteArray) (xs : List EF3), xs.length = 9 →
        xs.reverse.map f = [f (xs.getD 8 EF3.zero), f (xs.getD 7 EF3.zero), f (xs.getD 6 EF3.zero),
          f (xs.getD 5 EF3.zero), f (xs.getD 4 EF3.zero), f (xs.getD 3 EF3.zero),
          f (xs.getD 2 EF3.zero), f (xs.getD 1 EF3.zero), f (xs.getD 0 EF3.zero)] := by
      intro f xs hlen
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals first | rfl | simp at hlen
    exact hGen _ _ (by unfold m2v2DecodeEF3Slice; simp)
  have hBsCan : ∀ i < 9, ((m2v2DecodeEF3Slice bnd 0 9).getD i EF3.zero).canonical := fun i hi => by
    have hGet : ∀ j < 9, (m2v2DecodeEF3Slice bnd 0 9).getD j EF3.zero = decodeEF3_24 (bnd.extract (24 * j) (24 * (j + 1))) := by
      intro j hj; unfold m2v2DecodeEF3Slice
      simp only [List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, Nat.zero_add]
    rw [hGet i hi]; exact hbndCan i hi
  apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+((1+(5+(m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.2))+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(2+39*9))+(1+(1+((1+317)+(1+(1+0))))))))))))))))))))))))))) = 703 + (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.2)
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small (120 * rounds.length) (by omega))
    (by rw [m2v2_ba_size_append, m2v2_ba_size_append, hPolysSz]; omega)
  rw [hSplit1L, hSplit1R]
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn18_SC_DEG5_ROUNDS hact (by decide) rfl hlk41 decode_m2v2B3FnBody_18
    ⟨hcfg, htbl, rfl, rfl, rounds, st, claim, _, hrLen1, hstSz, hclC, hrMaxP, hVal, rfl, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_51]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by decide) (b3_pack17_fits r0 hr0C) hr0_51.2.1
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl
    (by change (m2v2Pack51EF3 r0 ++ m2v2Pack51EF3List _).size ≤ 10000; rw [m2v2_ba_size_append, hr0_51.2.2.1, hRs51Sz]; omega)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_216]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 216 (by decide)) (by rw [m2v2_ba_size_append, hbndSz]; omega)
  rw [hSplit2L, hSplit2R]
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn13_UNPACK_24_LIST hact (by decide) rfl hlk3c decode_m2v2B3FnBody_13
    ⟨hcfg, htbl, rfl, rfl, 9, bnd, _, by decide, hbndSz, by omega, rfl, hbndCan, rfl, rfl⟩
  rw [hBndList]; simp only [List.cons_append, List.nil_append]
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn11_COMBINE_4FRAC hact (by decide) rfl hlk3b decode_m2v2B3FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl,
     (m2v2DecodeEF3Slice bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 1 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 2 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 3 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 5 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 6 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 7 EF3.zero, _,
     hBsCan 0 (by decide), hBsCan 1 (by decide), hBsCan 2 (by decide), hBsCan 3 (by decide),
     hBsCan 4 (by decide), hBsCan 5 (by decide), hBsCan 6 (by decide), hBsCan 7 (by decide), rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2B3FnOps_2` (`id = 0x0d`, `LAYER_FULL`, 5 ops, exact cost `2509 + cTot + 101*n + 47*(k0+k1+k2+k9+4)`):**
    Complete middle-layer step (used 4 times in `EVAL_GKR4_ZK` for Layers 1→2, 2→3, 3→4, 4→5):
    runs `b3Fn5` (`LAYER_DEG5_BND`) followed by `b3Fn4` (`LAYER_TRANSITION`, depth `21`). -/
theorem cert_m2v2_b3Fn2_LAYER_FULL :
    FnSpec m2v2B3FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k0 k1 k2 k9 : Nat) (rounds : List (ByteArray × Nat))
        (proofRem bnd proofTail st rPr sPa muN : ByteArray)
        (r0 claim etaPow gkrAcc muCur eta : EF3) (rCur : List EF3) (rest : List ByteArray),
        rounds.length ≥ 1 ∧ rCur.length = rounds.length + 1 ∧
        120 * rounds.length ≤ 10000 ∧ 51 * (rounds.length + 1) ≤ 10000 ∧
        rPr.size + 51 * (rounds.length + 1) ≤ 10000 ∧ sPa.size + 102 ≤ 10000 ∧ muN.size + 51 ≤ 10000 ∧
        102 + 51 * (rounds.length + 1) ≤ 10000 ∧ 240 ≤ proofTail.size ∧
        st.size = 32 ∧ bnd.size = 216 ∧
        proofRem = m2v2Gkr4Deg5Polys rounds ++ bnd ++ proofTail ∧
        r0.canonical ∧ claim.canonical ∧ etaPow.canonical ∧ gkrAcc.canonical ∧ muCur.canonical ∧ eta.canonical ∧
        (∀ e ∈ rCur, e.canonical) ∧
        m2v2Gkr4Deg5Valid st rounds ∧
        (∀ i < 9, (decodeEF3_24 (bnd.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let (stF, clF, rs, cTot) := m2v2Gkr4Deg5RoundsSpec st claim rounds
        let bs := m2v2DecodeEF3Slice bnd 0 9
        let bp := [bs.getD 0 EF3.zero, bs.getD 2 EF3.zero, bs.getD 4 EF3.zero, bs.getD 6 EF3.zero]
        let bq := [bs.getD 1 EF3.zero, bs.getD 3 EF3.zero, bs.getD 5 EF3.zero, bs.getD 7 EF3.zero]
        let vg := bs.getD 8 EF3.zero
        let (pComb, qComb) := m2v2Combine4Frac bp bq
        let rSc := r0 :: rs
        EF3.add (EF3.mul (m2v2EvalEqList rCur rSc) (EF3.add pComb (EF3.mul qComb muCur))) vg = clF ∧
        let stB := obsSpec stF bnd
        SqzAcceptsAt k0 stB ∧
        let (stS0, s0) := sqzEfIter k0 stB
        SqzAcceptsAt k1 stS0 ∧
        let (stS1, s1) := sqzEfIter k1 stS0
        SqzAcceptsAt k2 stS1 ∧
        let (stMu, mu') := sqzEfIter k2 stS1
        let u24 := proofTail.extract 0 24
        let u := decodeEF3_24 u24
        u.canonical ∧
        let deg9Poly := proofTail.extract 24 240
        (∀ i < 9, (decodeEF3_24 (deg9Poly.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let stU := obsSpec stMu u24
        let stObs9 := Sha256.sha256 (stU ++ ByteArray.mk #[0x00] ++ deg9Poly)
        SqzAcceptsAt k9 stObs9 ∧
        let (st9, r9) := sqzEfIter k9 stObs9
        let w := m2v2EvalEq2 s0 s1
        let sHat' := EF3.add (m2v2Dot4 w bp) (EF3.mul (m2v2Dot4 w bq) mu')
        let cl9 := m2v2Gkr4Deg9Eval (EF3.add sHat' u) (m2v2DecodeEF3Slice deg9Poly 0 9) r9
        cost = 2509 + cTot + 101 * rCur.length + 47 * (k0 + k1 + k2 + k9 + 4) ∧
        sin = encodeScriptNum (Int.ofNat (120 * rounds.length)) ::
              proofRem :: encodeScriptNum (pack17 r0) :: encodeScriptNum (pack17 claim) :: st ::
              encodeScriptNum (pack17 etaPow) :: encodeScriptNum (pack17 gkrAcc) ::
              m2v2Pack51EF3List rCur :: muN :: sPa :: rPr ::
              encodeScriptNum (pack17 muCur) :: encodeScriptNum (pack17 eta) :: rest ∧
        sout = proofTail.extract 240 proofTail.size ::
               encodeScriptNum (pack17 r9) :: encodeScriptNum (pack17 cl9) :: st9 ::
               encodeScriptNum (pack17 (EF3.mul (EF3.mul etaPow eta) eta)) ::
               encodeScriptNum (pack17 (EF3.add (EF3.add gkrAcc (EF3.mul vg etaPow)) (EF3.mul u (EF3.mul etaPow eta)))) ::
               (m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1 ++ m2v2Pack51EF3List rSc) ::
               (muN ++ m2v2Pack51EF3 mu') ::
               (sPa ++ m2v2Pack51EF3 s0 ++ m2v2Pack51EF3 s1) ::
               (rPr ++ m2v2Pack51EF3List rSc) ::
               encodeScriptNum (pack17 mu') :: encodeScriptNum (pack17 eta) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, hAlt, hFn, k0, k1, k2, k9, rounds, proofRem, bnd, proofTail, st, rPr, sPa, muN,
    r0, claim, etaPow, gkrAcc, muCur, eta, rCur, rest,
    hrLen1, hrCurLen, hrMaxP, hrMax51, hrPrMax, hsPaMax, hmuNMax, hrNextMax, hptSz,
    hstSz, hbndSz, hprEq, hr0C, hclC, hepC, haccC, hmuCurC, hetaC, hrCurC, hVal, hbndCan,
    hCheckEq, hSqz0, hSqz1, hSqz2, huC, hdeg9Can, hSqz9, rfl, rfl, rfl⟩
  subst altOut; subst fnOut
  have hlk10 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_5
  have hlk40 := m2v2B3FnLookup_of_hasBlob3Table htbl m2v2B3FnLookup_4
  have hSpecProps : (m2v2Gkr4Deg5RoundsSpec st claim rounds).1.size = 32 ∧
      (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.1.canonical ∧
      (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1.length = rounds.length ∧
      (∀ e ∈ (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1, e.canonical) := by
    have hG : ∀ (rs : List (ByteArray × Nat)) (s : ByteArray) (cl : EF3), s.size = 32 → cl.canonical →
        m2v2Gkr4Deg5Valid s rs →
        (m2v2Gkr4Deg5RoundsSpec s cl rs).1.size = 32 ∧
        (m2v2Gkr4Deg5RoundsSpec s cl rs).2.1.canonical ∧
        (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1.length = rs.length ∧
        (∀ e ∈ (m2v2Gkr4Deg5RoundsSpec s cl rs).2.2.1, e.canonical) := by
      intro rs; induction rs with
      | nil => intro s cl hs hcl _; exact ⟨hs, hcl, rfl, fun _ h => by simp [m2v2Gkr4Deg5RoundsSpec] at h⟩
      | cons hd tl ih =>
        rcases hd with ⟨p, k⟩; intro s cl _ _ ⟨_, _, hsq, hvt⟩
        have hrec := ih _ (m2v2Gkr4Deg5Eval cl (decodeEF3_24 (p.extract 0 24)) (decodeEF3_24 (p.extract 24 48))
          (decodeEF3_24 (p.extract 48 72)) (decodeEF3_24 (p.extract 72 96)) (decodeEF3_24 (p.extract 96 120))
          (sqzEfIter k (Sha256.sha256 (s ++ ByteArray.mk #[0x00] ++ p))).2)
          (b3_sqzEfIter_size k _) (sc_ef3_add_canon _ _) hvt
        unfold m2v2Gkr4Deg5RoundsSpec; dsimp only
        refine ⟨hrec.1, hrec.2.1, by rw [List.length_cons, List.length_cons, hrec.2.2.1], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact sqzEfIter_canonical k _ hsq
        · exact hrec.2.2.2 e he'
    exact hG rounds st claim hstSz hclC hVal
  have hBsCan : ∀ i < 9, ((m2v2DecodeEF3Slice bnd 0 9).getD i EF3.zero).canonical := fun i hi => by
    have hGet : ∀ j < 9, (m2v2DecodeEF3Slice bnd 0 9).getD j EF3.zero = decodeEF3_24 (bnd.extract (24 * j) (24 * (j + 1))) := by
      intro j hj; unfold m2v2DecodeEF3Slice
      simp only [List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, Nat.zero_add]
    rw [hGet i hi]; exact hbndCan i hi
  have hrScCan : ∀ e ∈ (r0 :: (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1), e.canonical := fun e he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact hr0C
    · exact hSpecProps.2.2.2 e he'
  apply rt_cast_cost (by omega : 1+((1+(703+(m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.2))+(1+(1+((1+(1801+101*rCur.length+47*(k0+k1+k2+k9+4)))+0)))) = 2509 + (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.2 + 101 * rCur.length + 47 * (k0 + k1 + k2 + k9 + 4))
  apply rt_smallInt 16 hact (by decide) rfl
  rw [m2v2_enc_small 16 (by decide) (by decide)]
  apply rt_invoke cert_m2v2_b3Fn5_LAYER_DEG5_BND hact (by decide) rfl hlk10 decode_m2v2B3FnBody_5
    ⟨hcfg, htbl, rfl, rounds, proofRem, bnd, proofTail, st, r0, claim, _,
     hrLen1, hrMaxP, hrMax51, hstSz, hr0C, hclC, hbndSz, hprEq, hVal, hbndCan, rfl, rfl, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b3_enc_21]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b3Fn4_LAYER_TRANSITION hact (by decide) rfl hlk40 decode_m2v2B3FnBody_4
    ⟨hcfg, htbl, rfl, 21, k0, k1, k2, k9,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 7 EF3.zero]).1,
     (m2v2Combine4Frac
       [(m2v2DecodeEF3Slice bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 2 EF3.zero,
        (m2v2DecodeEF3Slice bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 6 EF3.zero]
       [(m2v2DecodeEF3Slice bnd 0 9).getD 1 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 3 EF3.zero,
        (m2v2DecodeEF3Slice bnd 0 9).getD 5 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 7 EF3.zero]).2,
     muCur, (m2v2DecodeEF3Slice bnd 0 9).getD 8 EF3.zero,
     (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.1, etaPow, gkrAcc, eta,
     (m2v2DecodeEF3Slice bnd 0 9).getD 0 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 1 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 2 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 3 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 4 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 5 EF3.zero,
     (m2v2DecodeEF3Slice bnd 0 9).getD 6 EF3.zero, (m2v2DecodeEF3Slice bnd 0 9).getD 7 EF3.zero,
     rCur, r0 :: (m2v2Gkr4Deg5RoundsSpec st claim rounds).2.2.1, proofTail, bnd,
     (m2v2Gkr4Deg5RoundsSpec st claim rounds).1, rPr, sPa, muN, _, rest, alt,
     by decide, by omega, by rw [List.length_cons, hSpecProps.2.2.1]; omega, by omega,
     by rw [List.length_cons, hSpecProps.2.2.1]; omega, hsPaMax, hmuNMax, by rw [List.length_cons, hSpecProps.2.2.1]; omega, hptSz,
     hrCurC, hrScCan, sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, hmuCurC, hBsCan 8 (by decide),
     hSpecProps.2.1, hepC, haccC, hetaC,
     hBsCan 0 (by decide), hBsCan 1 (by decide), hBsCan 2 (by decide), hBsCan 3 (by decide),
     hBsCan 4 (by decide), hBsCan 5 (by decide), hBsCan 6 (by decide), hBsCan 7 (by decide),
     hSpecProps.1, hbndSz, hCheckEq, hSqz0, hSqz1, hSqz2, huC, hdeg9Can, hSqz9, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
