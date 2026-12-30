import CashVM.Plonky3D28CertPack

/-!
# Certified Plonky3 `d28-p2-1tx-cap5` AIR Constraint DAG Engine (Module C: 15 / 102)

Certifies all 14 DAG bytecode opcodes (`0x64..0x71`) and the generic DAG stream interpreter
`fn[88]` (`id=0x02`, `EXEC_DAG_STREAM`):

- `fn[47]` (`0x64`, `DAG_LOAD_EF3`)
- `fn[66]` (`0x65`, `DAG_LOAD_FP`)
- `fn[89]` (`0x66`, `DAG_CONST_U8`)
- `fn[80]` (`0x67`, `DAG_CONST_U64`)
- `fn[20]` (`0x68`, `DAG_ADD`)
- `fn[48]` (`0x69`, `DAG_SUB`)
- `fn[75]` (`0x6a`, `DAG_NEG`)
- `fn[99]` (`0x6b`, `DAG_MUL`)
- `fn[87]` (`0x6c`, `DAG_SCALE_U8`)
- `fn[76]` (`0x6d`, `DAG_SCALE_U64`)
- `fn[16]` (`0x6e`, `DAG_LOAD_ADD`)
- `fn[30]` (`0x6f`, `DAG_LOAD_SUB`)
- `fn[32]` (`0x70`, `DAG_LOAD_RSUB`)
- `fn[44]` (`0x71`, `DAG_LOAD_MUL`)
- `fn[88]` (`0x02`, `EXEC_DAG_STREAM`)

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
-/

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Shared 16-Op `DAG_LOAD_EF3` Prefix Lemma (Reused by `fn[47, 16, 30, 32, 44]`) -/

private theorem p3_dag_load_ef3_prefix
    (ops : Array Opcode) (hsz : 16 ≤ ops.size)
    (h0  : ops[0]'(by omega)  = .opSmallInt 1)
    (h1  : ops[1]'(by omega)  = .opSplit)
    (h2  : ops[2]'(by omega)  = .opToAltStack)
    (h3  : ops[3]'(by omega)  = .opBin2Num)
    (h4  : ops[4]'(by omega)  = .opSmallInt 3)
    (h5  : ops[5]'(by omega)  = .opMul)
    (h6  : ops[6]'(by omega)  = .opDepth)
    (h7  : ops[7]'(by omega)  = .opSwap)
    (h8  : ops[8]'(by omega)  = .opSub)
    (h9  : ops[9]'(by omega)  = .opDup)
    (h10 : ops[10]'(by omega) = .opPick)
    (h11 : ops[11]'(by omega) = .opOver)
    (h12 : ops[12]'(by omega) = .opPick)
    (h13 : ops[13]'(by omega) = .opRot)
    (h14 : ops[14]'(by omega) = .op1Sub)
    (h15 : ops[15]'(by omega) = .opPick)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (rem : ByteArray) (s : List ByteArray) (k : Nat) (c0 c1 c2 : ByteArray)
    (hrem : 1 ≤ rem.size) (hkEq : decodeScriptNum (rem.extract 0 1) = Int.ofNat k)
    (hkLt : k < 256 ^ 9) (hsLt : s.length < 256 ^ 9)
    (hdGe : 3 ≤ s.length + 1 - 3 * k) (h3kLe : 3 * k ≤ s.length + 1)
    (hc0 : s[s.length + 1 - 3 * k - 1]? = some c0)
    (hc1 : s[s.length + 1 - 3 * k - 2]? = some c1)
    (hc2 : s[s.length + 1 - 3 * k - 3]? = some c2) :
    RunsTo 16
      { ops := ops, ip := 0, codeSep := cs, stack := rem :: s, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := 16, codeSep := cs, stack := c2 :: c1 :: c0 :: s,
        altStack := rem.extract 1 rem.size :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let d : Nat := s.length + 1 - 3 * k
  have h1le : 1 ≤ rem.data.size := hrem
  have hb0sz : (rem.extract 0 1).data.size = 1 := by
    change (rem.extract 0 1).size = 1; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hfitK : FitsNum (Int.ofNat k) := fitsNum_small k (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                            omega)
  have hfit3k : FitsNum (Int.ofNat k * Int.ofNat 3) := by
    rw [show Int.ofNat k * Int.ofNat 3 = Int.ofNat (3 * k) from by
      change Int.ofNat (k * 3) = Int.ofNat (3 * k); rw [Nat.mul_comm]]
    exact fitsNum_small (3 * k) (by have : 3 * 256 ^ 9 < 256 ^ 10 := by decide
                                    omega)
  have hfitLen1 : FitsNum (Int.ofNat (s.length + 1)) := fitsNum_small _ (by
    have : 256 ^ 9 + 1 < 256 ^ 10 := by decide
    omega)
  have hdEq : Int.ofNat (s.length + 1) - Int.ofNat k * Int.ofNat 3 = Int.ofNat d := by
    change Int.ofNat (s.length + 1) - Int.ofNat (k * 3) = Int.ofNat d
    simp only [Int.ofNat_eq_natCast]; omega
  have hfitD : FitsNum (Int.ofNat d) := fitsNum_small d (by
    have : 256 ^ 9 + 1 < 256 ^ 10 := by decide
    omega)
  have hd1Eq : Int.ofNat d - 1 = Int.ofNat (d - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  have hfitD1 : FitsNum (Int.ofNat (d - 1)) := fitsNum_small (d - 1) (by
    have : 256 ^ 9 + 1 < 256 ^ 10 := by decide
    omega)
  have hp0 : (encodeScriptNum (Int.ofNat d) :: s)[d]? = some c0 := by
    rw [show d = (d - 1) + 1 from by omega]; exact hc0
  have hp1 : (c0 :: encodeScriptNum (Int.ofNat d) :: s)[d]? = some c1 := by
    rw [show d = (d - 2) + 2 from by omega]; exact hc1
  have hp2 : (c1 :: c0 :: s)[d - 1]? = some c2 := by
    rw [show d - 1 = (d - 3) + 2 from by omega]; exact hc2
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) = 16)
  apply rt_smallInt 1 hact (by omega) h0
  apply rt_split hcfg hact (by omega) h1 (fitsNum_small 1 (by decide)) h1le
  apply rt_toAlt hact (by omega) h2
  apply rt_bin2num hcfg hact (by omega) h3 (by omega) (by rw [hkEq]; exact hfitK)
  rw [hkEq]
  apply rt_smallInt 3 hact (by omega) h4
  apply rt_mul hcfg hact (by omega) h5 hfitK (fitsNum_small 3 (by decide)) hfit3k
  apply rt_depth hact (by omega) h6
  rw [List.length_cons]
  apply rt_swap hact (by omega) h7
  apply rt_sub hcfg hact (by omega) h8 hfitLen1 hfit3k (by rw [hdEq]; exact hfitD)
  rw [hdEq]
  apply rt_dup hact (by omega) h9
  apply rt_pick hcfg hact (by omega) h10 hfitD hp0
  apply rt_over hact (by omega) h11
  apply rt_pick hcfg hact (by omega) h12 hfitD hp1
  apply rt_rot hact (by omega) h13
  apply rt_1sub hcfg hact (by omega) h14 hfitD (by rw [hd1Eq]; exact hfitD1)
  rw [hd1Eq]
  apply rt_pick hcfg hact (by omega) h15 hfitD1 hp2
  exact runsTo_refl _

/-! ## Section 1: Load & Constant DAG Opcodes (`0x64..0x67`, 4 Functions) -/

/-- **Certified `fn[47]` (`id=0x64`, `DAG_LOAD_EF3`, 17 ops):** loads EF3 from bottom-up slot `k`. -/
theorem cert_p3_fn47 :
    FnSpec p3FnOps_47 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 17 ∧
      ∃ (rem : ByteArray) (s : List ByteArray) (k : Nat) (c0 c1 c2 : ByteArray),
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < 256 ^ 9 ∧ s.length < 256 ^ 9 ∧
        3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
        s[s.length + 1 - 3 * k - 1]? = some c0 ∧
        s[s.length + 1 - 3 * k - 2]? = some c1 ∧
        s[s.length + 1 - 3 * k - 3]? = some c2 ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: c2 :: c1 :: c0 :: s) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, s, k, c0, c1, c2, hrem, hkEq, hkLt, hsLt, hdGe, h3kLe, hc0, hc1, hc2, rfl, rfl⟩
  apply rt_cast_cost (by decide : 16 + (1 + 0) = 17)
  refine runsTo_trans (p3_dag_load_ef3_prefix p3FnOps_47 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact rem s k c0 c1 c2 hrem hkEq hkLt hsLt hdGe h3kLe hc0 hc1 hc2) ?_
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[66]` (`id=0x65`, `DAG_LOAD_FP`, 13 ops):** loads bottom-up Fp slot `k` promoted to EF3 `(v, 0, 0)`. -/
theorem cert_p3_fn66 :
    FnSpec p3FnOps_66 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 13 ∧
      ∃ (rem : ByteArray) (s : List ByteArray) (k : Nat) (v : ByteArray),
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < s.length ∧ s.length < 256 ^ 9 ∧
        s[s.length - 1 - k]? = some v ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: ByteArray.empty :: ByteArray.empty :: v :: s) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, s, k, v, hrem, hkEq, hkLt, hsLt, hv, rfl, rfl⟩
  have h1le : 1 ≤ rem.data.size := hrem
  have hb0sz : (rem.extract 0 1).data.size = 1 := by
    change (rem.extract 0 1).size = 1; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hfitK : FitsNum (Int.ofNat k) := fitsNum_small k (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                            omega)
  have hfitLen1 : FitsNum (Int.ofNat (s.length + 1)) := fitsNum_small _ (by have : 256 ^ 9 + 1 < 256 ^ 10 := by decide
                                                                            omega)
  have hsub1 : Int.ofNat (s.length + 1) - Int.ofNat 2 = Int.ofNat (s.length - 1) := by simp only [Int.ofNat_eq_natCast]; omega
  have hfitLenM1 : FitsNum (Int.ofNat (s.length - 1)) := fitsNum_small _ (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                                             omega)
  have hsub2 : Int.ofNat (s.length - 1) - Int.ofNat k = Int.ofNat (s.length - 1 - k) := by simp only [Int.ofNat_eq_natCast]; omega
  have hfitIdx : FitsNum (Int.ofNat (s.length - 1 - k)) := fitsNum_small _ (by have : 256 ^ 9 < 256 ^ 10 := by decide
                                                                               omega)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) = 13)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) h1le
  apply rt_toAlt hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by omega) (by rw [hkEq]; exact hfitK)
  rw [hkEq]
  apply rt_depth hact (by decide) rfl
  rw [List.length_cons]
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitLen1 (fitsNum_small 2 (by decide)) (by rw [hsub1]; exact hfitLenM1)
  rw [hsub1]
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitLenM1 hfitK (by rw [hsub2]; exact hfitIdx)
  rw [hsub2]
  apply rt_pick hcfg hact (by decide) rfl hfitIdx hv
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[89]` (`id=0x66`, `DAG_CONST_U8`, 7 ops):** pushes 1-byte constant promoted to EF3 `(c, 0, 0)`. -/
theorem cert_p3_fn89 :
    FnSpec p3FnOps_89 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 7 ∧
      ∃ (rem : ByteArray) (s : List ByteArray),
        1 ≤ rem.size ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: ByteArray.empty :: ByteArray.empty ::
          encodeScriptNum (decodeScriptNum (rem.extract 0 1)) :: s) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, s, hrem, rfl, rfl⟩
  have hb0sz : (rem.extract 0 1).data.size = 1 := by
    change (rem.extract 0 1).size = 1; rw [ba_size_extract _ _ _ (by decide)]; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) hrem
  apply rt_toAlt hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by omega) (p3_fits_decode_le100 _ (by omega))
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[80]` (`id=0x67`, `DAG_CONST_U64`, 9 ops):** pushes 8-byte unsigned u64 constant promoted to EF3 `(c, 0, 0)`. -/
theorem cert_p3_fn80 :
    FnSpec p3FnOps_80 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 9 ∧
      ∃ (rem : ByteArray) (s : List ByteArray),
        8 ≤ rem.size ∧
        sin = rem :: s ∧
        sout = rem.extract 8 rem.size :: ByteArray.empty :: ByteArray.empty ::
          encodeScriptNum (decodeScriptNum (rem.extract 0 8 ++ ByteArray.mk #[0])) :: s) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, s, hrem, rfl, rfl⟩
  have hb0sz : (rem.extract 0 8).data.size = 8 := by
    change (rem.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hcatsz : (rem.extract 0 8 ++ ByteArray.mk #[0]).data.size = 9 := by
    rw [ba_data_append, Array.size_append, hb0sz]; decide
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) = 9)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hrem
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by omega)
  apply rt_bin2num hcfg hact (by decide) rfl (by omega) (p3_fits_decode_le100 _ (by omega))
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 2: Arithmetic & Scaling DAG Opcodes (`0x68..0x6d`, 6 Functions) -/

/-- **Certified `fn[20]` (`id=0x68`, `DAG_ADD`, 23 ops):** computes `P3EF3.add a b` under stream `rem`. -/
theorem cert_p3_fn20 :
    FnSpec p3FnOps_20 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 23 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 + b.c0) ∧ 0 ≤ a.c0 + b.c0 ∧
        FitsNum (a.c1 + b.c1) ∧ 0 ≤ a.c1 + b.c1 ∧
        FitsNum (a.c2 + b.c2) ∧ 0 ≤ a.c2 + b.c2 ∧
        sin = rem :: pushP3EF3 b (pushP3EF3 a r) ∧
        sout = rem :: pushP3EF3 (P3EF3.add a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, a, b, r, ha0, ha1, ha2, hb0, hb1, hb2, hs0, hn0, hs1, hn1, hs2, hn2, rfl, rfl⟩
  unfold pushP3EF3 P3EF3.add
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) = 23)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c0) (r' := encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha0 hb0 hs0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs0 hn0
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c1) (r' := encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha1 hb1 hs1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs1 hn1
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c2) (r' := encodeScriptNum a.c2 :: encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha2 hb2 hs2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs2 hn2
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[48]` (`id=0x69`, `DAG_SUB`, 35 steps):** computes `P3EF3.sub a b` under stream `rem`. -/
theorem cert_p3_fn48 :
    FnSpec p3FnOps_48 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 35 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 - b.c0) ∧ FitsNum (a.c0 - b.c0 + 2 * P) ∧ 0 ≤ a.c0 - b.c0 + 2 * P ∧
        FitsNum (a.c1 - b.c1) ∧ FitsNum (a.c1 - b.c1 + 2 * P) ∧ 0 ≤ a.c1 - b.c1 + 2 * P ∧
        FitsNum (a.c2 - b.c2) ∧ FitsNum (a.c2 - b.c2 + 2 * P) ∧ 0 ≤ a.c2 - b.c2 + 2 * P ∧
        sin = rem :: pushP3EF3 b (pushP3EF3 a r) ∧
        sout = rem :: pushP3EF3 (P3EF3.sub a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, b, r, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd0p, hn0, hd1, hd1p, hn1, hd2, hd2p, hn2, rfl, rfl⟩
  have h6 : encodeScriptNum (Int.ofNat 6) = p3FnId_39 :=
    encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold pushP3EF3 P3EF3.sub
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + 0)))))))))))))))) = 35)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c0, b.c0,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      by decide, rfl, ha0, hb0, hd0, hd0p, hn0, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c1, b.c1,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r,
      by decide, rfl, ha1, hb1, hd1, hd1p, hn1, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c2, b.c2,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: r,
      by decide, rfl, ha2, hb2, hd2, hd2p, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[75]` (`id=0x6a`, `DAG_NEG`, 32 steps):** computes `P3EF3.neg a` under stream `rem`. -/
theorem cert_p3_fn75 :
    FnSpec p3FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 32 ∧
      ∃ (rem : ByteArray) (a : P3EF3) (r : List ByteArray),
        FitsNum a.c0 ∧ FitsNum (2 * P - a.c0) ∧ 0 ≤ 2 * P - a.c0 ∧
        FitsNum a.c1 ∧ FitsNum (2 * P - a.c1) ∧ 0 ≤ 2 * P - a.c1 ∧
        FitsNum a.c2 ∧ FitsNum (2 * P - a.c2) ∧ 0 ≤ 2 * P - a.c2 ∧
        sin = rem :: pushP3EF3 a r ∧
        sout = rem :: pushP3EF3 (P3EF3.neg a) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, r, h0, hp0, hn0, h1, hp1, hn1, h2, hp2, hn2, rfl, rfl⟩
  unfold pushP3EF3 P3EF3.neg
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 8 + (1 + (1 + 8 + (1 + (1 + 8 + (1 + 0))))))) = 32)
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) p3FnId_55 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn55 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_55) decode_p3FnBody_55
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c0, encodeScriptNum a.c2, encodeScriptNum a.c1, r, h0, hp0, hn0, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_55 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn55 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_55) decode_p3FnBody_55
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c1, encodeScriptNum ((2 * P - a.c0) % P), encodeScriptNum a.c2, r, h1, hp1, hn1, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_55 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn55 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_55) decode_p3FnBody_55
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c2, encodeScriptNum ((2 * P - a.c1) % P), encodeScriptNum ((2 * P - a.c0) % P), r, h2, hp2, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[99]` (`id=0x6b`, `DAG_MUL`, 67 steps):** computes `P3EF3.mul a b` under stream `rem`. -/
theorem cert_p3_fn99 :
    FnSpec p3FnOps_99 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 67 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = rem :: pushP3EF3 b (pushP3EF3 a r) ∧
        sout = rem :: pushP3EF3 (P3EF3.mul a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, b, r, ha, hb, rfl, rfl⟩
  have h1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
    encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 63 + (1 + 0))) = 67)
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  rw [h1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[87]` (`id=0x6c`, `DAG_SCALE_U8`, 27 steps):** scales `a : P3EF3` by 1-byte immediate `s`. -/
theorem cert_p3_fn87 :
    FnSpec p3FnOps_87 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 27 ∧
      ∃ (rem : ByteArray) (a : P3EF3) (r : List ByteArray),
        let s := decodeScriptNum (rem.extract 0 1)
        1 ≤ rem.size ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum (a.c0 * s) ∧ 0 ≤ a.c0 * s ∧
        FitsNum (a.c1 * s) ∧ 0 ≤ a.c1 * s ∧
        FitsNum (a.c2 * s) ∧ 0 ≤ a.c2 * s ∧
        sin = rem :: pushP3EF3 a r ∧
        sout = rem.extract 1 rem.size :: pushP3EF3 (P3EF3.scale a s) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, r, hrem, h0, h1, h2, hm0, hn0, hm1, hn1, hm2, hn2, rfl, rfl⟩
  have hb0sz : (rem.extract 0 1).data.size = 1 := by
    change (rem.extract 0 1).size = 1; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hfitS : FitsNum (decodeScriptNum (rem.extract 0 1)) := p3_fits_decode_le100 _ (by omega)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + 0)))))) = 27)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) hrem
  apply rt_toAlt hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by omega) hfitS
  apply rt_push (.direct 1) p3FnId_23 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn23 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_23) decode_p3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, a, decodeScriptNum (rem.extract 0 1), r, h0, h1, h2, hfitS, hm0, hm1, hm2, hn0, hn1, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[76]` (`id=0x6d`, `DAG_SCALE_U64`, 29 steps):** scales `a : P3EF3` by 8-byte unsigned immediate `s`. -/
theorem cert_p3_fn76 :
    FnSpec p3FnOps_76 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 29 ∧
      ∃ (rem : ByteArray) (a : P3EF3) (r : List ByteArray),
        let s := decodeScriptNum (rem.extract 0 8 ++ ByteArray.mk #[0])
        8 ≤ rem.size ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum (a.c0 * s) ∧ 0 ≤ a.c0 * s ∧
        FitsNum (a.c1 * s) ∧ 0 ≤ a.c1 * s ∧
        FitsNum (a.c2 * s) ∧ 0 ≤ a.c2 * s ∧
        sin = rem :: pushP3EF3 a r ∧
        sout = rem.extract 8 rem.size :: pushP3EF3 (P3EF3.scale a s) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, r, hrem, h0, h1, h2, hm0, hn0, hm1, hn1, hm2, hn2, rfl, rfl⟩
  have hb0sz : (rem.extract 0 8).data.size = 8 := by
    change (rem.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hcatsz : (rem.extract 0 8 ++ ByteArray.mk #[0]).data.size = 9 := by
    rw [ba_data_append, Array.size_append, hb0sz]; decide
  have hfitS : FitsNum (decodeScriptNum (rem.extract 0 8 ++ ByteArray.mk #[0])) := p3_fits_decode_le100 _ (by omega)
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + 0)))))))) = 29)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hrem
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by omega)
  apply rt_bin2num hcfg hact (by decide) rfl (by omega) hfitS
  apply rt_push (.direct 1) p3FnId_23 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_p3_fn23 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_23) decode_p3FnBody_23
    ⟨hcfg, rfl, rfl, rfl, a, decodeScriptNum (rem.extract 0 8 ++ ByteArray.mk #[0]), r,
      h0, h1, h2, hfitS, hm0, hm1, hm2, hn0, hn1, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 3: Fused Load + Arithmetic DAG Opcodes (`0x6e..0x71`, 4 Functions) -/

/-- **Certified `fn[16]` (`id=0x6e`, `DAG_LOAD_ADD`, 38 ops):** loads EF3 slot `k` (`b`) and computes `P3EF3.add a b`. -/
theorem cert_p3_fn16 :
    FnSpec p3FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧ cost = 38 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray) (k : Nat),
        let s := pushP3EF3 a r
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < 256 ^ 9 ∧ s.length < 256 ^ 9 ∧
        3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
        s[s.length + 1 - 3 * k - 1]? = some (encodeScriptNum b.c0) ∧
        s[s.length + 1 - 3 * k - 2]? = some (encodeScriptNum b.c1) ∧
        s[s.length + 1 - 3 * k - 3]? = some (encodeScriptNum b.c2) ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 + b.c0) ∧ 0 ≤ a.c0 + b.c0 ∧
        FitsNum (a.c1 + b.c1) ∧ 0 ≤ a.c1 + b.c1 ∧
        FitsNum (a.c2 + b.c2) ∧ 0 ≤ a.c2 + b.c2 ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: pushP3EF3 (P3EF3.add a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, rem, a, b, r, k, hrem, hkEq, hkLt, hsLt, hdGe, h3kLe,
    hc0, hc1, hc2, ha0, ha1, ha2, hb0, hb1, hb2, hs0, hn0, hs1, hn1, hs2, hn2, rfl, rfl⟩
  apply rt_cast_cost (by decide : 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) = 38)
  refine runsTo_trans (p3_dag_load_ef3_prefix p3FnOps_16 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact rem (pushP3EF3 a r) k
    (encodeScriptNum b.c0) (encodeScriptNum b.c1) (encodeScriptNum b.c2)
    hrem hkEq hkLt hsLt hdGe h3kLe hc0 hc1 hc2) ?_
  unfold pushP3EF3 P3EF3.add
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c0) (r' := encodeScriptNum a.c0 :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha0 hb0 hs0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs0 hn0
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c1) (r' := encodeScriptNum a.c1 :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha1 hb1 hs1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs1 hn1
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum b.c2) (r' := encodeScriptNum a.c2 :: encodeScriptNum ((a.c1 + b.c1) % P) :: encodeScriptNum ((a.c0 + b.c0) % P) :: r) rfl
  apply rt_add hcfg hact (by decide) rfl ha2 hb2 hs2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3_enc_P]
  apply rt_modP hcfg hact (by decide) rfl hs2 hn2
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[30]` (`id=0x6f`, `DAG_LOAD_SUB`, 50 steps):** loads EF3 slot `k` (`b`) and computes `P3EF3.sub a b`. -/
theorem cert_p3_fn30 :
    FnSpec p3FnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 50 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray) (k : Nat),
        let s := pushP3EF3 a r
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < 256 ^ 9 ∧ s.length < 256 ^ 9 ∧
        3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
        s[s.length + 1 - 3 * k - 1]? = some (encodeScriptNum b.c0) ∧
        s[s.length + 1 - 3 * k - 2]? = some (encodeScriptNum b.c1) ∧
        s[s.length + 1 - 3 * k - 3]? = some (encodeScriptNum b.c2) ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (a.c0 - b.c0) ∧ FitsNum (a.c0 - b.c0 + 2 * P) ∧ 0 ≤ a.c0 - b.c0 + 2 * P ∧
        FitsNum (a.c1 - b.c1) ∧ FitsNum (a.c1 - b.c1 + 2 * P) ∧ 0 ≤ a.c1 - b.c1 + 2 * P ∧
        FitsNum (a.c2 - b.c2) ∧ FitsNum (a.c2 - b.c2 + 2 * P) ∧ 0 ≤ a.c2 - b.c2 + 2 * P ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: pushP3EF3 (P3EF3.sub a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, b, r, k, hrem, hkEq, hkLt, hsLt, hdGe, h3kLe,
    hc0, hc1, hc2, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd0p, hn0, hd1, hd1p, hn1, hd2, hd2p, hn2, rfl, rfl⟩
  have h6 : encodeScriptNum (Int.ofNat 6) = p3FnId_39 :=
    encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (by decide : 16 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 6 + (1 + 0)))))))))))))))) = 50)
  refine runsTo_trans (p3_dag_load_ef3_prefix p3FnOps_30 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact rem (pushP3EF3 a r) k
    (encodeScriptNum b.c0) (encodeScriptNum b.c1) (encodeScriptNum b.c2)
    hrem hkEq hkLt hsLt hdGe h3kLe hc0 hc1 hc2) ?_
  unfold pushP3EF3 P3EF3.sub
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 5 (by decide))
    (item := encodeScriptNum a.c0) (r' := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c0, b.c0,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      by decide, rfl, ha0, hb0, hd0, hd0p, hn0, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide))
    (item := encodeScriptNum a.c1) (r' := encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c1, b.c1,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: r,
      encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r,
      by decide, rfl, ha1, hb1, hd1, hd1p, hn1, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide))
    (item := encodeScriptNum a.c2) (r' := encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, a.c2, b.c2,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: encodeScriptNum b.c2 :: r,
      encodeScriptNum (fpSub2P a.c1 b.c1) :: encodeScriptNum (fpSub2P a.c0 b.c0) :: r,
      by decide, rfl, ha2, hb2, hd2, hd2p, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[32]` (`id=0x70`, `DAG_LOAD_RSUB`, 47 steps):** loads EF3 slot `k` (`b`) and computes `P3EF3.sub b a`. -/
theorem cert_p3_fn32 :
    FnSpec p3FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 47 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray) (k : Nat),
        let s := pushP3EF3 a r
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < 256 ^ 9 ∧ s.length < 256 ^ 9 ∧
        3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
        s[s.length + 1 - 3 * k - 1]? = some (encodeScriptNum b.c0) ∧
        s[s.length + 1 - 3 * k - 2]? = some (encodeScriptNum b.c1) ∧
        s[s.length + 1 - 3 * k - 3]? = some (encodeScriptNum b.c2) ∧
        FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 ∧
        FitsNum b.c0 ∧ FitsNum b.c1 ∧ FitsNum b.c2 ∧
        FitsNum (b.c0 - a.c0) ∧ FitsNum (b.c0 - a.c0 + 2 * P) ∧ 0 ≤ b.c0 - a.c0 + 2 * P ∧
        FitsNum (b.c1 - a.c1) ∧ FitsNum (b.c1 - a.c1 + 2 * P) ∧ 0 ≤ b.c1 - a.c1 + 2 * P ∧
        FitsNum (b.c2 - a.c2) ∧ FitsNum (b.c2 - a.c2 + 2 * P) ∧ 0 ≤ b.c2 - a.c2 + 2 * P ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: pushP3EF3 (P3EF3.sub b a) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, b, r, k, hrem, hkEq, hkLt, hsLt, hdGe, h3kLe,
    hc0, hc1, hc2, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd0p, hn0, hd1, hd1p, hn1, hd2, hd2p, hn2, rfl, rfl⟩
  have h6 : encodeScriptNum (Int.ofNat 6) = p3FnId_39 :=
    encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (by decide : 16 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + 6 + (1 + 0))))))))))))) = 47)
  refine runsTo_trans (p3_dag_load_ef3_prefix p3FnOps_32 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact rem (pushP3EF3 a r) k
    (encodeScriptNum b.c0) (encodeScriptNum b.c1) (encodeScriptNum b.c2)
    hrem hkEq hkLt hsLt hdGe h3kLe hc0 hc1 hc2) ?_
  unfold pushP3EF3 P3EF3.sub
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 4, b.c0, a.c0,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: r,
      encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      by decide, rfl, hb0, ha0, hd0, hd0p, hn0, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 3, b.c1, a.c1,
      encodeScriptNum (fpSub2P b.c0 a.c0) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: r,
      encodeScriptNum (fpSub2P b.c0 a.c0) :: encodeScriptNum b.c2 :: encodeScriptNum a.c2 :: r,
      by decide, rfl, hb1, ha1, hd1, hd1p, hn1, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  rw [h6]
  apply rt_invoke cert_p3_fn39 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_39) decode_p3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, 2, b.c2, a.c2,
      encodeScriptNum (fpSub2P b.c1 a.c1) :: encodeScriptNum (fpSub2P b.c0 a.c0) :: encodeScriptNum a.c2 :: r,
      encodeScriptNum (fpSub2P b.c1 a.c1) :: encodeScriptNum (fpSub2P b.c0 a.c0) :: r,
      by decide, rfl, hb2, ha2, hd2, hd2p, hn2, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `fn[44]` (`id=0x71`, `DAG_LOAD_MUL`, 82 steps):** loads EF3 slot `k` (`b`) and computes `P3EF3.mul a b`. -/
theorem cert_p3_fn44 :
    FnSpec p3FnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 82 ∧
      ∃ (rem : ByteArray) (a b : P3EF3) (r : List ByteArray) (k : Nat),
        let s := pushP3EF3 a r
        1 ≤ rem.size ∧ decodeScriptNum (rem.extract 0 1) = Int.ofNat k ∧
        k < 256 ^ 9 ∧ s.length < 256 ^ 9 ∧
        3 ≤ s.length + 1 - 3 * k ∧ 3 * k ≤ s.length + 1 ∧
        s[s.length + 1 - 3 * k - 1]? = some (encodeScriptNum b.c0) ∧
        s[s.length + 1 - 3 * k - 2]? = some (encodeScriptNum b.c1) ∧
        s[s.length + 1 - 3 * k - 3]? = some (encodeScriptNum b.c2) ∧
        a.canonical ∧ b.canonical ∧
        sin = rem :: s ∧
        sout = rem.extract 1 rem.size :: pushP3EF3 (P3EF3.mul a b) r) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, rem, a, b, r, k, hrem, hkEq, hkLt, hsLt, hdGe, h3kLe,
    hc0, hc1, hc2, ha, hb, rfl, rfl⟩
  have h1 : encodeScriptNum (Int.ofNat 1) = p3FnId_12 :=
    encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  apply rt_cast_cost (by decide : 16 + (1 + (1 + 63 + (1 + 0))) = 82)
  refine runsTo_trans (p3_dag_load_ef3_prefix p3FnOps_44 (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    tx idx cfg hcfg fnOut altOut cs ctrl hact rem (pushP3EF3 a r) k
    (encodeScriptNum b.c0) (encodeScriptNum b.c1) (encodeScriptNum b.c2)
    hrem hkEq hkLt hsLt hdGe h3kLe hc0 hc1 hc2) ?_
  apply rt_smallInt 1 hact (by decide) rfl
  rw [h1]
  apply rt_invoke cert_p3_fn12 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_12) decode_p3FnBody_12
    ⟨hcfg, rfl, rfl, rfl, a, b, r, ha, hb, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-! ## Section 4: Generic DAG Stream Interpreter (`fn[88]`, `id=0x02`) -/

/-- One certified DAG instruction dispatch inside `fn[88]`: pops 1-byte opcode id from `stream`,
    resolves it in `fnTable`, decodes its body, and executes its certified `FnSpec` cleanly. -/
def P3DagDispatch (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray)
    (stream : ByteArray) (sIn : List ByteArray)
    (remOut : ByteArray) (sOut : List ByteArray) (opCost : Nat) : Prop :=
  1 ≤ stream.size ∧
  ∃ (bodyBytes : ByteArray) (bodyOps : Array Opcode)
    (spec : Tx → Nat → VmConfig → List (ByteArray × ByteArray) →
            List ByteArray → List ByteArray → Nat →
            List ByteArray → List ByteArray → List (ByteArray × ByteArray) → Prop),
    FnSpec bodyOps spec ∧
    fnLookup fn (stream.extract 0 1) = some bodyBytes ∧
    decodeBytecode bodyBytes = some bodyOps ∧
    spec tx idx cfg fn (stream.extract 1 stream.size :: sIn) alt opCost (remOut :: sOut) alt fn

/-- Certified multi-step DAG bytecode stream execution ending with empty stream. -/
inductive P3DagStreamRun (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) :
    ByteArray → List ByteArray → List ByteArray → Nat → Prop where
  | last (stream : ByteArray) (sIn sOut : List ByteArray) (opCost : Nat)
      (hd : P3DagDispatch tx idx cfg fn alt stream sIn ByteArray.empty sOut opCost) :
      P3DagStreamRun tx idx cfg fn alt stream sIn sOut (7 + opCost)
  | step (stream remMid : ByteArray) (sIn sMid sOut : List ByteArray) (opCost restCost : Nat)
      (hRemPos : 1 ≤ remMid.size) (hRemLt : remMid.size < 256 ^ 10)
      (hd : P3DagDispatch tx idx cfg fn alt stream sIn remMid sMid opCost)
      (hRest : P3DagStreamRun tx idx cfg fn alt remMid sMid sOut restCost) :
      P3DagStreamRun tx idx cfg fn alt stream sIn sOut (7 + opCost + restCost)

private theorem p3_fn88_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    {stream : ByteArray} {sIn sOut : List ByteArray} {loopCost : Nat}
    (hrun : P3DagStreamRun tx idx cfg fn alt stream sIn sOut loopCost) :
    RunsTo loopCost
      { ops := p3FnOps_88, ip := 1, codeSep := cs,
        stack := stream :: sIn, altStack := alt,
        controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_88, ip := 8, codeSep := cs,
        stack := ByteArray.empty :: sOut, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 0 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction hrun with
  | last stream sIn sOut opCost hd =>
    rcases hd with ⟨hNonEmpty, bodyBytes, bodyOps, spec, hCert, hLookup, hDecode, hPre⟩
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + opCost + (1 + (1 + 1))))) = 7 + opCost)
    apply rt_smallInt 1 hact1 (by decide) rfl
    apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 1 (by decide)) hNonEmpty
    apply rt_swap hact1 (by decide) rfl
    apply rt_invoke hCert hact1 (by decide) rfl hLookup hDecode hPre
    apply rt_size hact1 (by decide) rfl
    rw [show ByteArray.empty.data.size = 0 from rfl]
    apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small 0 (by decide))
    exact runsTo_until_exit
      { ops := p3FnOps_88, ip := 7, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: ByteArray.empty :: sOut,
        altStack := alt, controlStack := .loop 0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl p3_not_zero_toBool
  | step stream remMid sIn sMid sOut opCost restCost hRemPos hRemLt hd _ ih =>
    rcases hd with ⟨hNonEmpty, bodyBytes, bodyOps, spec, hCert, hLookup, hDecode, hPre⟩
    change 1 ≤ remMid.data.size at hRemPos
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + opCost + (1 + (1 + (1 + restCost)))))) = 7 + opCost + restCost)
    apply rt_smallInt 1 hact1 (by decide) rfl
    apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 1 (by decide)) hNonEmpty
    apply rt_swap hact1 (by decide) rfl
    apply rt_invoke hCert hact1 (by decide) rfl hLookup hDecode hPre
    apply rt_size hact1 (by decide) rfl
    apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small remMid.data.size hRemLt)
    have hcont := runsTo_until_continue
      { ops := p3FnOps_88, ip := 7, codeSep := cs,
        stack := encodeScriptNum (if (Int.ofNat remMid.data.size == 0) = true then 1 else 0) :: remMid :: sMid,
        altStack := alt, controlStack := .loop 0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      0 ctrl _ _ rfl hact (by dsimp; decide) rfl rfl rfl (by
        rw [show remMid.data.size = (remMid.data.size - 1) + 1 from by omega]
        exact p3_not_succ_toBool (remMid.data.size - 1))
    apply runsTo_trans hcont
    dsimp only
    exact ih

/-- **Certified `fn[88]` (`id=0x02`, `EXEC_DAG_STREAM`, `2 + loopCost` steps):** executes any
    certified DAG bytecode stream (`0x64..0x71`) until exhaustion and drops the empty stream. -/
theorem cert_p3_fn88 :
    FnSpec p3FnOps_88 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (stream : ByteArray) (sIn sOut : List ByteArray) (loopCost : Nat),
        P3DagStreamRun tx idx cfg fn alt stream sIn sOut loopCost ∧
        cost = 2 + loopCost ∧
        sin = stream :: sIn ∧
        sout = sOut) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, stream, sIn, sOut, loopCost, hrun, rfl, rfl, rfl⟩
  apply rt_cast_cost (by omega : 1 + (loopCost + (1 + 0)) = 2 + loopCost)
  have hbeg := runsTo_begin
    { ops := p3FnOps_88, ip := 0, codeSep := cs,
      stack := stream :: sIn, altStack := altOut,
      controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp; decide) rfl
  apply runsTo_trans hbeg
  dsimp only
  apply runsTo_trans (p3_fn88_loop tx idx cfg hcfg fnOut altOut cs ctrl hact hrun)
  apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
