import CashVM.WhirM2Blake3Spec

/-!
# CashVM.WhirM2Blake3CertCore — Core Primitives, Packed-17B EF3 & Levels 0–1 (83 / 132)

Certifies:
1. Explicit algebraic & bidirectional CashVM Hoare specifications for core new primitives:
   - `fn69` (`MUL_MOD_P`), `fn67` (`PACK17_3`)
   - `fn108` (`ADD_PK`), `fn107` (`SUB_PK`), `fn109` (`ONE_M_PK`)
   - `fn110` (`UNP_EF_PK17`) **including bidirectional `cert_m2_fn110_UNP_EF_PK17_iff`**
     (proving rejection of ANY non-canonical limb `≥ P`)
2. Full compositional verified oracle tower for DAG Levels 0 and 1:
   - `m2OracleL0` (`m2OracleL0_sound`) — all 46 non-`fn127` Level-0 functions
   - `m2OracleL1` (`m2OracleL1_sound`) — all 37 Level-1 functions
   - Complete `FnSpec` certification theorems for all 21 new Level-0 functions and
     all 28 new Level-1 functions (bringing total certified functions to **83 / 132**).

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Cert

open CashVM CashVM.Hoare CashVM.HoareStep
open CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirM2Blake3Bytes CashVM.WhirM2Blake3Decode
open CashVM.WhirM2Blake3SlExec CashVM.WhirM2Blake3Spec

/-! ## Section 1: Explicit Algebraic & Bidirectional Core Primitive Certifications -/

private theorem m2_encode_136 :
    ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) :=
  encodeScriptNum_136.symm

private theorem m2_encode_P :
    ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  encodeScriptNum_pGoldilocks.symm

private theorem m2_P_val : P = 18446744069414584321 := rfl

private theorem m2_B136_val : B136 = Int.ofNat (256 ^ 17) := by
  have h : 256 ^ 17 = 2 ^ 136 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  change Int.ofNat (2 ^ 136) = Int.ofNat (256 ^ 17)
  rw [h]

private theorem m2_two_pow_136_nat : Int.ofNat (2 ^ 136) = B136 := rfl

private theorem m2_fitsNum_of_natAbs_lt (z : Int) (k : Nat) (hk : k ≤ 99) (h : z.natAbs < 256 ^ k) :
    FitsNum z :=
  fitsNum_of_natAbs_lt z k (by omega) h

private theorem m2_fitsNum_nonneg_lt (z : Int) (k : Nat) (hk : k ≤ 99) (h0 : 0 ≤ z)
    (hlt : z < Int.ofNat (256 ^ k)) : FitsNum z := by
  apply fitsNum_of_natAbs_lt z k (by omega)
  cases z with
  | ofNat n => exact Int.ofNat_lt.mp hlt
  | negSucc n => omega

private theorem m2_pow256_lt (a b : Nat) (h : a < b) : Int.ofNat (256 ^ a) < Int.ofNat (256 ^ b) :=
  Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by omega : 1 < 256) h)

private theorem m2_pow256_le (a b : Nat) (h : a ≤ b) : Int.ofNat (256 ^ a) ≤ Int.ofNat (256 ^ b) :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega : 0 < 256) h)

private theorem m2_pow256_mul (a b : Nat) :
    Int.ofNat (256 ^ a) * Int.ofNat (256 ^ b) = Int.ofNat (256 ^ (a + b)) := by
  change Int.ofNat (256 ^ a * 256 ^ b) = Int.ofNat (256 ^ (a + b))
  rw [← Nat.pow_add]

private theorem m2_pow256_pos (a : Nat) : (0 : Int) < Int.ofNat (256 ^ a) :=
  Int.ofNat_lt.mpr (Nat.pow_pos (by omega : 0 < 256))

private theorem m2_two_mul_pow256_lt (a : Nat) :
    2 * Int.ofNat (256 ^ a) < Int.ofNat (256 ^ (a + 1)) := by
  have h1 : 256 ^ (a + 1) = 256 ^ a * 256 := Nat.pow_succ 256 a
  have hpos : 0 < 256 ^ a := Nat.pow_pos (by omega)
  have h2 : 2 * 256 ^ a < 256 ^ (a + 1) := by omega
  change Int.ofNat (2 * 256 ^ a) < Int.ofNat (256 ^ (a + 1))
  exact Int.ofNat_lt.mpr h2

private theorem m2_three_mul_pow256_lt (a : Nat) :
    3 * Int.ofNat (256 ^ a) < Int.ofNat (256 ^ (a + 1)) := by
  have h1 : 256 ^ (a + 1) = 256 ^ a * 256 := Nat.pow_succ 256 a
  have hpos : 0 < 256 ^ a := Nat.pow_pos (by omega)
  have h2 : 3 * 256 ^ a < 256 ^ (a + 1) := by omega
  change Int.ofNat (3 * 256 ^ a) < Int.ofNat (256 ^ (a + 1))
  exact Int.ofNat_lt.mpr h2

private theorem m2_decode_u64_bounds (x : ByteArray) (hx : x.size = 8) :
    0 ≤ decodeScriptNum (x ++ ByteArray.mk #[0x00]) ∧
    decodeScriptNum (x ++ ByteArray.mk #[0x00]) < Int.ofNat (256 ^ 8) := by
  rw [decodeScriptNum_append_zeroByte x]
  have hlt := decodeNatLE_lt_256_pow x.data.toList
  have hlen : x.data.toList.length = 8 := hx
  rw [hlen] at hlt
  exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr hlt⟩

private theorem m2_P_lt_pow256_9 : P < Int.ofNat (256 ^ 9) := by rw [m2_P_val]; decide

private theorem m2_two_P_lt_B136 : 2 * P < B136 := by
  have h1 : 2 * P < 2 * Int.ofNat (256 ^ 9) := by have := m2_P_lt_pow256_9; omega
  have h2 : 2 * Int.ofNat (256 ^ 9) < Int.ofNat (256 ^ 10) := m2_two_mul_pow256_lt 9
  have h3 := m2_pow256_le 10 17 (by omega)
  rw [m2_B136_val]; omega

private theorem m2_fits_packed {x : EF3}
    (h0 : 0 ≤ x.c0 ∧ x.c0 ≤ 2 * P) (h1 : 0 ≤ x.c1 ∧ x.c1 ≤ 2 * P) (h2 : 0 ≤ x.c2 ∧ x.c2 ≤ 2 * P) :
    0 ≤ pack17 x ∧ pack17 x < Int.ofNat (256 ^ 52) := by
  have hP2 := m2_two_P_lt_B136
  have hBpos : (0 : Int) < B136 := by rw [m2_B136_val]; exact m2_pow256_pos 17
  unfold pack17 B272
  have g1 : 0 ≤ x.c1 * B136 := Int.mul_nonneg h1.1 (by omega)
  have g2 : 0 ≤ x.c2 * (B136 * B136) := Int.mul_nonneg h2.1 (Int.mul_nonneg (by omega) (by omega))
  have u1 : x.c1 * B136 ≤ B136 * B136 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have u2 : x.c2 * (B136 * B136) ≤ B136 * (B136 * B136) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) (by omega))
  have u3 : B136 + B136 * B136 + B136 * (B136 * B136) < Int.ofNat (256 ^ 52) := by
    rw [m2_B136_val, m2_pow256_mul 17 17, m2_pow256_mul 17 34]
    have h17 := m2_pow256_le 17 51 (by omega)
    have h34 := m2_pow256_le 34 51 (by omega)
    have h51 : 3 * Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 52) := m2_three_mul_pow256_lt 51
    change Int.ofNat (256 ^ 17) + Int.ofNat (256 ^ 34) + Int.ofNat (256 ^ 51) < Int.ofNat (256 ^ 52)
    omega
  exact ⟨by omega, by omega⟩

/-- `fn69` (`id=0x13`, `MUL_MOD_P`, 3 ops): `(a * b) % P` for non-negative bounded integers. -/
theorem cert_m2_fn69_MUL_MOD_P :
    FnSpec m2FnOps_69 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 3 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : Int) (rest : List ByteArray),
        0 ≤ a ∧ a < Int.ofNat (256 ^ 25) ∧ 0 ≤ b ∧ b < Int.ofNat (256 ^ 25) ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum (m2MulModP a b) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, rest, ha0, haHi, hb0, hbHi, rfl, rfl⟩
  have hfitA : FitsNum a := m2_fitsNum_nonneg_lt a 25 (by omega) ha0 haHi
  have hfitB : FitsNum b := m2_fitsNum_nonneg_lt b 25 (by omega) hb0 hbHi
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have habHi : a * b < Int.ofNat (256 ^ 50) := by
    have h1 : a * b ≤ a * Int.ofNat (256 ^ 25) := Int.mul_le_mul_of_nonneg_left (by omega) ha0
    have h2 : a * Int.ofNat (256 ^ 25) < Int.ofNat (256 ^ 25) * Int.ofNat (256 ^ 25) :=
      Int.mul_lt_mul_of_pos_right haHi (m2_pow256_pos 25)
    have h3 : Int.ofNat (256 ^ 25) * Int.ofNat (256 ^ 25) = Int.ofNat (256 ^ 50) := m2_pow256_mul 25 25
    omega
  have hfitAB : FitsNum (a * b) := m2_fitsNum_nonneg_lt (a * b) 50 (by omega) hab0 habHi
  have hPpos : (0 : Int) < P := by rw [m2_P_val]; decide
  have hPlt : P < Int.ofNat (256 ^ 9) := m2_P_lt_pow256_9
  have hfitP : FitsNum P := m2_fitsNum_nonneg_lt P 9 (by omega) (by omega) hPlt
  have hmod0 : 0 ≤ (a * b) % P := Int.emod_nonneg _ (by omega)
  have hmodHi : (a * b) % P < P := Int.emod_lt_of_pos _ hPpos
  have hfitM : FitsNum ((a * b) % P) := m2_fitsNum_nonneg_lt ((a * b) % P) 9 (by omega) hmod0 (by omega)
  have htmod : Int.tmod (a * b) P = (a * b) % P := Int.tmod_eq_emod_of_nonneg hab0
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 0)) = 3)
  apply rt_mul hcfg hact (by decide) rfl hfitA hfitB hfitAB
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2_encode_P]
  apply rt_mod hcfg hact (by decide) rfl hfitAB hfitP (by omega) (by rw [htmod]; exact hfitM)
  rw [htmod]
  exact runsTo_refl _

/-- `fn67` (`id=0x0b`, `PACK17_3`, 6 ops): packs `(c0, c1, c2)` into `((c2 * 2^136 + c1) * 2^136 + c0)`. -/
theorem cert_m2_fn67_PACK17_3 :
    FnSpec m2FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c0 c1 c2 : Int) (rest : List ByteArray),
        0 ≤ c0 ∧ c0 < B136 ∧ 0 ≤ c1 ∧ c1 < B136 ∧ 0 ≤ c2 ∧ c2 < B136 ∧
        sin = encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest ∧
        sout = encodeScriptNum (m2Pack17_3 c0 c1 c2) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, c0, c1, c2, rest, hc00, hc0H, hc10, hc1H, hc20, hc2H, rfl, rfl⟩
  have hBpos : (0 : Int) < B136 := by rw [m2_B136_val]; exact m2_pow256_pos 17
  have hfit136 : FitsNum (Int.ofNat 136) := fitsNum_small 136 (by decide)
  have hfitC0 : FitsNum c0 := m2_fitsNum_nonneg_lt c0 17 (by omega) hc00 (by rw [← m2_B136_val]; exact hc0H)
  have hfitC1 : FitsNum c1 := m2_fitsNum_nonneg_lt c1 17 (by omega) hc10 (by rw [← m2_B136_val]; exact hc1H)
  have hfitC2 : FitsNum c2 := m2_fitsNum_nonneg_lt c2 17 (by omega) hc20 (by rw [← m2_B136_val]; exact hc2H)
  have hs1_0 : 0 ≤ c2 * B136 := Int.mul_nonneg hc20 (by omega)
  have hs1_H : c2 * B136 < Int.ofNat (256 ^ 34) := by
    have h1 : c2 * B136 < B136 * B136 := Int.mul_lt_mul_of_pos_right hc2H hBpos
    have h2 : B136 * B136 = Int.ofNat (256 ^ 34) := by rw [m2_B136_val]; exact m2_pow256_mul 17 17
    omega
  have hfitS1 : FitsNum (c2 * B136) := m2_fitsNum_nonneg_lt _ 34 (by omega) hs1_0 hs1_H
  have hsum1_H : c1 + c2 * B136 < Int.ofNat (256 ^ 35) := by
    have h1 : c1 < Int.ofNat (256 ^ 34) := by
      have := m2_pow256_le 17 34 (by omega); rw [m2_B136_val] at hc1H; omega
    have h2 : 2 * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 35) := m2_two_mul_pow256_lt 34
    omega
  have hfitSum1 : FitsNum (c1 + c2 * B136) := m2_fitsNum_nonneg_lt _ 35 (by omega) (by omega) hsum1_H
  have hs2_0 : 0 ≤ (c1 + c2 * B136) * B136 := Int.mul_nonneg (by omega) (by omega)
  have hs2_H : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 52) := by
    have h1 : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 35) * B136 :=
      Int.mul_lt_mul_of_pos_right hsum1_H hBpos
    have h2 : Int.ofNat (256 ^ 35) * B136 = Int.ofNat (256 ^ 52) := by
      rw [m2_B136_val]; exact m2_pow256_mul 35 17
    omega
  have hfitS2 : FitsNum ((c1 + c2 * B136) * B136) := m2_fitsNum_nonneg_lt _ 52 (by omega) hs2_0 hs2_H
  have hres_H : c0 + (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 53) := by
    have h1 : c0 < Int.ofNat (256 ^ 52) := by
      have := m2_pow256_le 17 52 (by omega); rw [m2_B136_val] at hc0H; omega
    have h2 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2_two_mul_pow256_lt 52
    omega
  have hfitRes : FitsNum (c0 + (c1 + c2 * B136) * B136) :=
    m2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) hres_H
  have hsh : Int.ofNat (2 ^ 136) = B136 := m2_two_pow_136_nat
  have hresEq : c0 + (c1 + c2 * B136) * B136 = m2Pack17_3 c0 c1 c2 := by
    unfold m2Pack17_3; rw [Int.add_comm c1 (c2 * B136)]; omega
  apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + 0))))) = 6)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2_encode_136]
  apply rt_lshift hcfg hact (by decide) rfl hfitC2 hfit136 (by decide) (by rw [hsh]; exact hfitS1)
  rw [hsh]
  apply rt_add hcfg hact (by decide) rfl hfitC1 hfitS1 hfitSum1
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2_encode_136]
  apply rt_lshift hcfg hact (by decide) rfl hfitSum1 hfit136 (by decide) (by rw [hsh]; exact hfitS2)
  rw [hsh]
  apply rt_add hcfg hact (by decide) rfl hfitC0 hfitS2 hfitRes
  rw [hresEq]
  exact runsTo_refl _

private theorem m2_pack17_eq_ofNat (x0 x1 x2 : Nat) :
    pack17 ⟨Int.ofNat x0, Int.ofNat x1, Int.ofNat x2⟩ =
      Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := by
  unfold pack17 B272
  rw [m2_B136_val]
  change Int.ofNat (x0 + x1 * 256 ^ 17 + x2 * (256 ^ 17 * 256 ^ 17)) =
    Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  congr 1
  rw [Nat.mul_add, Nat.mul_comm (256 ^ 17) x1, ← Nat.mul_assoc (256 ^ 17) (256 ^ 17) x2,
      Nat.mul_comm (256 ^ 17 * 256 ^ 17) x2]
  omega

private theorem m2_canon17_out (x0 x1 x2 : Nat) :
    pack17 ⟨Int.ofNat (x0 % 18446744069414584321), Int.ofNat (x1 % 18446744069414584321),
            Int.ofNat (x2 % 18446744069414584321)⟩ =
      pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := rfl

private theorem m2_twoP_lt_128_256_16 : 2 * 18446744069414584321 < 128 * 256 ^ 16 := by decide

/-- `fn108` (`id=0x2e`, `ADD_PK`, 3 ops + `CANON17` = 26 steps):
    exact packed-17B Goldilocks³ addition `pack17 (EF3.add a b)`. -/
theorem cert_m2_fn108_ADD_PK :
    FnSpec m2FnOps_108 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 26 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add a b)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, haC, hbC, rfl, rfl⟩
  rcases haC with ⟨⟨ha00, ha0P⟩, ⟨ha10, ha1P⟩, ⟨ha20, ha2P⟩⟩
  rcases hbC with ⟨⟨hb00, hb0P⟩, ⟨hb10, hb1P⟩, ⟨hb20, hb2P⟩⟩
  have hP2_lt_B := m2_two_P_lt_B136
  have hA := m2_fits_packed ⟨ha00, by omega⟩ ⟨ha10, by omega⟩ ⟨ha20, by omega⟩
  have hB := m2_fits_packed ⟨hb00, by omega⟩ ⟨hb10, by omega⟩ ⟨hb20, by omega⟩
  have h52 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2_two_mul_pow256_lt 52
  have hfitA : FitsNum (pack17 a) := m2_fitsNum_nonneg_lt _ 52 (by omega) hA.1 hA.2
  have hfitB : FitsNum (pack17 b) := m2_fitsNum_nonneg_lt _ 52 (by omega) hB.1 hB.2
  have hfitSum : FitsNum (pack17 a + pack17 b) := m2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) (by omega)
  let x0 : Nat := (a.c0 + b.c0).toNat
  let x1 : Nat := (a.c1 + b.c1).toNat
  let x2 : Nat := (a.c2 + b.c2).toNat
  have hx0 : Int.ofNat x0 = a.c0 + b.c0 := Int.toNat_of_nonneg (by omega)
  have hx1 : Int.ofNat x1 = a.c1 + b.c1 := Int.toNat_of_nonneg (by omega)
  have hx2 : Int.ofNat x2 = a.c2 + b.c2 := Int.toNat_of_nonneg (by omega)
  have hsumEq : pack17 a + pack17 b = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := by
    rw [← m2_pack17_eq_ofNat x0 x1 x2, hx0, hx1, hx2]
    unfold pack17 B272; dsimp only; rw [Int.add_mul, Int.add_mul]; omega
  have hlt128 := m2_twoP_lt_128_256_16
  have hPval := m2_P_val
  have hx0lt : x0 < 128 * 256 ^ 16 := by omega
  have hx1lt : x1 < 128 * 256 ^ 16 := by omega
  have hx2lt : x2 < 128 * 256 ^ 16 := by omega
  have houtEq :
      Int.ofNat (x0 % 18446744069414584321 + 256 ^ 17 * (x1 % 18446744069414584321 + 256 ^ 17 * (x2 % 18446744069414584321))) =
      pack17 (EF3.add a b) := by
    rw [← m2_pack17_eq_ofNat, m2_canon17_out, hx0, hx1, hx2]; rfl
  have houtEq2 :
      pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ = pack17 (EF3.add a b) := by
    rw [hx0, hx1, hx2]; rfl
  have hdec92 : decodeBytecode m2FnBody_92 = some fnOps_8 := by
    rw [← m2FnOps_92_eq_v2]; exact decode_m2FnBody_92
  have hlk92 := m2FnLookup_of_hasTable htbl m2FnLookup_92
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 23 + 0)) = 26)
  apply rt_add hcfg hact (by decide) rfl hfitA hfitB hfitSum
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_fn8_CANON17 hact (by decide) rfl hlk92 hdec92
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0lt, hx1lt, hx2lt,
      by rw [hsumEq], by rw [houtEq2]⟩
  exact runsTo_refl _

/-- `fn107` (`id=0x2d`, `SUB_PK`, 8 ops + `P_PK` + `CANON17` = 32 steps):
    exact packed-17B Goldilocks³ subtraction `pack17 (EF3.sub a b)`. -/
theorem cert_m2_fn107_SUB_PK :
    FnSpec m2FnOps_107 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 32 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub a b)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, haC, hbC, rfl, rfl⟩
  rcases haC with ⟨⟨ha00, ha0P⟩, ⟨ha10, ha1P⟩, ⟨ha20, ha2P⟩⟩
  rcases hbC with ⟨⟨hb00, hb0P⟩, ⟨hb10, hb1P⟩, ⟨hb20, hb2P⟩⟩
  have hPval := m2_P_val
  have hPpos : (0 : Int) < P := by rw [hPval]; decide
  have h52 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2_two_mul_pow256_lt 52
  have hA := m2_fits_packed ⟨ha00, by omega⟩ ⟨ha10, by omega⟩ ⟨ha20, by omega⟩
  have hB := m2_fits_packed ⟨hb00, by omega⟩ ⟨hb10, by omega⟩ ⟨hb20, by omega⟩
  have hP := m2_fits_packed (x := ⟨P, P, P⟩) ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  have hPPk : P_PACKED = pack17 ⟨P, P, P⟩ := rfl
  have hfitA : FitsNum (pack17 a) := m2_fitsNum_nonneg_lt _ 52 (by omega) hA.1 hA.2
  have hfitB : FitsNum (pack17 b) := m2_fitsNum_nonneg_lt _ 52 (by omega) hB.1 hB.2
  have hfitP : FitsNum P_PACKED := by rw [hPPk]; exact m2_fitsNum_nonneg_lt _ 52 (by omega) hP.1 hP.2
  have hfitAP : FitsNum (pack17 a + P_PACKED) := by
    rw [hPPk]; exact m2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) (by omega)
  let x0 : Nat := (a.c0 + P - b.c0).toNat
  let x1 : Nat := (a.c1 + P - b.c1).toNat
  let x2 : Nat := (a.c2 + P - b.c2).toNat
  have hx0 : Int.ofNat x0 = a.c0 + P - b.c0 := Int.toNat_of_nonneg (by omega)
  have hx1 : Int.ofNat x1 = a.c1 + P - b.c1 := Int.toNat_of_nonneg (by omega)
  have hx2 : Int.ofNat x2 = a.c2 + P - b.c2 := Int.toNat_of_nonneg (by omega)
  have hdiffEq : pack17 a + P_PACKED - pack17 b =
      pack17 ⟨a.c0 + P - b.c0, a.c1 + P - b.c1, a.c2 + P - b.c2⟩ := by
    rw [hPPk]; unfold pack17 B272; dsimp only; rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul]; omega
  have hdiffNat : pack17 a + P_PACKED - pack17 b =
      Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := by
    rw [hdiffEq, ← m2_pack17_eq_ofNat x0 x1 x2, hx0, hx1, hx2]
  have hD := m2_fits_packed (x := ⟨a.c0 + P - b.c0, a.c1 + P - b.c1, a.c2 + P - b.c2⟩)
    ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  have hfitDiff : FitsNum (pack17 a + P_PACKED - pack17 b) := by
    rw [hdiffEq]; exact m2_fitsNum_nonneg_lt _ 52 (by omega) hD.1 hD.2
  have hlt128 := m2_twoP_lt_128_256_16
  have hx0lt : x0 < 128 * 256 ^ 16 := by omega
  have hx1lt : x1 < 128 * 256 ^ 16 := by omega
  have hx2lt : x2 < 128 * 256 ^ 16 := by omega
  have houtEq :
      pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ = pack17 (EF3.sub a b) := by
    rw [hx0, hx1, hx2]
    unfold EF3.sub fSub
    congr 1; congr 1 <;> congr 1 <;> omega
  have hdec94 : decodeBytecode m2FnBody_94 = some fnOps_15 := by
    rw [← m2FnOps_94_eq_v2]; exact decode_m2FnBody_94
  have hdec92 : decodeBytecode m2FnBody_92 = some fnOps_8 := by
    rw [← m2FnOps_92_eq_v2]; exact decode_m2FnBody_92
  have hlk94 := m2FnLookup_of_hasTable htbl m2FnLookup_94
  have hlk92 := m2FnLookup_of_hasTable htbl m2FnLookup_92
  apply rt_cast_cost (by decide : 1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + 23 + 0))))))) = 32)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_fn15_P_PK hact (by decide) rfl hlk94 hdec94 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfitA hfitP hfitAP
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitAP hfitB hfitDiff
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_fn8_CANON17 hact (by decide) rfl hlk92 hdec92
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0lt, hx1lt, hx2lt,
      by rw [hdiffNat], by rw [houtEq]⟩
  exact runsTo_refl _

/-- `fn109` (`id=0x2f`, `ONE_M_PK`, 7 ops + `P_PK` + `CANON17` = 31 steps):
    exact packed-17B Goldilocks³ `1 - a = pack17 (EF3.sub ⟨1, 0, 0⟩ a)`. -/
theorem cert_m2_fn109_ONE_M_PK :
    FnSpec m2FnOps_109 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.sub ⟨1, 0, 0⟩ a)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, rest, haC, rfl, rfl⟩
  rcases haC with ⟨⟨ha00, ha0P⟩, ⟨ha10, ha1P⟩, ⟨ha20, ha2P⟩⟩
  have hPval := m2_P_val
  have hPpos : (0 : Int) < P := by rw [hPval]; decide
  have h52 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2_two_mul_pow256_lt 52
  have hA := m2_fits_packed ⟨ha00, by omega⟩ ⟨ha10, by omega⟩ ⟨ha20, by omega⟩
  have hP := m2_fits_packed (x := ⟨P, P, P⟩) ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  have hPPk : P_PACKED = pack17 ⟨P, P, P⟩ := rfl
  have hfitA : FitsNum (pack17 a) := m2_fitsNum_nonneg_lt _ 52 (by omega) hA.1 hA.2
  have hfitP : FitsNum P_PACKED := by rw [hPPk]; exact m2_fitsNum_nonneg_lt _ 52 (by omega) hP.1 hP.2
  have hfitP1 : FitsNum (P_PACKED + 1) := by
    rw [hPPk]; exact m2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) (by have := m2_pow256_pos 52; omega)
  let x0 : Nat := (P + 1 - a.c0).toNat
  let x1 : Nat := (P - a.c1).toNat
  let x2 : Nat := (P - a.c2).toNat
  have hx0 : Int.ofNat x0 = P + 1 - a.c0 := Int.toNat_of_nonneg (by omega)
  have hx1 : Int.ofNat x1 = P - a.c1 := Int.toNat_of_nonneg (by omega)
  have hx2 : Int.ofNat x2 = P - a.c2 := Int.toNat_of_nonneg (by omega)
  have hdiffEq : P_PACKED + 1 - pack17 a =
      pack17 ⟨P + 1 - a.c0, P - a.c1, P - a.c2⟩ := by
    rw [hPPk]; unfold pack17 B272; dsimp only; rw [Int.sub_mul, Int.sub_mul]; omega
  have hdiffNat : P_PACKED + 1 - pack17 a =
      Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := by
    rw [hdiffEq, ← m2_pack17_eq_ofNat x0 x1 x2, hx0, hx1, hx2]
  have hD := m2_fits_packed (x := ⟨P + 1 - a.c0, P - a.c1, P - a.c2⟩)
    ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  have hfitDiff : FitsNum (P_PACKED + 1 - pack17 a) := by
    rw [hdiffEq]; exact m2_fitsNum_nonneg_lt _ 52 (by omega) hD.1 hD.2
  have hlt128 := m2_twoP_lt_128_256_16
  have hx0lt : x0 < 128 * 256 ^ 16 := by omega
  have hx1lt : x1 < 128 * 256 ^ 16 := by omega
  have hx2lt : x2 < 128 * 256 ^ 16 := by omega
  have houtEq :
      pack17 ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ = pack17 (EF3.sub ⟨1, 0, 0⟩ a) := by
    rw [hx0, hx1, hx2]
    unfold EF3.sub fSub
    dsimp only
    congr 1; congr 1 <;> congr 1 <;> omega
  have hdec94 : decodeBytecode m2FnBody_94 = some fnOps_15 := by
    rw [← m2FnOps_94_eq_v2]; exact decode_m2FnBody_94
  have hdec92 : decodeBytecode m2FnBody_92 = some fnOps_8 := by
    rw [← m2FnOps_92_eq_v2]; exact decode_m2FnBody_92
  have hlk94 := m2FnLookup_of_hasTable htbl m2FnLookup_94
  have hlk92 := m2FnLookup_of_hasTable htbl m2FnLookup_92
  apply rt_cast_cost (by decide : 1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + 23 + 0)))))) = 31)
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_fn15_P_PK hact (by decide) rfl hlk94 hdec94 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_1add hcfg hact (by decide) rfl hfitP hfitP1
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfitP1 hfitA hfitDiff
  apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_fn8_CANON17 hact (by decide) rfl hlk92 hdec92
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0lt, hx1lt, hx2lt,
      by rw [hdiffNat], by rw [houtEq]⟩
  exact runsTo_refl _

private theorem m2_ba_ext {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

/-- **Bidirectional `UNP_EF_PK17` Soundness & Rejection Theorem (`fn110`, `id=0x18`, 30 ops):**
    On any 24-byte input `bs` with LE64 limbs `(c0, c1, c2)`, `m2FnOps_110` succeeds
    **if and only if** ALL three limbs are canonical (`c0 < P ∧ c1 < P ∧ c2 < P`),
    producing `encodeScriptNum (pack17 ⟨c0, c1, c2⟩)` in exact cost 30; any non-canonical
    limb `≥ P` causes `OP_VERIFY` to fail with `VmError.failedVerify`! -/
theorem cert_m2_fn110_UNP_EF_PK17_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat)
    (bs : ByteArray) (rest : List ByteArray) (hbs : bs.size = 24) :
    let c0 := decodeScriptNum (bs.extract 0 8 ++ ByteArray.mk #[0x00])
    let c1 := decodeScriptNum (bs.extract 8 16 ++ ByteArray.mk #[0x00])
    let c2 := decodeScriptNum (bs.extract 16 24 ++ ByteArray.mk #[0x00])
    let st0 : VmState :=
      { ops := m2FnOps_110, ip := 0, codeSep := cs, stack := bs :: rest, altStack := alt,
        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ((runLoop 30 st0).error = none ↔ (c0 < P ∧ c1 < P ∧ c2 < P)) ∧
    ((c0 < P ∧ c1 < P ∧ c2 < P) →
      RunsTo 30 st0
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest }) := by
  intro c0 c1 c2 st0
  have h8le24 : 8 ≤ bs.data.size := by change 8 ≤ bs.size; omega
  have hrem1 : (bs.extract 8 bs.size).size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have h8le16 : 8 ≤ (bs.extract 8 bs.size).data.size := by change 8 ≤ (bs.extract 8 bs.size).size; omega
  have hseg1 : (bs.extract 8 bs.size).extract 0 8 = bs.extract 8 16 := by
    apply m2_ba_ext
    rw [ba_data_extract _ _ _ (by omega), ba_data_extract _ _ _ (by omega),
        ba_data_extract _ _ _ (by omega), Array.extract_extract]
    congr 1; omega
  have hseg2 : (bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size = bs.extract 16 24 := by
    rw [hrem1]
    apply m2_ba_ext
    rw [ba_data_extract _ _ _ (by omega), ba_data_extract _ _ _ (by omega),
        ba_data_extract _ _ _ (by omega), Array.extract_extract]
    congr 1; omega
  have hsz0 : (bs.extract 0 8).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsz1 : (bs.extract 8 16).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hsz2 : (bs.extract 16 24).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hcatSz : ∀ x : ByteArray, x.size = 8 → (x ++ ByteArray.mk #[0x00]).data.size = 9 := by
    intro x hx
    rw [ba_data_append, Array.size_append]; change x.size + 1 = 9; omega
  have hc0P := decode8_props (bs.extract 0 8) hsz0
  have hc1P := decode8_props (bs.extract 8 16) hsz1
  have hc2P := decode8_props (bs.extract 16 24) hsz2
  have hc0B : 0 ≤ c0 ∧ c0 < Int.ofNat (256 ^ 8) := ⟨hc0P.1, hc0P.2.1⟩
  have hc1B : 0 ≤ c1 ∧ c1 < Int.ofNat (256 ^ 8) := ⟨hc1P.1, hc1P.2.1⟩
  have hc2B : 0 ≤ c2 ∧ c2 < Int.ofNat (256 ^ 8) := ⟨hc2P.1, hc2P.2.1⟩
  have hfit0 : FitsNum c0 := hc0P.2.2.1
  have hfit1 : FitsNum c1 := hc1P.2.2.1
  have hfit2 : FitsNum c2 := hc2P.2.2.1
  let m12 : Int := if c1 > c2 then c1 else c2
  let m012 : Int := if m12 > c0 then m12 else c0
  have hfitM12 : FitsNum m12 := by
    dsimp only [m12]; split
    · exact hfit1
    · exact hfit2
  have hfitM012 : FitsNum m012 := by
    dsimp only [m012]; split
    · exact hfitM12
    · exact hfit0
  have hPpos : (0 : Int) < P := by rw [m2_P_val]; decide
  have hfitP : FitsNum P := m2_fitsNum_nonneg_lt P 9 (by decide) (by omega) m2_P_lt_pow256_9
  have hltEq : (m012 < P) ↔ (c0 < P ∧ c1 < P ∧ c2 < P) := by
    dsimp only [m012, m12]
    split <;> split <;> constructor <;> intro h <;> omega
  have hPre : RunsTo 23 st0
      { ops := m2FnOps_110, ip := 23, codeSep := cs,
        stack := encodeBool (decide (m012 < P)) ::
                 encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest,
        altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    dsimp only [st0]
    apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) = 23)
    apply rt_smallInt 8 rfl (by decide) rfl
    apply rt_split hcfg rfl (by decide) rfl (fitsNum_small 8 (by decide)) h8le24
    apply rt_smallInt 8 rfl (by decide) rfl
    apply rt_split hcfg rfl (by decide) rfl (fitsNum_small 8 (by decide)) h8le16
    rw [hseg1, hseg2]
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz2]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz2]; decide) hfit2
    apply rt_rot rfl (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz0]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz0]; decide) hfit0
    apply rt_rot rfl (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg rfl (by decide) rfl (by decide) (by decide)
    apply rt_cat hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz1]; decide)
    apply rt_bin2num hcfg rfl (by decide) rfl (by rw [hcatSz _ hsz1]; decide) hfit1
    apply rt_rot rfl (by decide) rfl
    apply rt_2dup rfl (by decide) rfl
    apply rt_max hcfg rfl (by decide) rfl hfit1 hfit2
    apply rt_smallInt 3 rfl (by decide) rfl
    apply rt_pick hcfg rfl (by decide) rfl (fitsNum_small 3 (by decide)) rfl
    apply rt_max hcfg rfl (by decide) rfl hfitM12 hfit0
    apply rt_push (.direct 9) _ hcfg rfl (by decide) rfl (by decide) (by decide)
    rw [m2_encode_P]
    apply rt_lt hcfg rfl (by decide) rfl hfitM012 hfitP
    exact runsTo_refl _
  have hSucc : (c0 < P ∧ c1 < P ∧ c2 < P) →
      RunsTo 30 st0
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest } := by
    intro hcan
    have hlt : m012 < P := hltEq.mpr hcan
    have hBpos : (0 : Int) < B136 := by rw [m2_B136_val]; exact m2_pow256_pos 17
    have hsh : Int.ofNat (2 ^ 136) = B136 := m2_two_pow_136_nat
    have hfit136 : FitsNum (Int.ofNat 136) := fitsNum_small 136 (by decide)
    have h256_8_lt_B : Int.ofNat (256 ^ 8) < B136 := by rw [m2_B136_val]; exact m2_pow256_lt 8 17 (by omega)
    have hs1_0 : 0 ≤ c2 * B136 := Int.mul_nonneg hc2B.1 (by omega)
    have hs1_H : c2 * B136 < Int.ofNat (256 ^ 34) := by
      have h1 : c2 * B136 < B136 * B136 := Int.mul_lt_mul_of_pos_right (by omega) hBpos
      have h2 : B136 * B136 = Int.ofNat (256 ^ 34) := by rw [m2_B136_val]; exact m2_pow256_mul 17 17
      omega
    have hfitS1 : FitsNum (c2 * B136) := m2_fitsNum_nonneg_lt _ 34 (by omega) hs1_0 hs1_H
    have hsum1_H : c1 + c2 * B136 < Int.ofNat (256 ^ 35) := by
      have h1 : c1 < Int.ofNat (256 ^ 34) := by
        have := m2_pow256_le 8 34 (by omega); omega
      have h2 : 2 * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 35) := m2_two_mul_pow256_lt 34
      omega
    have hfitSum1 : FitsNum (c1 + c2 * B136) := m2_fitsNum_nonneg_lt _ 35 (by omega) (by omega) hsum1_H
    have hs2_0 : 0 ≤ (c1 + c2 * B136) * B136 := Int.mul_nonneg (by omega) (by omega)
    have hs2_H : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 52) := by
      have h1 : (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 35) * B136 :=
        Int.mul_lt_mul_of_pos_right hsum1_H hBpos
      have h2 : Int.ofNat (256 ^ 35) * B136 = Int.ofNat (256 ^ 52) := by
        rw [m2_B136_val]; exact m2_pow256_mul 35 17
      omega
    have hfitS2 : FitsNum ((c1 + c2 * B136) * B136) := m2_fitsNum_nonneg_lt _ 52 (by omega) hs2_0 hs2_H
    have hres_H : c0 + (c1 + c2 * B136) * B136 < Int.ofNat (256 ^ 53) := by
      have h1 : c0 < Int.ofNat (256 ^ 52) := by
        have := m2_pow256_le 8 52 (by omega); omega
      have h2 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := m2_two_mul_pow256_lt 52
      omega
    have hfitRes : FitsNum (c0 + (c1 + c2 * B136) * B136) := m2_fitsNum_nonneg_lt _ 53 (by omega) (by omega) hres_H
    have hpkEq : c0 + (c1 + c2 * B136) * B136 = pack17 ⟨c0, c1, c2⟩ := by
      rw [← m2Pack17_3_eq_pack17]; unfold m2Pack17_3; dsimp only; rw [Int.add_comm c1 (c2 * B136)]; omega
    have hPost : RunsTo 7
        { ops := m2FnOps_110, ip := 23, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum c2 :: encodeScriptNum c1 :: encodeScriptNum c0 :: rest,
          altStack := alt, controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { st0 with ip := 30, stack := encodeScriptNum (pack17 ⟨c0, c1, c2⟩) :: rest } := by
      dsimp only [st0]
      apply rt_cast_cost (by decide : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
      apply rt_verify rfl (by decide) rfl (by decide)
      apply rt_push (.direct 2) _ hcfg rfl (by decide) rfl (by decide) (by decide)
      rw [m2_encode_136]
      apply rt_lshift hcfg rfl (by decide) rfl hfit2 hfit136 (by decide) (by rw [hsh]; exact hfitS1)
      rw [hsh]
      apply rt_add hcfg rfl (by decide) rfl hfit1 hfitS1 hfitSum1
      apply rt_push (.direct 2) _ hcfg rfl (by decide) rfl (by decide) (by decide)
      rw [m2_encode_136]
      apply rt_lshift hcfg rfl (by decide) rfl hfitSum1 hfit136 (by decide) (by rw [hsh]; exact hfitS2)
      rw [hsh]
      apply rt_add hcfg rfl (by decide) rfl hfit0 hfitS2 hfitRes
      rw [hpkEq]
      exact runsTo_refl _
    have hPre' := hPre
    have hdecT : decide (m012 < P) = true := decide_eq_true hlt
    rw [hdecT] at hPre'
    exact runsTo_trans hPre' hPost
  refine ⟨⟨?_, fun hcan => ?_⟩, hSucc⟩
  · intro herr
    by_cases hcan : c0 < P ∧ c1 < P ∧ c2 < P
    · exact hcan
    · have hnlt : ¬ (m012 < P) := fun h => hcan (hltEq.mp h)
      have hdecF : decide (m012 < P) = false := decide_eq_false hnlt
      have hPre' := hPre
      rw [hdecF] at hPre'
      have hRun23 := hPre' 7
      rw [show (30 : Nat) = 23 + 7 from rfl, hRun23] at herr
      have hop23 : m2FnOps_110[23]'(by decide) = .opVerify := rfl
      have hlt23 : (23 : Nat) < m2FnOps_110.size := by decide
      have hnge23 : ¬ ((23 : Nat) ≥ m2FnOps_110.size) := by decide
      have htb0 : toBool (encodeBool false) = false := rfl
      unfold runLoop at herr
      simp only [unwindFrames, hnge23, ↓reduceIte, hlt23, ↓reduceDIte, hop23] at herr
      unfold stepOne stepActive at herr
      simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, htb0, fail] at herr
      unfold runLoop at herr
      simp only at herr
      cases herr
  · have hRun := (hSucc hcan) 0
    rw [show (30 : Nat) = 30 + 0 from rfl, hRun]
    have hge30 : (30 : Nat) ≥ m2FnOps_110.size := by decide
    have hnlt30 : ¬ ((30 : Nat) < m2FnOps_110.size) := by decide
    unfold runLoop
    simp only [st0, unwindFrames, hge30, hnlt30, ↓reduceIte, ↓reduceDIte, List.isEmpty]

/-! ## Section 2: Level-0 Compositional Oracle (`46` Non-`fn127` Level-0 Functions) -/

/-- Verified Level-0 callee oracle covering all 46 non-`fn127` Level-0 `OP_DEFINE` functions
    (parameterized by arbitrary `fuel : Nat` for the 4 Level-0 loops `fn15, 85, 87, 103`). -/
def m2OracleL0 (fuel : Nat) : M2CalleeOracle :=
  let o := oracleEmpty
  let o := oracleExtend o m2FnId_0   (m2ExecSl oracleEmpty m2FnOps_0)
  let o := oracleExtend o m2FnId_1   (m2ExecSl oracleEmpty m2FnOps_1)
  let o := oracleExtend o m2FnId_2   (m2ExecSl oracleEmpty m2FnOps_2)
  let o := oracleExtend o m2FnId_12  (m2ExecSl oracleEmpty m2FnOps_12)
  let o := oracleExtend o m2FnId_14  (m2ExecSl oracleEmpty m2FnOps_14)
  let o := oracleExtend o m2FnId_15  (m2ExecCF oracleEmpty m2FnOps_15 fuel)
  let o := oracleExtend o m2FnId_16  (m2ExecSl oracleEmpty m2FnOps_16)
  let o := oracleExtend o m2FnId_17  (m2ExecSl oracleEmpty m2FnOps_17)
  let o := oracleExtend o m2FnId_18  (m2ExecSl oracleEmpty m2FnOps_18)
  let o := oracleExtend o m2FnId_20  (m2ExecSl oracleEmpty m2FnOps_20)
  let o := oracleExtend o m2FnId_21  (m2ExecSl oracleEmpty m2FnOps_21)
  let o := oracleExtend o m2FnId_26  (m2ExecSl oracleEmpty m2FnOps_26)
  let o := oracleExtend o m2FnId_31  (m2ExecSl oracleEmpty m2FnOps_31)
  let o := oracleExtend o m2FnId_37  (m2ExecSl oracleEmpty m2FnOps_37)
  let o := oracleExtend o m2FnId_40  (m2ExecSl oracleEmpty m2FnOps_40)
  let o := oracleExtend o m2FnId_48  (m2ExecSl oracleEmpty m2FnOps_48)
  let o := oracleExtend o m2FnId_58  (m2ExecSl oracleEmpty m2FnOps_58)
  let o := oracleExtend o m2FnId_61  (m2ExecSl oracleEmpty m2FnOps_61)
  let o := oracleExtend o m2FnId_63  (m2ExecSl oracleEmpty m2FnOps_63)
  let o := oracleExtend o m2FnId_66  (m2ExecSl oracleEmpty m2FnOps_66)
  let o := oracleExtend o m2FnId_67  (m2ExecSl oracleEmpty m2FnOps_67)
  let o := oracleExtend o m2FnId_68  (m2ExecSl oracleEmpty m2FnOps_68)
  let o := oracleExtend o m2FnId_69  (m2ExecSl oracleEmpty m2FnOps_69)
  let o := oracleExtend o m2FnId_71  (m2ExecSl oracleEmpty m2FnOps_71)
  let o := oracleExtend o m2FnId_74  (m2ExecSl oracleEmpty m2FnOps_74)
  let o := oracleExtend o m2FnId_76  (m2ExecSl oracleEmpty m2FnOps_76)
  let o := oracleExtend o m2FnId_77  (m2ExecSl oracleEmpty m2FnOps_77)
  let o := oracleExtend o m2FnId_78  (m2ExecSl oracleEmpty m2FnOps_78)
  let o := oracleExtend o m2FnId_79  (m2ExecSl oracleEmpty m2FnOps_79)
  let o := oracleExtend o m2FnId_80  (m2ExecSl oracleEmpty m2FnOps_80)
  let o := oracleExtend o m2FnId_81  (m2ExecSl oracleEmpty m2FnOps_81)
  let o := oracleExtend o m2FnId_83  (m2ExecSl oracleEmpty m2FnOps_83)
  let o := oracleExtend o m2FnId_84  (m2ExecSl oracleEmpty m2FnOps_84)
  let o := oracleExtend o m2FnId_85  (m2ExecCF oracleEmpty m2FnOps_85 fuel)
  let o := oracleExtend o m2FnId_87  (m2ExecCF oracleEmpty m2FnOps_87 fuel)
  let o := oracleExtend o m2FnId_89  (m2ExecSl oracleEmpty m2FnOps_89)
  let o := oracleExtend o m2FnId_90  (m2ExecSl oracleEmpty m2FnOps_90)
  let o := oracleExtend o m2FnId_91  (m2ExecSl oracleEmpty m2FnOps_91)
  let o := oracleExtend o m2FnId_92  (m2ExecSl oracleEmpty m2FnOps_92)
  let o := oracleExtend o m2FnId_93  (m2ExecSl oracleEmpty m2FnOps_93)
  let o := oracleExtend o m2FnId_94  (m2ExecSl oracleEmpty m2FnOps_94)
  let o := oracleExtend o m2FnId_96  (m2ExecSl oracleEmpty m2FnOps_96)
  let o := oracleExtend o m2FnId_103 (m2ExecCF oracleEmpty m2FnOps_103 fuel)
  let o := oracleExtend o m2FnId_105 (m2ExecSl oracleEmpty m2FnOps_105)
  let o := oracleExtend o m2FnId_106 (m2ExecSl oracleEmpty m2FnOps_106)
  oracleExtend o m2FnId_110 (m2ExecSl oracleEmpty m2FnOps_110)

theorem m2OracleL0_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasWhirM2Blake3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (m2OracleL0 fuel) := by
  have he := oracleSound_empty fn cfg
  have h := oracleSound_extend_sl hcfg he he (m2FnLookup_of_hasTable htbl m2FnLookup_0) decode_m2FnBody_0
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_1) decode_m2FnBody_1
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_2) decode_m2FnBody_2
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_12) decode_m2FnBody_12
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_14) decode_m2FnBody_14
  have h := oracleSound_extend_cf hcfg h he fuel (m2FnLookup_of_hasTable htbl m2FnLookup_15) decode_m2FnBody_15
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_16) decode_m2FnBody_16
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_17) decode_m2FnBody_17
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_18) decode_m2FnBody_18
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_20) decode_m2FnBody_20
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_21) decode_m2FnBody_21
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_26) decode_m2FnBody_26
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_31) decode_m2FnBody_31
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_37) decode_m2FnBody_37
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_40) decode_m2FnBody_40
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_48) decode_m2FnBody_48
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_58) decode_m2FnBody_58
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_61) decode_m2FnBody_61
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_63) decode_m2FnBody_63
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_66) decode_m2FnBody_66
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_67) decode_m2FnBody_67
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_68) decode_m2FnBody_68
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_69) decode_m2FnBody_69
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_71) decode_m2FnBody_71
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_74) decode_m2FnBody_74
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_76) decode_m2FnBody_76
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_77) decode_m2FnBody_77
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_78) decode_m2FnBody_78
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_79) decode_m2FnBody_79
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_80) decode_m2FnBody_80
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_81) decode_m2FnBody_81
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_83) decode_m2Fn_83_Body
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_84) decode_m2FnBody_84
  have h := oracleSound_extend_cf hcfg h he fuel (m2FnLookup_of_hasTable htbl m2FnLookup_85) decode_m2FnBody_85
  have h := oracleSound_extend_cf hcfg h he fuel (m2FnLookup_of_hasTable htbl m2FnLookup_87) decode_m2Fn_87_Body
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_89) decode_m2Fn_89_Body
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_90) decode_m2Fn_90_Body
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_91) decode_m2FnBody_91
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_92) decode_m2FnBody_92
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_93) decode_m2FnBody_93
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_94) decode_m2FnBody_94
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_96) decode_m2FnBody_96
  have h := oracleSound_extend_cf hcfg h he fuel (m2FnLookup_of_hasTable htbl m2FnLookup_103) decode_m2Fn_103_Body
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_105) decode_m2FnBody_105
  have h := oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_106) decode_m2FnBody_106
  exact oracleSound_extend_sl hcfg h he (m2FnLookup_of_hasTable htbl m2FnLookup_110) decode_m2FnBody_110

/-! ### Explicit `FnSpec` Certifications for All 19 Remaining New Level-0 Functions -/

private theorem m2OracleEmpty_sound :
    ∀ fn cfg, HasWhirM2Blake3Table fn → OkCfg cfg → OracleSound fn cfg oracleEmpty :=
  fun fn cfg _ _ => oracleSound_empty fn cfg

abbrev cert_m2_fn0_READ_IN0_FP := m2FnSpec_of_sl (ops := m2FnOps_0) m2OracleEmpty_sound
abbrev cert_m2_fn1_EQV_SPLIT32 := m2FnSpec_of_sl (ops := m2FnOps_1) m2OracleEmpty_sound
abbrev cert_m2_fn2_ROT4_3X := m2FnSpec_of_sl (ops := m2FnOps_2) m2OracleEmpty_sound
abbrev cert_m2_fn12_ALT_SHUFFLE := m2FnSpec_of_sl (ops := m2FnOps_12) m2OracleEmpty_sound
abbrev cert_m2_fn14_CHECK_DEPTH4_HDR48 := m2FnSpec_of_sl (ops := m2FnOps_14) m2OracleEmpty_sound
abbrev cert_m2_fn17_HASH_STEP := m2FnSpec_of_sl (ops := m2FnOps_17) m2OracleEmpty_sound
abbrev cert_m2_fn18_VERIFY_NONEMPTY := m2FnSpec_of_sl (ops := m2FnOps_18) m2OracleEmpty_sound
abbrev cert_m2_fn20_ALT_ACCUM := m2FnSpec_of_sl (ops := m2FnOps_20) m2OracleEmpty_sound
abbrev cert_m2_fn21_SPLIT_TAIL24_ALT := m2FnSpec_of_sl (ops := m2FnOps_21) m2OracleEmpty_sound
abbrev cert_m2_fn26_SLICE32 := m2FnSpec_of_sl (ops := m2FnOps_26) m2OracleEmpty_sound
abbrev cert_m2_fn31_DROP14 := m2FnSpec_of_sl (ops := m2FnOps_31) m2OracleEmpty_sound
abbrev cert_m2_fn37_SLICE_312 := m2FnSpec_of_sl (ops := m2FnOps_37) m2OracleEmpty_sound
abbrev cert_m2_fn48_SPLIT24_ALT := m2FnSpec_of_sl (ops := m2FnOps_48) m2OracleEmpty_sound
abbrev cert_m2_fn68_READ_48B_SPLIT24 := m2FnSpec_of_sl (ops := m2FnOps_68) m2OracleEmpty_sound
abbrev cert_m2_fn83_POW6 := m2FnSpec_of_sl (ops := m2FnOps_83) m2OracleEmpty_sound
abbrev cert_m2_fn103_SQZ_Q_VERIFY := m2FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := m2FnOps_103)
  (fun _ fn cfg _ _ => oracleSound_empty fn cfg)
abbrev cert_m2_fn105_GET_PK17 := m2FnSpec_of_sl (ops := m2FnOps_105) m2OracleEmpty_sound
abbrev cert_m2_fn106_PK17_TO_24 := m2FnSpec_of_sl (ops := m2FnOps_106) m2OracleEmpty_sound
abbrev cert_m2_fn110_UNP_EF_PK17 := m2FnSpec_of_sl (ops := m2FnOps_110) m2OracleEmpty_sound

/-! ## Section 3: Level-1 Compositional Oracle (`37` Level-1 Functions) -/

/-- Verified Level-1 callee oracle extending `m2OracleL0` with all 37 Level-1 `OP_DEFINE` functions. -/
def m2OracleL1 (fuel : Nat) : M2CalleeOracle :=
  let o0 := m2OracleL0 fuel
  let o := o0
  let o := oracleExtend o m2FnId_10  (m2ExecSl o0 m2FnOps_10)
  let o := oracleExtend o m2FnId_11  (m2ExecSl o0 m2FnOps_11)
  let o := oracleExtend o m2FnId_19  (m2ExecSl o0 m2FnOps_19)
  let o := oracleExtend o m2FnId_23  (m2ExecSl o0 m2FnOps_23)
  let o := oracleExtend o m2FnId_28  (m2ExecSl o0 m2FnOps_28)
  let o := oracleExtend o m2FnId_30  (m2ExecSl o0 m2FnOps_30)
  let o := oracleExtend o m2FnId_33  (m2ExecCF o0 m2FnOps_33 fuel)
  let o := oracleExtend o m2FnId_39  (m2ExecSl o0 m2FnOps_39)
  let o := oracleExtend o m2FnId_42  (m2ExecSl o0 m2FnOps_42)
  let o := oracleExtend o m2FnId_46  (m2ExecSl o0 m2FnOps_46)
  let o := oracleExtend o m2FnId_47  (m2ExecSl o0 m2FnOps_47)
  let o := oracleExtend o m2FnId_49  (m2ExecSl o0 m2FnOps_49)
  let o := oracleExtend o m2FnId_50  (m2ExecCF o0 m2FnOps_50 fuel)
  let o := oracleExtend o m2FnId_54  (m2ExecSl o0 m2FnOps_54)
  let o := oracleExtend o m2FnId_55  (m2ExecSl o0 m2FnOps_55)
  let o := oracleExtend o m2FnId_56  (m2ExecSl o0 m2FnOps_56)
  let o := oracleExtend o m2FnId_57  (m2ExecSl o0 m2FnOps_57)
  let o := oracleExtend o m2FnId_59  (m2ExecSl o0 m2FnOps_59)
  let o := oracleExtend o m2FnId_60  (m2ExecSl o0 m2FnOps_60)
  let o := oracleExtend o m2FnId_70  (m2ExecSl o0 m2FnOps_70)
  let o := oracleExtend o m2FnId_72  (m2ExecSl o0 m2FnOps_72)
  let o := oracleExtend o m2FnId_73  (m2ExecSl o0 m2FnOps_73)
  let o := oracleExtend o m2FnId_75  (m2ExecSl o0 m2FnOps_75)
  let o := oracleExtend o m2FnId_82  (m2ExecCF o0 m2FnOps_82 fuel)
  let o := oracleExtend o m2FnId_86  (m2ExecSl o0 m2FnOps_86)
  let o := oracleExtend o m2FnId_88  (m2ExecSl o0 m2FnOps_88)
  let o := oracleExtend o m2FnId_97  (m2ExecSl o0 m2FnOps_97)
  let o := oracleExtend o m2FnId_98  (m2ExecCF o0 m2FnOps_98 fuel)
  let o := oracleExtend o m2FnId_99  (m2ExecCF o0 m2FnOps_99 fuel)
  let o := oracleExtend o m2FnId_100 (m2ExecCF o0 m2FnOps_100 fuel)
  let o := oracleExtend o m2FnId_101 (m2ExecCF o0 m2FnOps_101 fuel)
  let o := oracleExtend o m2FnId_104 (m2ExecSl o0 m2FnOps_104)
  let o := oracleExtend o m2FnId_107 (m2ExecSl o0 m2FnOps_107)
  let o := oracleExtend o m2FnId_108 (m2ExecSl o0 m2FnOps_108)
  let o := oracleExtend o m2FnId_109 (m2ExecSl o0 m2FnOps_109)
  let o := oracleExtend o m2FnId_112 (m2ExecCF o0 m2FnOps_112 fuel)
  oracleExtend o m2FnId_118 (m2ExecSl o0 m2FnOps_118)

theorem m2OracleL1_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasWhirM2Blake3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (m2OracleL1 fuel) := by
  have h0 := m2OracleL0_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg h0 h0 (m2FnLookup_of_hasTable htbl m2FnLookup_10) decode_m2FnBody_10
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_11) decode_m2FnBody_11
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_19) decode_m2FnBody_19
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_23) decode_m2FnBody_23
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_28) decode_m2FnBody_28
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_30) decode_m2FnBody_30
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_33) decode_m2FnBody_33
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_39) decode_m2FnBody_39
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_42) decode_m2FnBody_42
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_46) decode_m2FnBody_46
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_47) decode_m2FnBody_47
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_49) decode_m2FnBody_49
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_50) decode_m2FnBody_50
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_54) decode_m2FnBody_54
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_55) decode_m2FnBody_55
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_56) decode_m2FnBody_56
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_57) decode_m2FnBody_57
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_59) decode_m2FnBody_59
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_60) decode_m2FnBody_60
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_70) decode_m2FnBody_70
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_72) decode_m2FnBody_72
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_73) decode_m2FnBody_73
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_75) decode_m2FnBody_75
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_82) decode_m2FnBody_82
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_86) decode_m2FnBody_86
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_88) decode_m2FnBody_88
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_97) decode_m2Fn_97_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_98) decode_m2Fn_98_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_99) decode_m2Fn_99_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_100) decode_m2Fn_100_Body
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_101) decode_m2FnBody_101
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_104) decode_m2FnBody_104
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_107) decode_m2FnBody_107
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_108) decode_m2FnBody_108
  have h := oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_109) decode_m2FnBody_109
  have h := oracleSound_extend_cf hcfg h h0 fuel (m2FnLookup_of_hasTable htbl m2FnLookup_112) decode_m2FnBody_112
  exact oracleSound_extend_sl hcfg h h0 (m2FnLookup_of_hasTable htbl m2FnLookup_118) decode_m2Fn_118_Body

/-! ### Explicit `FnSpec` Certifications for All 25 Remaining New Level-1 Functions -/

abbrev cert_m2_fn10_EQV_SQZ_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_10) (m2OracleL0_sound fuel)
abbrev cert_m2_fn11_VERIFY_HANDOFF_EQ (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_11) (m2OracleL0_sound fuel)
abbrev cert_m2_fn19_COL17_ACCUM2 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_19) (m2OracleL0_sound fuel)
abbrev cert_m2_fn23_UNP_3X_U64_24 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_23) (m2OracleL0_sound fuel)
abbrev cert_m2_fn28_SQZ_Q_4M (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_28) (m2OracleL0_sound fuel)
abbrev cert_m2_fn30_OBS_SQZ_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_30) (m2OracleL0_sound fuel)
abbrev cert_m2_fn33_FINALIZE_T_ROLE := m2FnSpec_of_cf (ora := m2OracleL0) (ops := m2FnOps_33) m2OracleL0_sound
abbrev cert_m2_fn39_READ_U8_LSH2 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_39) (m2OracleL0_sound fuel)
abbrev cert_m2_fn42_MERKLE_VERIFY_WRAP (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_42) (m2OracleL0_sound fuel)
abbrev cert_m2_fn47_EQ_FACTOR_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_47) (m2OracleL0_sound fuel)
abbrev cert_m2_fn49_POW6_SQUARES (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_49) (m2OracleL0_sound fuel)
abbrev cert_m2_fn50_POW6_LOOP := m2FnSpec_of_cf (ora := m2OracleL0) (ops := m2FnOps_50) m2OracleL0_sound
abbrev cert_m2_fn54_UNP_ADDE (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_54) (m2OracleL0_sound fuel)
abbrev cert_m2_fn56_MULE_PK_TOALT (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_56) (m2OracleL0_sound fuel)
abbrev cert_m2_fn57_SQZ_PK_KEEP (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_57) (m2OracleL0_sound fuel)
abbrev cert_m2_fn59_PICK_MULE_PK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_59) (m2OracleL0_sound fuel)
abbrev cert_m2_fn60_MULE_PK_ADD_CANON (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_60) (m2OracleL0_sound fuel)
abbrev cert_m2_fn70_READ_HEAD_SHARED (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_70) (m2OracleL0_sound fuel)
abbrev cert_m2_fn72_PK24_TO_17 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_72) (m2OracleL0_sound fuel)
abbrev cert_m2_fn88_COLSK (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_88) (m2OracleL0_sound fuel)
abbrev cert_m2_fn97_FOLD_T0_BASE_K5 (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_97) (m2OracleL0_sound fuel)
abbrev cert_m2_fn98_FOLD_EXT_K4 := m2FnSpec_of_cf (ora := m2OracleL0) (ops := m2FnOps_98) m2OracleL0_sound
abbrev cert_m2_fn99_FOLD_EXT_K3 := m2FnSpec_of_cf (ora := m2OracleL0) (ops := m2FnOps_99) m2OracleL0_sound
abbrev cert_m2_fn100_EVAL_EQ_POW_BASE := m2FnSpec_of_cf (ora := m2OracleL0) (ops := m2FnOps_100) m2OracleL0_sound
abbrev cert_m2_fn118_SC_DEG3_STEP (fuel : Nat) := m2FnSpec_of_sl (ops := m2FnOps_118) (m2OracleL0_sound fuel)

end CashVM.WhirM2Blake3Cert
