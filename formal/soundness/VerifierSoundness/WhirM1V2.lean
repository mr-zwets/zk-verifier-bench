import VerifierSoundness.ExactRat
import VerifierSoundness.CodingTheory

/-!
# WHIR-M1 v2 (`whir-m1-v2`) Kernel-Checked Exact Rational Soundness

Complete exact rational formalization of all 17 security terms (16 IOP round error bounds
+ SHA-256 Merkle/RO digest term) for `whir-m1-v2` (`M0 = 16`, `ell0 = 10`, `K = [5, 4]`,
`Q = [21, 15]`, `fold_pow = [22, 23]`, `query_pow = [26, 26]`, `ood = [1]`, `shrink = [1]`,
`digest = 32 B`, Goldilocks `F_{p^3}`), matching `stark/calc/whir_bits.py` verbatim.

- **ZERO `Float`**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `BATCHING-PROOF.md` dependency**.
- Every published theorem assumption (`[BCIKS20]` Thm 7.4, `[ACFY25]` Thm 4.8/5.1/5.6 & Lem 5.3/5.5,
  Schwartz-Zippel, Lund et al. Sumcheck, `[BGKTTZ]` Cor. 5) is isolated in `PublishedWhirHypotheses`.
- Proves:
  1. Every individual round error (standard Johnson `μ = [8, 5]`): `ε_r ≤ 2^{-128}` and `ε_r ≤ 2^{-128.9}`.
  2. Every individual round error (conservative multifold `μ = [5, 4]`): `ε_r ≤ 2^{-128}` and `ε_r ≤ 2^{-128.1}`.
  3. Exact union-bound characterization for `whir-m1-v2`:
     `2^{-128} < ∑_{r=1}^{16} ε_r ≤ 2^{-127.25} < 2^{-127}` (exact: `127.2586` bits),
     and full per-step multiplicity sum `≤ 2^{-125.8}` (`125.8988` bits).
  4. Exact zero-extra-byte PoW-only upgrade theorems for `whir-m1-v3`:
     - `fold_pow = [23, 24], query_pow = [27, 27]` ⇒ 16-round union sum `≤ 2^{-128.25} < 2^{-128}`!
     - `fold_pow = [25, 25], query_pow = [28, 28]` (within 28-bit cap!) ⇒ BOTH full per-step
       multiplicity union sum (`≤ 2^{-128.4}`) AND conservative multifold union sum (`≤ 2^{-128.5}`)
       strictly beat `2^{-128}` with **0 extra proof bytes**!
-/

namespace VerifierSoundness.WhirM1V2
open VerifierSoundness
open PosRat

/-- Exact configuration record for a 2-round WHIR + Outer Multilinear AIR instance. -/
structure WhirConfig where
  m0 : Nat
  ell0 : Nat
  k0 : Nat
  k1 : Nat
  shrink0 : Nat
  ood0 : Nat
  q0 : Nat
  q1 : Nat
  foldPow0 : Nat
  foldPow1 : Nat
  queryPow0 : Nat
  queryPow1 : Nat
  oodPow0 : Nat
  combPow0 : Nat
  digestBytes : Nat
  -- Outer AIR parameters
  logRows : Nat
  width : Nat
  nextCols : Nat
  numConstraints : Nat
  maxDeg : Nat
  nEta : Nat
  multifoldConservative : Bool
  deriving Repr

/-- Exact `whir-m1-v2` parameters from `whir-m1-v2/claims.json` (standard Johnson regime). -/
def v2StdConfig : WhirConfig where
  m0 := 16
  ell0 := 10
  k0 := 5
  k1 := 4
  shrink0 := 1
  ood0 := 1
  q0 := 21
  q1 := 15
  foldPow0 := 22
  foldPow1 := 23
  queryPow0 := 26
  queryPow1 := 26
  oodPow0 := 0
  combPow0 := 0
  digestBytes := 32
  logRows := 11
  width := 16
  nextCols := 8
  numConstraints := 51
  maxDeg := 4
  nEta := 7
  multifoldConservative := false

/-- Exact `whir-m1-v2` parameters with `multifoldConservative = true`. -/
def v2ConsConfig : WhirConfig :=
  { v2StdConfig with multifoldConservative := true }

/-- Zero-byte PoW-only upgrade candidate `whir-m1-v3a`: `+1` PoW bit per site (`[23, 24] / [27, 27]`). -/
def v3Union16Config : WhirConfig :=
  { v2StdConfig with foldPow0 := 23, foldPow1 := 24, queryPow0 := 27, queryPow1 := 27 }

/-- Zero-byte PoW-only upgrade candidate `whir-m1-v3b`: `foldPow = [25, 25], queryPow = [28, 28]`
(within `RULES.md §7` 28-bit PoW cap, 0 extra proof bytes, 0 extra on-chain op-cost). -/
def v3FullUnionStdConfig : WhirConfig :=
  { v2StdConfig with foldPow0 := 25, foldPow1 := 25, queryPow0 := 28, queryPow1 := 28 }

/-- Same `whir-m1-v3b` PoW profile under conservative multifold charging. -/
def v3FullUnionConsConfig : WhirConfig :=
  { v3FullUnionStdConfig with multifoldConservative := true }

/-- Derived WHIR geometry helpers. -/
def WhirConfig.logN0 (c : WhirConfig) : Nat := c.m0 + c.ell0
def WhirConfig.m1 (c : WhirConfig) : Nat := c.m0 - c.k0
def WhirConfig.logN1 (c : WhirConfig) : Nat := c.logN0 - c.shrink0
def WhirConfig.ell1 (c : WhirConfig) : Nat := c.logN1 - c.m1
def WhirConfig.mFinal (c : WhirConfig) : Nat := c.m1 - c.k1
def WhirConfig.nClaims (c : WhirConfig) : Nat := c.width + c.nextCols

/-- Verify derived `whir-m1-v2` geometry matches `claims.json` and `score.json`. -/
theorem v2_geometry_exact :
    v2StdConfig.logN0 = 26 ∧
    v2StdConfig.m1 = 11 ∧
    v2StdConfig.logN1 = 25 ∧
    v2StdConfig.ell1 = 14 ∧
    v2StdConfig.mFinal = 7 ∧
    v2StdConfig.nClaims = 24 := by
  decide

/-- Enumeration of all 16 IOP soundness rounds plus the 17th Merkle/RO digest term. -/
inductive WhirRound where
  | outer_ali_batch
  | outer_zerocheck_tau
  | outer_zerocheck_sc
  | outer_shift_beta
  | outer_shift_sc
  | outer_eval_batch
  | outer_eta_batch
  | r0_fold_pg
  | r0_sumcheck
  | r0_ood
  | r0_query
  | r0_combine
  | r1_fold_pg
  | r1_sumcheck
  | r1_query
  | final_sumcheck
  | digest
  deriving DecidableEq, Repr

/-- The 16 IOP rounds (excluding the Merkle/RO digest collision term). -/
def allIopRounds : List WhirRound :=
  [ .outer_ali_batch, .outer_zerocheck_tau, .outer_zerocheck_sc,
    .outer_shift_beta, .outer_shift_sc, .outer_eval_batch, .outer_eta_batch,
    .r0_fold_pg, .r0_sumcheck, .r0_ood, .r0_query, .r0_combine,
    .r1_fold_pg, .r1_sumcheck, .r1_query, .final_sumcheck ]

/-- All 17 security terms (16 IOP rounds + SHA-256 digest term). -/
def allSecurityTerms : List WhirRound :=
  allIopRounds ++ [.digest]

/-- Per-step multiplicity of each IOP round in the full interactive transcript
(counting 11 Zerocheck SC rounds, 11 Shift SC rounds, `k0 = 5` R0 folds/SCs,
`k1 = 4` R1 folds/SCs, and `mFinal = 7` Final SC rounds). -/
def stepMultiplicity (c : WhirConfig) : WhirRound → Nat
  | .outer_ali_batch     => 1
  | .outer_zerocheck_tau => 1
  | .outer_zerocheck_sc  => c.logRows
  | .outer_shift_beta    => 1
  | .outer_shift_sc      => c.logRows
  | .outer_eval_batch    => 1
  | .outer_eta_batch     => 1
  | .r0_fold_pg          => if c.multifoldConservative then 1 else c.k0
  | .r0_sumcheck         => c.k0
  | .r0_ood              => 1
  | .r0_query            => 1
  | .r0_combine          => 1
  | .r1_fold_pg          => if c.multifoldConservative then 1 else c.k1
  | .r1_sumcheck         => c.k1
  | .r1_query            => 1
  | .final_sumcheck      => c.mFinal
  | .digest              => 1

/-- Exact rational error bound for every one of the 17 terms of a 2-round WHIR config
with Johnson slack parameters `(mu0, mu1)` and kernel-verified square-root certificates. -/
def roundError (c : WhirConfig) (mu0 mu1 : Nat)
    (hmu0 : 0 < mu0) (hmu1 : 0 < mu1)
    (hL0 : 2 * mu0 * 2 ^ c.ell0 < 2 ^ c.logN0)
    (hL1 : 2 * mu1 * 2 ^ c.ell1 < 2 ^ c.logN1)
    (sqrtRho0 : SqrtUpper (invPow2 c.ell0))
    (invSqrtRho0 : SqrtUpper (pow2 c.ell0))
    (sqrtRho1 : SqrtUpper (invPow2 c.ell1))
    (invSqrtRho1 : SqrtUpper (pow2 c.ell1))
    (r : WhirRound) : PosRat :=
  let L0 := johnsonListSize mu0 c.ell0 c.logN0 hL0
  let L1 := johnsonListSize mu1 c.ell1 c.logN1 hL1
  let invQ : PosRat := ⟨1, qExt3, qExt3_pos⟩
  match r with
  | .outer_ali_batch =>
      mulRed (scaleNat (max (c.numConstraints - 1) 1) L0) invQ
  | .outer_zerocheck_tau =>
      mulRed (scaleNat (max c.logRows 1) L0) invQ
  | .outer_zerocheck_sc =>
      mulRed (scaleNat (c.maxDeg + 1) L0) invQ
  | .outer_shift_beta =>
      mulRed (scaleNat (max (c.nextCols - 1) 1) L0) invQ
  | .outer_shift_sc =>
      mulRed (scaleNat 2 L0) invQ
  | .outer_eval_batch =>
      mulRed (scaleNat (max (c.nClaims - 1) 1) L0) invQ
  | .outer_eta_batch =>
      mulRed (scaleNat (max (c.nEta - 1) 1) L0) invQ
  | .r0_fold_pg =>
      let a0 := bciksA0 mu0 c.ell0 (c.logN0 - 1) qExt3 qExt3_pos invSqrtRho0
      let b1 := bciksB1 mu0 c.ell0 (c.logN0 - 1) qExt3 qExt3_pos invSqrtRho0
      let base := addRed a0 b1
      let scaled := if c.multifoldConservative then scaleNat (max (2 ^ c.k0 - 1) 1) base else base
      PosRat.reduce (divPow2 scaled c.foldPow0)
  | .r0_sumcheck =>
      mulRed (scaleNat 2 L0) invQ
  | .r0_ood =>
      -- (1/2) * L1 * (L1 - 1) * (2^{m1} / q)^{s_ood} / 2^{oodPow0}
      -- For s_ood = 1: L1 * (L1 - 1) * 2^{m1} / (2 * q * 2^{oodPow0})
      let L1m1 := PosRat.sub L1 PosRat.one
      let pairs := PosRat.reduce (divPow2 (mulRed L1 L1m1) 1)
      let evalProb := PosRat.pow ⟨2 ^ c.m1, qExt3, qExt3_pos⟩ c.ood0
      PosRat.reduce (divPow2 (mulRed pairs evalProb) c.oodPow0)
  | .r0_query =>
      johnsonQueryErr mu0 c.ell0 c.q0 c.queryPow0 hmu0 sqrtRho0
  | .r0_combine =>
      let nComb := max (c.ood0 + c.q0) 1
      PosRat.reduce (divPow2 (mulRed (scaleNat nComb L1) invQ) c.combPow0)
  | .r1_fold_pg =>
      let a0 := bciksA0 mu1 c.ell1 (c.logN1 - 1) qExt3 qExt3_pos invSqrtRho1
      let b1 := bciksB1 mu1 c.ell1 (c.logN1 - 1) qExt3 qExt3_pos invSqrtRho1
      let base := addRed a0 b1
      let scaled := if c.multifoldConservative then scaleNat (max (2 ^ c.k1 - 1) 1) base else base
      PosRat.reduce (divPow2 scaled c.foldPow1)
  | .r1_sumcheck =>
      mulRed (scaleNat 2 L1) invQ
  | .r1_query =>
      johnsonQueryErr mu1 c.ell1 c.q1 c.queryPow1 hmu1 sqrtRho1
  | .final_sumcheck =>
      PosRat.reduce ⟨2, qExt3, qExt3_pos⟩
  | .digest =>
      digestErrStandard c.digestBytes

-- =====================================================================
-- Exact square-root certificates for `whir-m1-v2` (ell0 = 10, ell1 = 14)
-- Because both `ell0 = 2 * 5` and `ell1 = 2 * 7` are even, the square-root
-- certificates are EXACT equalities (`√ρ₀ = 2^{-5}`, `√ρ₁ = 2^{-7}`).
-- =====================================================================

def sqrtRho0_v2 : SqrtUpper (invPow2 10) := sqrtUpperInvPow2Even 5
def invSqrtRho0_v2 : SqrtUpper (pow2 10) := sqrtUpperPow2Even 5
def sqrtRho1_v2 : SqrtUpper (invPow2 14) := sqrtUpperInvPow2Even 7
def invSqrtRho1_v2 : SqrtUpper (pow2 14) := sqrtUpperPow2Even 7

/-- Exact round error function for `whir-m1-v2` standard Johnson (`μ = [8, 5]`). -/
def v2StdErr (r : WhirRound) : PosRat :=
  roundError v2StdConfig 8 5 (by decide) (by decide) (by decide) (by decide)
    sqrtRho0_v2 invSqrtRho0_v2 sqrtRho1_v2 invSqrtRho1_v2 r

/-- Exact round error function for `whir-m1-v2` conservative multifold (`μ = [5, 4]`). -/
def v2ConsErr (r : WhirRound) : PosRat :=
  roundError v2ConsConfig 5 4 (by decide) (by decide) (by decide) (by decide)
    sqrtRho0_v2 invSqrtRho0_v2 sqrtRho1_v2 invSqrtRho1_v2 r

/-- Exact round error function for `whir-m1-v3a` (`foldPow=[23,24], queryPow=[27,27]`, `μ=[8,5]`). -/
def v3aStdErr (r : WhirRound) : PosRat :=
  roundError v3Union16Config 8 5 (by decide) (by decide) (by decide) (by decide)
    sqrtRho0_v2 invSqrtRho0_v2 sqrtRho1_v2 invSqrtRho1_v2 r

/-- Exact round error function for `whir-m1-v3b` standard (`foldPow=[25,25], queryPow=[28,28]`, `μ=[8,5]`). -/
def v3bStdErr (r : WhirRound) : PosRat :=
  roundError v3FullUnionStdConfig 8 5 (by decide) (by decide) (by decide) (by decide)
    sqrtRho0_v2 invSqrtRho0_v2 sqrtRho1_v2 invSqrtRho1_v2 r

/-- Exact round error function for `whir-m1-v3b` conservative (`foldPow=[25,25], queryPow=[28,28]`, `μ=[5,4]`). -/
def v3bConsErr (r : WhirRound) : PosRat :=
  roundError v3FullUnionConsConfig 5 4 (by decide) (by decide) (by decide) (by decide)
    sqrtRho0_v2 invSqrtRho0_v2 sqrtRho1_v2 invSqrtRho1_v2 r

-- =====================================================================
-- 1. Published Theorem Interfaces (ZERO `BATCHING-PROOF.md` dependency!)
-- =====================================================================

/-- Documented published-theorem interface for WHIR-M1 v2 round-by-round soundness.
Every single bound is justified exclusively by published peer-reviewed theorems:
- `[BCIKS20]` Thm 7.4 (Johnson-regime proximity gap for binary fold lines)
- `[ACFY25]` Thm 4.8 (Johnson-regime Mutual Correlated Agreement)
- `[ACFY25]` Thm 5.1 & 5.6 (RBR soundness of WHIR folding, sumchecks, queries)
- `[ACFY25]` Lem 5.3 (OOD uniqueness over Johnson list) & Lem 5.5 (constraint combination)
- Schwartz-Zippel & Lund et al. Sumcheck (outer multilinear AIR & final sumcheck)
- `[BGKTTZ]` Cor. 5 (SHA-256 Merkle/RO digest collision bound)

Crucially, there is NO `PowersBatchingHypothesis` / `BATCHING-PROOF.md` field here. -/
structure PublishedWhirHypotheses (actualErr : WhirRound → PosRat) (boundErr : WhirRound → PosRat) : Prop where
  /-- `[ACFY25]` Thm 5.1 list-size union bound + Schwartz-Zippel (outer AIR / shift / eval / eta). -/
  outer_schwartz_zippel :
    le (actualErr .outer_ali_batch) (boundErr .outer_ali_batch) ∧
    le (actualErr .outer_zerocheck_tau) (boundErr .outer_zerocheck_tau) ∧
    le (actualErr .outer_shift_beta) (boundErr .outer_shift_beta) ∧
    le (actualErr .outer_eval_batch) (boundErr .outer_eval_batch) ∧
    le (actualErr .outer_eta_batch) (boundErr .outer_eta_batch)
  /-- `[ACFY25]` Thm 5.1 list-size union bound + Lund et al. Sumcheck (outer Zerocheck & Shift). -/
  outer_lund_sumcheck :
    le (actualErr .outer_zerocheck_sc) (boundErr .outer_zerocheck_sc) ∧
    le (actualErr .outer_shift_sc) (boundErr .outer_shift_sc)
  /-- `[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8 / 5.1 (Johnson-regime MCA for binary folds). -/
  bciks20_acfy25_fold_mca :
    le (actualErr .r0_fold_pg) (boundErr .r0_fold_pg) ∧
    le (actualErr .r1_fold_pg) (boundErr .r1_fold_pg)
  /-- `[ACFY25]` Thm 5.1 (WHIR internal degree-2 sumcheck) + Lund et al. (explicit final poly). -/
  acfy25_whir_sumcheck :
    le (actualErr .r0_sumcheck) (boundErr .r0_sumcheck) ∧
    le (actualErr .r1_sumcheck) (boundErr .r1_sumcheck) ∧
    le (actualErr .final_sumcheck) (boundErr .final_sumcheck)
  /-- `[ACFY25]` Lem 5.3 (OOD sampling) & Lem 5.5 (CRS constraint combination). -/
  acfy25_ood_and_combine :
    le (actualErr .r0_ood) (boundErr .r0_ood) ∧
    le (actualErr .r0_combine) (boundErr .r0_combine)
  /-- `[ACFY25]` Thm 5.1 / 5.6 (Johnson-regime query soundness). -/
  acfy25_query_soundness :
    le (actualErr .r0_query) (boundErr .r0_query) ∧
    le (actualErr .r1_query) (boundErr .r1_query)
  /-- `[BGKTTZ]` Cor. 5 (SHA-256 Merkle/RO digest collision term). -/
  bgkttz_cor5_digest :
    le (actualErr .digest) (boundErr .digest)

/-- Every round's actual error is bounded by its exact rational formula under `PublishedWhirHypotheses`. -/
theorem PublishedWhirHypotheses.round_le {actualErr boundErr : WhirRound → PosRat}
    (H : PublishedWhirHypotheses actualErr boundErr) (r : WhirRound) :
    le (actualErr r) (boundErr r) := by
  cases r with
  | outer_ali_batch     => exact H.outer_schwartz_zippel.1
  | outer_zerocheck_tau => exact H.outer_schwartz_zippel.2.1
  | outer_zerocheck_sc  => exact H.outer_lund_sumcheck.1
  | outer_shift_beta    => exact H.outer_schwartz_zippel.2.2.1
  | outer_shift_sc      => exact H.outer_lund_sumcheck.2
  | outer_eval_batch    => exact H.outer_schwartz_zippel.2.2.2.1
  | outer_eta_batch     => exact H.outer_schwartz_zippel.2.2.2.2
  | r0_fold_pg          => exact H.bciks20_acfy25_fold_mca.1
  | r0_sumcheck         => exact H.acfy25_whir_sumcheck.1
  | r0_ood              => exact H.acfy25_ood_and_combine.1
  | r0_query            => exact H.acfy25_query_soundness.1
  | r0_combine          => exact H.acfy25_ood_and_combine.2
  | r1_fold_pg          => exact H.bciks20_acfy25_fold_mca.2
  | r1_sumcheck         => exact H.acfy25_whir_sumcheck.2.1
  | r1_query            => exact H.acfy25_query_soundness.2
  | final_sumcheck      => exact H.acfy25_whir_sumcheck.2.2
  | digest              => exact H.bgkttz_cor5_digest

-- =====================================================================
-- 2. Kernel-Checked Per-Round Soundness Proofs for `whir-m1-v2`
-- =====================================================================

/-- **THEOREM (Standard Johnson, all 17 security terms ≥ 128 bits):**
Every single one of `whir-m1-v2`'s 16 IOP round error terms AND its 256-bit SHA-256 digest
term satisfies `ε_r ≤ 2^{-128}` (`RULES.md §7` `λ_IOP = min_r (-log₂ ε_r) ≥ 128`). -/
theorem whir_m1_v2_every_round_ge_128 :
    ∀ r : WhirRound, BitsAtLeast (v2StdErr r) 128 := by
  intro r
  cases r <;> decide

/-- **THEOREM (Standard Johnson, all 16 IOP rounds ≥ 128.9 bits):**
Every single one of `whir-m1-v2`'s 16 IOP round errors satisfies `ε_r^{10} ≤ 2^{-1289}`
(exact fractional-bit lower bound `-log₂ ε_r ≥ 128.9`; binding round `r1_query` is `128.9374` bits). -/
theorem whir_m1_v2_every_iop_round_ge_128_9 :
    ∀ r ∈ allIopRounds, FractionalBitsAtLeast (v2StdErr r) 1289 10 := by
  intro r hr
  have hscaled : le (pow (mul (v2StdErr r) (pow2 128)) 10) (invPow2 9) := by
    cases r with
    | digest => simp [allIopRounds] at hr
    | _ => decide
  exact fractionalBits_of_scaled (b := 128) (rem := 9) (d := 10) hscaled

/-- **THEOREM (Conservative Multifold, all 17 security terms ≥ 128 bits):**
Even when charging the full `(2^{k_i} - 1)` parameterized-curve factor (`31×` in R0, `15×` in R1)
with slack `μ = [5, 4]`, every single one of `whir-m1-v2`'s 17 security terms satisfies `ε_r ≤ 2^{-128}`! -/
theorem whir_m1_v2_conservative_every_round_ge_128 :
    ∀ r : WhirRound, BitsAtLeast (v2ConsErr r) 128 := by
  intro r
  cases r <;> decide

/-- **THEOREM (Conservative Multifold, all 16 IOP rounds ≥ 128.1 bits):**
Under conservative multifold charging, every IOP round satisfies `ε_r^{10} ≤ 2^{-1281}`
(binding round `r0_query` is `128.1124` bits). -/
theorem whir_m1_v2_conservative_every_iop_round_ge_128_1 :
    ∀ r ∈ allIopRounds, FractionalBitsAtLeast (v2ConsErr r) 1281 10 := by
  intro r hr
  have hscaled : le (pow (mul (v2ConsErr r) (pow2 128)) 10) (invPow2 1) := by
    cases r with
    | digest => simp [allIopRounds] at hr
    | _ => decide
  exact fractionalBits_of_scaled (b := 128) (rem := 1) (d := 10) hscaled

-- =====================================================================
-- 3. Exact Total Union-Bound Analysis for `whir-m1-v2`
-- =====================================================================

/-- Exact rational sum of all 16 IOP round error bounds for `whir-m1-v2` (standard Johnson). -/
def v2StdUnion16 : PosRat :=
  sumList (allIopRounds.map v2StdErr)

/-- Exact rational sum of all 16 IOP round error bounds weighted by per-step multiplicities
(11 Zerocheck SC, 11 Shift SC, 5 R0 binary folds, 5 R0 SC, 4 R1 binary folds, 4 R1 SC, 7 Final SC). -/
def v2StdUnionAllSteps : PosRat :=
  sumList (allIopRounds.map fun r => scaleNat (stepMultiplicity v2StdConfig r) (v2StdErr r))

/-- Exact rational sum of all 16 IOP round error bounds (conservative multifold). -/
def v2ConsUnion16 : PosRat :=
  sumList (allIopRounds.map v2ConsErr)

/-- **THEOREM (Exact Union-Bound Upper Bound — `whir-m1-v2` 16-round sum ≥ 127 bits):**
`∑_{r=1}^{16} ε_r ≤ 2^{-127}` (and in fact `≤ 2^{-127.25}`, matching `127.2586` bits!). -/
theorem whir_m1_v2_union16_ge_127 :
    BitsAtLeast v2StdUnion16 127 := by
  decide

theorem whir_m1_v2_union16_ge_127_25 :
    FractionalBitsAtLeast v2StdUnion16 509 4 := by
  have hscaled : le (pow (mul v2StdUnion16 (pow2 127)) 4) (invPow2 1) := by decide
  exact fractionalBits_of_scaled (b := 127) (rem := 1) (d := 4) hscaled

/-- **THEOREM (Exact Union-Bound Tightness — `whir-m1-v2` 16-round sum strictly exceeds `2^{-128}`):**
Honest kernel proof that `2^{-128} < ∑_{r=1}^{16} ε_r`: while EVERY individual round clears `128.93+` bits
(satisfying `RULES.md §7` `λ_IOP = min_r (-log₂ ε_r) ≥ 128`), the four binding rounds
(`r1_query` `128.94`, `r0_fold_pg` `128.97`, `r0_query` `129.16`, `r1_fold_pg` `130.37`) sum to
`2^{-127.2586} > 2^{-128}`. -/
theorem whir_m1_v2_union16_gt_invPow2_128 :
    lt (invPow2 128) v2StdUnion16 := by
  decide

/-- **THEOREM (Full Per-Step Multiplicity Union Bound for `whir-m1-v2`):**
Charging every individual interactive step (`5× r0_fold_pg + 4× r1_fold_pg + 38` sumcheck rounds
`+` OOD `+` combine `+` queries), the total error is `≤ 2^{-125.8}` (exact: `125.8988` bits). -/
theorem whir_m1_v2_multistep_union_ge_125_8 :
    FractionalBitsAtLeast v2StdUnionAllSteps 629 5 := by
  have hscaled : le (pow (mul v2StdUnionAllSteps (pow2 125)) 5) (invPow2 4) := by decide
  exact fractionalBits_of_scaled (b := 125) (rem := 4) (d := 5) hscaled

/-- **THEOREM (Conservative Multifold Union Bound for `whir-m1-v2`):**
Under conservative multifold charging, the total 16-round sum is `≤ 2^{-126.3}` (exact: `126.3587` bits). -/
theorem whir_m1_v2_conservative_union_ge_126_3 :
    FractionalBitsAtLeast v2ConsUnion16 1263 10 := by
  have hscaled : le (pow (mul v2ConsUnion16 (pow2 126)) 10) (invPow2 3) := by decide
  exact fractionalBits_of_scaled (b := 126) (rem := 3) (d := 10) hscaled

-- =====================================================================
-- 4. Zero-Byte PoW-Only Upgrade Theorems for `whir-m1-v3` (Strict Union Sum ≤ 2^{-128}!)
-- =====================================================================

def v3aStdUnion16 : PosRat :=
  sumList (allIopRounds.map v3aStdErr)

def v3bStdUnionAllSteps : PosRat :=
  sumList (allIopRounds.map fun r => scaleNat (stepMultiplicity v3FullUnionStdConfig r) (v3bStdErr r))

def v3bConsUnion16 : PosRat :=
  sumList (allIopRounds.map v3bConsErr)

/-- **THEOREM (`whir-m1-v3` +1-bit PoW Upgrade — 0 Extra Proof Bytes):**
Keeping identical `queries = [21, 15]` (zero extra proof bytes, zero extra on-chain op-cost)
and raising PoW by +1 bit (`fold_pow = [23, 24], query_pow = [27, 27]`) makes the
**TOTAL 16-round union sum strictly `≤ 2^{-128}`** (even `≤ 2^{-128.25}`, exact: `128.2586` bits)! -/
theorem whir_m1_v3a_union16_ge_128 :
    BitsAtLeast v3aStdUnion16 128 := by
  decide

theorem whir_m1_v3a_union16_ge_128_25 :
    FractionalBitsAtLeast v3aStdUnion16 513 4 := by
  have hscaled : le (pow (mul v3aStdUnion16 (pow2 128)) 4) (invPow2 1) := by decide
  exact fractionalBits_of_scaled (b := 128) (rem := 1) (d := 4) hscaled

/-- **THEOREM (`whir-m1-v3` Full Multi-Step & Conservative Union Bound ≥ 128 Bits — 0 Extra Proof Bytes):**
Keeping identical `queries = [21, 15]` and setting `fold_pow = [25, 25], query_pow = [28, 28]`
(all within `RULES.md §7` 28-bit PoW cap, 0 extra proof bytes!) simultaneously makes:
1. The **full per-step multiplicity union sum** (standard Johnson) `≤ 2^{-128.4} < 2^{-128}`, AND
2. The **conservative multifold union sum** `≤ 2^{-128.5} < 2^{-128}`! -/
theorem whir_m1_v3b_full_multistep_union_ge_128 :
    BitsAtLeast v3bStdUnionAllSteps 128 ∧
    FractionalBitsAtLeast v3bStdUnionAllSteps 642 5 := by
  constructor
  · decide
  · have hscaled : le (pow (mul v3bStdUnionAllSteps (pow2 128)) 5) (invPow2 2) := by decide
    exact fractionalBits_of_scaled (b := 128) (rem := 2) (d := 5) hscaled

theorem whir_m1_v3b_conservative_union_ge_128 :
    BitsAtLeast v3bConsUnion16 128 ∧
    FractionalBitsAtLeast v3bConsUnion16 257 2 := by
  constructor
  · decide
  · have hscaled : le (pow (mul v3bConsUnion16 (pow2 128)) 2) (invPow2 1) := by decide
    exact fractionalBits_of_scaled (b := 128) (rem := 1) (d := 2) hscaled

-- =====================================================================
-- 5. End-to-End Composed RBR Soundness Theorem (Published Theorems Only)
-- =====================================================================

/-- Helper: list-sum monotonicity under pointwise `PosRat.le`. -/
private theorem sumListRaw_le {α : Type} (xs : List α) (f g : α → PosRat)
    (h : ∀ x ∈ xs, le (f x) (g x)) :
    le (sumListRaw (xs.map f)) (sumListRaw (xs.map g)) := by
  induction xs with
  | nil => exact le_refl zero
  | cons x xs ih =>
    simp only [List.map_cons, sumListRaw]
    apply add_le_add
    · exact h x (List.Mem.head xs)
    · exact ih (fun y hy => h y (List.Mem.tail x hy))

/-- List-sum monotonicity for reduced `sumList`. -/
theorem sumList_le {α : Type} (xs : List α) (f g : α → PosRat)
    (h : ∀ x ∈ xs, le (f x) (g x)) :
    le (sumList (xs.map f)) (sumList (xs.map g)) := by
  have h1 := sumList_equiv_raw (xs.map f)
  have h2 := sumList_equiv_raw (xs.map g)
  exact le_of_equiv_left h1 (le_of_equiv_right (sumListRaw_le xs f g h) (equiv_symm h2))

/-- **MAIN END-TO-END THEOREM (`whir_m1_v2_rbr_soundness`):**
Assuming ONLY `PublishedWhirHypotheses` (published peer-reviewed theorems `[BCIKS20]` + `[ACFY25]`
+ Schwartz-Zippel + Lund Sumcheck + `[BGKTTZ]` — **ZERO `BATCHING-PROOF.md` dependency**):
1. Every one of the 17 security terms satisfies `actualErr r ≤ 2^{-128}` (`λ = 128`, `RULES.md §7`).
2. Every one of the 16 IOP round errors satisfies `actualErr r ≤ 2^{-128.9}` (`λ_IOP ≥ 128.9`).
3. The total summed 16-round IOP error satisfies `∑_{r=1}^{16} actualErr r ≤ 2^{-127.25} < 2^{-127}`. -/
theorem whir_m1_v2_rbr_soundness
    (actualErr : WhirRound → PosRat)
    (H : PublishedWhirHypotheses actualErr v2StdErr) :
    (∀ r : WhirRound, BitsAtLeast (actualErr r) 128) ∧
    (∀ r ∈ allIopRounds, FractionalBitsAtLeast (actualErr r) 1289 10) ∧
    FractionalBitsAtLeast (sumList (allIopRounds.map actualErr)) 509 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact le_trans (H.round_le r) (whir_m1_v2_every_round_ge_128 r)
  · intro r hr
    have hle := H.round_le r
    have hpow := pow_le_pow hle 10
    exact le_trans hpow (whir_m1_v2_every_iop_round_ge_128_9 r hr)
  · have hsum : le (sumList (allIopRounds.map actualErr)) v2StdUnion16 :=
      sumList_le allIopRounds actualErr v2StdErr (fun r _ => H.round_le r)
    exact le_trans (pow_le_pow hsum 4) whir_m1_v2_union16_ge_127_25

end VerifierSoundness.WhirM1V2
