import VerifierSoundness.ExactRat
import VerifierSoundness.CodingTheory

/-!
# Fixed-Proof Baseline (`d28-p2-1tx-cap5`) Kernel-Checked Exact Rational Soundness

Exact rational round-by-round soundness formalization of the fixed-proof Plonky3 batch-stark
leaderboard entry `d28-p2-1tx-cap5`:
  `Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28`
matching `stark/calc/stark_bits.py` (`1.0.0`) and `d28-p2-1tx-cap5/score.json` verbatim.

**EXPLICIT ASSUMPTION ISOLATION (Key Contrast with `WhirM1V2.lean`):**
- `PublishedFriHypotheses`: published peer-reviewed theorems ONLY (`[ADK24]` Thm 1/2 items 1, 2, 5;
  `[BGKTTZ]` Cor. 5).
- `PowersBatchingHypothesis`: **explicitly isolated separate structure** representing the
  internally-reviewed-only lemma `research/pq-stark/BATCHING-PROOF.md` (powers batching via
  `[BCIKS20]` Thm 7.2 + FRI folding step `[BCIKS20]` Lem 8.2).

Compare the top-level theorem signatures directly:
- `WhirM1V2.whir_m1_v2_rbr_soundness`: requires `PublishedWhirHypotheses` ONLY.
- `FixedProofD28.d28_p2_rbr_soundness`: requires `PublishedFriHypotheses` **AND** `PowersBatchingHypothesis`.
-/

namespace VerifierSoundness.FixedProofD28
open VerifierSoundness
open PosRat

/-- Exact configuration of `d28-p2-1tx-cap5` (`vk.json` / `score.json`). -/
structure FriD28Config where
  logN : Nat := 10              -- 2^10 = 1024 trace rows before ZK doubling
  width : Nat := 17             -- 17 main columns
  mainNext : Bool := true       -- opens current and next row (2 points)
  numConstraints : Nat := 53    -- 53 AIR constraints
  maxDeg : Nat := 4             -- max constraint degree 4
  extDeg : Nat := 3             -- cubic Goldilocks extension
  logBlowup : Nat := 12         -- ρ = 2^{-12}, √ρ = 2^{-6}
  maxLogArity : Nat := 4        -- 1 fold round of arity 2^4 = 16
  logFinalPolyLen : Nat := 7    -- 2^7 = 128 final poly coeffs
  queries : Nat := 17           -- Q = 17 FRI queries
  queryPow : Nat := 28          -- 28-bit query PoW
  commitPow : Nat := 14         -- 14-bit commit/fold PoW
  batchPow : Nat := 28          -- 28-bit batch PoW
  oodPow : Nat := 0             -- 0-bit OOD PoW
  zk : Bool := true             -- HidingFriPcs enabled
  rc : Nat := 3                 -- 3 random codewords
  saltElems : Nat := 2          -- 2 Goldilocks salt elements (128 bits)
  capHeight : Nat := 5          -- Merkle cap height 5
  digestBytes : Nat := 32       -- 32-byte SHA-256
  deriving Repr

def d28Cfg : FriD28Config := {}

/-- Derived geometry matching `stark_bits.py` (`lde_log_height`, `num_chunks`, `deep_numerator`, `t_by_height`). -/
def d28LdeLogHeight : Nat := d28Cfg.logN + 1 + d28Cfg.logBlowup   -- 10 + 1 + 12 = 23
def d28K : Nat := 2 ^ (d28Cfg.logN + 1)                            -- 2048
def d28NumChunks : Nat := 8                                        -- 2^1 * 2^bit_length(3) = 8
def d28DeepNum : Nat :=                                            -- deep_numerator(4, 2048, 8, 2048, 2, 8)
  let k := d28K
  let kp := k + 2
  let d := d28Cfg.maxDeg
  let c := d28NumChunks
  max (max (d * (kp - 1) + (k - 1)) (k + (c - 1) * k + (kp - 1)))
      (max (d * (k + 1) + (k - 1)) ((c + 1) * k + 1))
def d28BatchedOpenings : Nat :=                                    -- t_by_height[23] = 6 + 40 + 48 = 94
  1 * (d28Cfg.extDeg + d28Cfg.rc) +
  2 * (d28Cfg.width + d28Cfg.rc) +
  d28NumChunks * 1 * (d28Cfg.extDeg + d28Cfg.rc)
def d28FoldHOut : Nat := d28LdeLogHeight - d28Cfg.maxLogArity      -- 23 - 4 = 19
def d28FoldArity : Nat := 2 ^ d28Cfg.maxLogArity                   -- 16

theorem d28_geometry_exact :
    d28LdeLogHeight = 23 ∧
    d28K = 2048 ∧
    d28DeepNum = 18433 ∧
    d28BatchedOpenings = 94 ∧
    d28FoldHOut = 19 ∧
    d28FoldArity = 16 := by
  decide

/-- Enumeration of the 5 IOP rounds + 6th Merkle/RO digest term for `d28-p2-1tx-cap5`. -/
inductive FriRound where
  | ali
  | deep
  | batch
  | fold1
  | query
  | digest
  deriving DecidableEq, Repr

def allFriIopRounds : List FriRound :=
  [.ali, .deep, .batch, .fold1, .query]

def allFriSecurityTerms : List FriRound :=
  allFriIopRounds ++ [.digest]

/-- Exact square-root certificates for `ρ = 2^{-12}` (`√ρ = 2^{-6}`, `1/√ρ = 2^6`, exact!). -/
def sqrtRho_d28 : SqrtUpper (invPow2 12) := sqrtUpperInvPow2Even 6
def invSqrtRho_d28 : SqrtUpper (pow2 12) := sqrtUpperPow2Even 6

/-- Exact rational round error bounds for `d28-p2-1tx-cap5` at optimal Johnson slack `m = 6`. -/
def d28Err (r : FriRound) : PosRat :=
  let m := 6
  let L := johnsonListSize m 12 23 (by decide)
  let invQ : PosRat := ⟨1, qExt3, qExt3_pos⟩
  let a0 := bciksA0 m 12 23 qExt3 qExt3_pos invSqrtRho_d28
  let b1 := bciksB1 m 12 23 qExt3 qExt3_pos invSqrtRho_d28
  match r with
  | .ali =>
      mulRed (scaleNat d28Cfg.numConstraints L) invQ
  | .deep =>
      mulRed (scaleNat d28DeepNum (mulRed L L)) invQ
  | .batch =>
      -- (t - 1) * (A0 + B1) / 2^{batchPow}, with t - 1 = 93, batchPow = 28
      PosRat.reduce (divPow2 (scaleNat (d28BatchedOpenings - 1) (addRed a0 b1)) d28Cfg.batchPow)
  | .fold1 =>
      -- ((a - 1) * A0 * 2^{2*(h_out - h_top)} + a * B1) / 2^{commitPow}
      -- h_out - h_top = 19 - 23 = -4 => factor 2^{-8} on A0; a = 16, a - 1 = 15, commitPow = 14
      let termA0 := PosRat.reduce (divPow2 (scaleNat (d28FoldArity - 1) a0) (2 * d28Cfg.maxLogArity))
      let termB1 := scaleNat d28FoldArity b1
      PosRat.reduce (divPow2 (addRed termA0 termB1) d28Cfg.commitPow)
  | .query =>
      johnsonQueryErr m 12 d28Cfg.queries d28Cfg.queryPow (by decide) sqrtRho_d28
  | .digest =>
      digestErrStandard d28Cfg.digestBytes

-- =====================================================================
-- 1. Explicitly Separated Assumption Interfaces
-- =====================================================================

/-- Published, peer-reviewed theorems used by `d28-p2-1tx-cap5` (WITHOUT powers batching):
- `[ADK24]` Thm 2 item 1 (`ali`), item 2 (`deep`), item 5 (`query`)
- `[BGKTTZ]` Cor. 5 (`digest`) -/
structure PublishedFriHypotheses (actualErr : FriRound → PosRat) (boundErr : FriRound → PosRat) : Prop where
  adk24_thm2_ali : le (actualErr .ali) (boundErr .ali)
  adk24_thm2_deep : le (actualErr .deep) (boundErr .deep)
  adk24_thm2_query : le (actualErr .query) (boundErr .query)
  bgkttz_cor5_digest : le (actualErr .digest) (boundErr .digest)

/-- **ISOLATED EXTRA HYPOTHESIS (`PowersBatchingHypothesis` = `research/pq-stark/BATCHING-PROOF.md`):**
Plonky3's single-challenge powers batching (`1, α, α², ...`) and FRI arity-16 fold step
rely on `[BCIKS20]` Thm 7.2 + Lemma 8.2 combined via the repo-internal `BATCHING-PROOF.md`
(internally reviewed only, not externally peer-reviewed; see `stark/calc/stark_bits.py` lines 39–41).
`WhirM1V2.lean` does NOT depend on this hypothesis! -/
structure PowersBatchingHypothesis (actualErr : FriRound → PosRat) (boundErr : FriRound → PosRat) : Prop where
  bciks20_thm7_2_powers_batch : le (actualErr .batch) (boundErr .batch)
  bciks20_lem8_2_powers_fold1 : le (actualErr .fold1) (boundErr .fold1)

-- =====================================================================
-- 2. Kernel-Checked Per-Round, Binding-Round & Union-Bound Proofs
-- =====================================================================

/-- **THEOREM (`d28-p2-1tx-cap5`, all 6 security terms ≥ 128 bits):**
Every single round (`ali`, `deep`, `batch`, `fold1`, `query`) and the 32-byte SHA-256
`digest` term satisfies `ε_r ≤ 2^{-128}`. -/
theorem d28_p2_every_round_ge_128 :
    ∀ r : FriRound, BitsAtLeast (d28Err r) 128 := by
  intro r
  cases r <;> decide

/-- **THEOREM (`query` is the exact binding IOP round for `d28-p2-1tx-cap5`):**
Every IOP round error is `≤ d28Err .query`, and `d28Err .query` satisfies `ε^{30} ≤ 2^{-3841}`
(certifying `≥ 128.0333` bits; exact value `128.0369` bits). -/
theorem d28_p2_query_is_binding :
    (∀ r ∈ allFriIopRounds, le (d28Err r) (d28Err .query)) ∧
    FractionalBitsAtLeast (d28Err .query) 3841 30 := by
  constructor
  · intro r hr
    cases r with
    | digest => simp [allFriIopRounds] at hr
    | _ => decide
  · have hscaled : le (pow (mul (d28Err .query) (pow2 128)) 30) (invPow2 1) := by decide
    exact fractionalBits_of_scaled (b := 128) (rem := 1) (d := 30) hscaled

/-- Exact 5-round union sum of `d28-p2-1tx-cap5`'s IOP rounds. -/
def d28Union5 : PosRat :=
  sumList (allFriIopRounds.map d28Err)

/-- **THEOREM (Exact Union Sum of `d28-p2-1tx-cap5`):**
`2^{-128} < ∑_{r=1}^{5} ε_r ≤ 2^{-127.3} < 2^{-127}` (exact: `127.3078` bits). -/
theorem d28_p2_union5_exact_band :
    BitsAtLeast d28Union5 127 ∧
    FractionalBitsAtLeast d28Union5 1273 10 ∧
    lt (invPow2 128) d28Union5 := by
  refine ⟨by decide, ?_, by decide⟩
  have hscaled : le (pow (mul d28Union5 (pow2 127)) 10) (invPow2 3) := by decide
  exact fractionalBits_of_scaled (b := 127) (rem := 3) (d := 10) hscaled

/-- **END-TO-END THEOREM (`d28_p2_rbr_soundness` — Explicitly Requires `PowersBatchingHypothesis`):**
Given `PublishedFriHypotheses` **AND** `PowersBatchingHypothesis` (`BATCHING-PROOF.md`),
every one of `d28-p2-1tx-cap5`'s 6 security terms satisfies `actualErr r ≤ 2^{-128}`
and every IOP round satisfies `actualErr r ≤ 2^{-128.0333}`. -/
theorem d28_p2_rbr_soundness
    (actualErr : FriRound → PosRat)
    (Hpub : PublishedFriHypotheses actualErr d28Err)
    (Hbatch : PowersBatchingHypothesis actualErr d28Err) :
    (∀ r : FriRound, BitsAtLeast (actualErr r) 128) ∧
    (∀ r ∈ allFriIopRounds, FractionalBitsAtLeast (actualErr r) 3841 30) := by
  have hle : ∀ r : FriRound, le (actualErr r) (d28Err r) := by
    intro r
    cases r with
    | ali    => exact Hpub.adk24_thm2_ali
    | deep   => exact Hpub.adk24_thm2_deep
    | batch  => exact Hbatch.bciks20_thm7_2_powers_batch
    | fold1  => exact Hbatch.bciks20_lem8_2_powers_fold1
    | query  => exact Hpub.adk24_thm2_query
    | digest => exact Hpub.bgkttz_cor5_digest
  refine ⟨?_, ?_⟩
  · intro r
    exact le_trans (hle r) (d28_p2_every_round_ge_128 r)
  · intro r hr
    have h1 := le_trans (hle r) (d28_p2_query_is_binding.1 r hr)
    exact le_trans (pow_le_pow h1 30) d28_p2_query_is_binding.2

end VerifierSoundness.FixedProofD28
