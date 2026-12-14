import VerifierSoundness.ExactRat

/-!
# Shared Exact Coding-Theory Primitives (`[BCIKS20]`, `[ACFY25]`, `[ADK24]`, `[BGKTTZ]`)

Pure Lean 4 exact rational implementations of the coding-theory error formulas shared by
`stark/calc/whir_bits.py` and `stark/calc/stark_bits.py`, with ZERO floating-point arithmetic.
Every square root (`√ρ` and `1/√ρ`) is passed as a kernel-checked `PosRat.SqrtUpper` certificate
so all error bounds are provably conservative upper bounds (and exact whenever `logInvRate` is even).
-/

namespace VerifierSoundness
open PosRat

/-- Goldilocks base prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
def pGoldilocks : Nat := 2 ^ 64 - 2 ^ 32 + 1

/-- Cubic extension degree `D = 3` (`F_{p^3} = F_p[X]/(X^3 - 7)`). -/
def extDeg : Nat := 3

/-- Extension field cardinality `|F| = p^3`. -/
def qExt3 : Nat := pGoldilocks ^ extDeg

theorem pGoldilocks_pos : 0 < pGoldilocks := by decide
theorem qExt3_pos : 0 < qExt3 := by decide

/-- Conservative Johnson list-size bound `[ADK]` Thm 2 / `[BCIKS20]`:
`L(μ, ρ, N) = μ / (ρ - 2μ / N) = (μ * N * 2^ℓ) / (N - 2μ * 2^ℓ)` where `ρ = 2^{-ℓ}`, `N = 2^{logN}`.
Requires `2 * μ * 2^ℓ < 2^{logN}` (ensuring strictly positive denominator). -/
def johnsonListSize (mu logInvRate logN : Nat)
    (h : 2 * mu * 2 ^ logInvRate < 2 ^ logN) : PosRat :=
  PosRat.reduce
    ⟨mu * 2 ^ logN * 2 ^ logInvRate,
     2 ^ logN - 2 * mu * 2 ^ logInvRate,
     Nat.sub_pos_of_lt h⟩

/-- Unreduced form of `johnsonListSize` (for transparent equational reasoning). -/
def johnsonListSizeRaw (mu logInvRate logN : Nat)
    (h : 2 * mu * 2 ^ logInvRate < 2 ^ logN) : PosRat :=
  ⟨mu * 2 ^ logN * 2 ^ logInvRate,
   2 ^ logN - 2 * mu * 2 ^ logInvRate,
   Nat.sub_pos_of_lt h⟩

theorem johnsonListSize_equiv (mu logInvRate logN : Nat)
    (h : 2 * mu * 2 ^ logInvRate < 2 ^ logN) :
    equiv (johnsonListSize mu logInvRate logN h) (johnsonListSizeRaw mu logInvRate logN h) :=
  reduce_equiv _

/-- `[BCIKS20]` Thm 7.4 first proximity-gap term:
`A0(μ, ρ, N, q) = (μ + 1/2)^7 * N^2 / (3 * ρ^{3/2} * q) = ((2μ + 1)^7 * N^2 / (384 * q)) * (1/√ρ)^3`.
Uses a kernel-checked `SqrtUpper (pow2 logInvRate)` certificate for `1/√ρ`. -/
def bciksA0 (mu logInvRate logN q : Nat) (hq : 0 < q)
    (invSqrtRho : SqrtUpper (pow2 logInvRate)) : PosRat :=
  let coeff : PosRat :=
    ⟨(2 * mu + 1) ^ 7 * (2 ^ logN) ^ 2, 384 * q, Nat.mul_pos (by decide) hq⟩
  mulRed coeff (pow invSqrtRho.val 3)

/-- `[BCIKS20]` Thm 7.2 / 7.4 second (weighted-agreement) term:
`B1(μ, ρ, N, q) = (2μ + 1) * (N + 1) / (√ρ * q) = ((2μ + 1) * (N + 1) / q) * (1/√ρ)`.
Uses a kernel-checked `SqrtUpper (pow2 logInvRate)` certificate for `1/√ρ`. -/
def bciksB1 (mu logInvRate logN q : Nat) (hq : 0 < q)
    (invSqrtRho : SqrtUpper (pow2 logInvRate)) : PosRat :=
  let coeff : PosRat :=
    ⟨(2 * mu + 1) * (2 ^ logN + 1), q, hq⟩
  mulRed coeff invSqrtRho.val

/-- Johnson-regime per-query acceptance probability `θ = √ρ * (1 + 1 / (2μ)) = √ρ * (2μ + 1) / (2μ)`.
Uses a kernel-checked `SqrtUpper (invPow2 logInvRate)` certificate for `√ρ`. -/
def johnsonQueryTheta (mu logInvRate : Nat) (hmu : 0 < mu)
    (sqrtRho : SqrtUpper (invPow2 logInvRate)) : PosRat :=
  let factor : PosRat := ⟨2 * mu + 1, 2 * mu, Nat.mul_pos (by decide) hmu⟩
  mulRed sqrtRho.val factor

/-- Johnson-regime query soundness error `θ^t / 2^{queryPow}`. -/
def johnsonQueryErr (mu logInvRate queries queryPow : Nat) (hmu : 0 < mu)
    (sqrtRho : SqrtUpper (invPow2 logInvRate)) : PosRat :=
  PosRat.reduce (divPow2 (pow (johnsonQueryTheta mu logInvRate hmu sqrtRho) queries) queryPow)

/-- Standard Merkle/RO collision term (`4 * h` bits for `h`-byte SHA-256 digest): `2^{-4h}`. -/
def digestErrStandard (digestBytes : Nat) : PosRat :=
  invPow2 (4 * digestBytes)

/-- Strict `[BGKTTZ]` Cor. 5 collision term squared: `ε_strict^2 = 3 * 2^{-8h}`
(corresponding to `4h - log₂(3)/2 ≈ 127.2075` bits for `h = 32`). -/
def digestErrStrictSq (digestBytes : Nat) : PosRat :=
  ⟨3, 2 ^ (8 * digestBytes), Nat.two_pow_pos _⟩

/-- For 32-byte SHA-256, standard digest bound achieves exact 128 bits (`2^{-128}`). -/
theorem sha256_digest_standard_128 : BitsAtLeast (digestErrStandard 32) 128 := by
  decide

/-- For 32-byte SHA-256, strict `[BGKTTZ]` Cor. 5 satisfies `ε_strict^10 ≤ 2^{-1272}`,
certifying strictly `≥ 127.2` bits (exact value `127.2075...` bits) without floating point.
Factored cleanly via `(ε_strict^2 * 2^254)^5 = (3/4)^5 = 243/1024 ≤ 2^{-2}` (`254 * 5 + 2 = 1272`). -/
theorem sha256_digest_strict_ge_127_2 :
    FractionalBitsAtLeast (digestErrStrictSq 32) 1272 5 := by
  have hscaled : le (pow (mul (digestErrStrictSq 32) (pow2 254)) 5) (invPow2 2) := by decide
  exact fractionalBits_of_scaled (b := 254) (rem := 2) (d := 5) hscaled

end VerifierSoundness
