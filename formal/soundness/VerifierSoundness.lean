import VerifierSoundness.ExactRat
import VerifierSoundness.CodingTheory
import VerifierSoundness.WhirM1V2
import VerifierSoundness.WhirZK
import VerifierSoundness.WhirM1D13
import VerifierSoundness.FixedProofD28

/-!
# VerifierSoundness — Top-Level Kernel-Checked Cryptographic Soundness & ZK Suite

Re-exports all formalization modules:
- `VerifierSoundness.ExactRat`: exact positive rational arithmetic & kernel-checked `SqrtUpper` bounds.
- `VerifierSoundness.CodingTheory`: Goldilocks `F_{p^3}`, `[BCIKS20]` Johnson list size, `A0`, `B1`, query & digest bounds.
- `VerifierSoundness.WhirM1V2`: `whir-m1-v2` (published theorems ONLY), conservative multifold, exact union bounds, and zero-byte `whir-m1-v3` PoW-only upgrade theorems.
- `VerifierSoundness.WhirZK`: `B1`–`B3` zero-knowledge structural counting & algebraic one-time-pad bijection theorems.
- `VerifierSoundness.FixedProofD28`: `d28-p2-1tx-cap5` with explicitly isolated `PowersBatchingHypothesis` (`BATCHING-PROOF.md`).
-/

namespace VerifierSoundness

/-- Side-by-side summary theorem contrasting the exact assumption footprints:
- `whir-m1-v2` achieves `≥ 128.9` bits per IOP round (`≥ 128` bits including digest)
  using **published peer-reviewed theorems ONLY** (`PublishedWhirHypotheses`).
- `d28-p2-1tx-cap5` achieves `≥ 128.033` bits per IOP round (`≥ 128` bits including digest)
  only when supplied with **BOTH** `PublishedFriHypotheses` **AND** the repo-internal
  `PowersBatchingHypothesis` (`BATCHING-PROOF.md`). -/
theorem whir_vs_d28_soundness_contrast
    (whirActual : WhirM1V2.WhirRound → PosRat)
    (d28Actual : FixedProofD28.FriRound → PosRat)
    (hWhir : WhirM1V2.PublishedWhirHypotheses whirActual WhirM1V2.v2StdErr)
    (hD28Pub : FixedProofD28.PublishedFriHypotheses d28Actual FixedProofD28.d28Err)
    (hD28Batch : FixedProofD28.PowersBatchingHypothesis d28Actual FixedProofD28.d28Err) :
    (∀ r, PosRat.BitsAtLeast (whirActual r) 128) ∧
    (∀ r ∈ WhirM1V2.allIopRounds, PosRat.FractionalBitsAtLeast (whirActual r) 1289 10) ∧
    (∀ r, PosRat.BitsAtLeast (d28Actual r) 128) ∧
    (∀ r ∈ FixedProofD28.allFriIopRounds, PosRat.FractionalBitsAtLeast (d28Actual r) 3841 30) := by
  have hw := WhirM1V2.whir_m1_v2_rbr_soundness whirActual hWhir
  have hd := FixedProofD28.d28_p2_rbr_soundness d28Actual hD28Pub hD28Batch
  exact ⟨hw.1, hw.2.1, hd.1, hd.2⟩

end VerifierSoundness
