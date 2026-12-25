# Tried and not pursued

Ideas we measured or modelled and then parked, for every board. Check this list before retrying one, and
add a line when one of yours fails. `stark/AGENTS.md` points here.

**Evidence**, strongest first: *measured* (the script ran on the VM), *calculated* (sizes worked out from
measured operation costs), *estimate* (from papers or arithmetic only). BCHZK below is
[bch-zk-verifiers](https://github.com/mr-zwets/bch-zk-verifiers).

## STARKs and other hash-based systems

| idea | result | evidence | reopen if | details |
|---|---|---|---|---|
| Circle STARKs / Stwo (Mersenne-31) | A QM31 multiply costs 15,076 op vs 7,449 for Goldilocks³ | measured | — | `pq-hash/REPORT.md` |
| Binary-field proofs (Binius) | Best GF(2^128) multiply 26,101 op, 3.5× the 7,449 above, and that field gives only 66 provable bits (224 KB). 128 bits need GF(2^192): 49,420 op, 246 KB even on a statement rewritten for binary fields | multiply measured, sizes calculated | not for proofs; the fast multiply may help FAEST/NAEST signatures | BCHZK `stark/research-clean-sheet/REPORT.md`; earlier kernels in `pq-hash/REPORT.md` |
| Ligerito | 56.9–186.7 KB, vs 52.3 KB for the WHIR entry of the time. Tuned further it becomes WHIR | calculated | — | BCHZK `stark/research-clean-sheet/REPORT.md` |
| STIR | 81.6–177.4 KB on the same statement: the quotient has to be evaluated at every queried leaf | calculated | — | same |
| Lattice proofs (LaBRADOR, Greyhound, Symphony) | At least 121M op for one matrix check, so 230–335 KB | multiply measured, sizes calculated | the op-cost budget per byte rises | same |
| Folding three WHIR levels at once (`OCTET_STEP`) | Correct, but 18k op more per leaf than two levels at once | measured | — | BCHZK `stark/cashir/REPORT.md` |
| Two-phase LogUp (a second trace tree) for BLAKE3 / SHA-256 | Larger than one-phase GKR-LogUp: 4.2 KB for BLAKE3, 9.9 KB for SHA-256 (105.0 KB, over the limit) | calculated | — | BCHZK `stark/research-m2-sha/REPORT.md` |
| Padded FIPS SHA-256 inside the private spend | 105.8 KB at 2.3 GB of prover memory. 94.0 KB at 9.2 GB, which the rules allow, but BLAKE3 is smaller (89.2 KB) | calculated | a statement that needs standard SHA-256 | same |
| Query counts from conjectured (capacity) bounds | Not accepted: the bounds are not proved, and every entry must reach 128 bits on published theorems | rule | a proof is published | `../stark/RULES.md` §7. [better.codes](https://better.codes/) lists 69.78 provable bits against 116.13 attack bits for `koalaIRS12`; [starks.provably.fast](https://starks.provably.fast/) has explicit bad challenges |
| Further layout work on the zkVM-bridge stand-in (Track 10) | 4 txs / 356 KB. The proof alone (~225 KB) needs at least 3 txs, so only a smaller proof helps | measured | a smaller outer proof (non-ZK wrap, or its 199,824 B STIR variant) | `pq-wrap/REPORT.md`, `pq-wrap/layout-review/PLAN.md` |

## Groth16 and other pairing-based systems

| idea | result | evidence | reopen if | details |
|---|---|---|---|---|
| Batch-verifying N Groth16 proofs (same VK) in one tx (Track 13, 2026-11-04) | Best variant saves ~13% per proof (N = 4, ~24.0 KB each vs 27.6 KB). Not worth the new soundness-critical code | calculated | many same-VK proofs per tx are needed, or the standard tx size is raised | BCHZK `chunked/bn254/batch/DESIGN.md` |
| Polymath / Pari / FFLONK / SnarkPack | No better than Groth16 (FFLONK ~35–45 KB; SnarkPack >150 KB) | estimate | — | landscape survey, 2026-11-04 (notes not published) |
| Bulletproofs range proofs over secp256k1 | ~250 KB, 3+ txs per range proof. Our STARK is cheaper and post-quantum | estimate | — | same |

## Compared with outside work

**[jmoik/groth16-fs-verifier](https://github.com/jmoik/groth16-fs-verifier)** (read 2026-12-25): BN254 Groth16 in
16,720 weight units of Bitcoin Script, if the proposed Script Restoration activates. Its README lists ten size
techniques. Against our reviewed BN254 leader, `bch-groth16-bn254-sound-native` (27,624 B):

| their technique | in our leader |
|---|---|
| Check the Miller loop at one random point | yes |
| Values modulo Fp6 (six coefficients per hint, not twelve) | yes |
| One batched quotient | yes |
| Residue witness instead of the final exponentiation | yes |
| Affine steps with a checked inverse | yes for B. The δ steps use 5,632 B of stored slopes instead |
| `vk_x` by a comb that shares the step inverse | other method: the public inputs are folded in on the pairing side, so no γ walk is needed |
| G2 membership from the walk of B | yes |
| Lazy reduction | partly: sums and triple products are reduced once. A compiler pass that drops more reductions is off, because its cost model is not accurate enough |
| One public input instead of two | no: the benchmark fixes two |
| Repeated code stored once | yes (`OP_DEFINE`) |

**Open idea, not tested:** dropping the remaining reductions would mostly save compute, and this entry has almost no
padding left to drop (204 B). It could pay together with computing the δ steps in the script, which would remove the
stored slopes. Expect less than the gain in that README, which compares against reducing every product. The totals of the two projects cannot be compared directly: the limits and the pricing differ.
