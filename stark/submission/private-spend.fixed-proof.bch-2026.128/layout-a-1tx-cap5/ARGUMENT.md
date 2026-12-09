# Argument for the baseline entry `layout-a-1tx-cap5`

Layout a′ in one transaction, statement M1 "private spend", parameter set `Z128+cap=5`, ROOT of the
benchmark tree T0. Board `private-spend.fixed-proof.bch-2026.128`.

**Status: unreviewed** in the sense of `stark/RULES.md` §8. The argument below exists and has an owner
table. It was reviewed inside the project only. Nobody independent of the building pipeline has read it.
This file is written by the exporter (`bch-zk-verifiers stark/plonky3-batch/onchain/export-entry.mjs`)
from `onchain/entry/ARGUMENT.md`.

## 1. Claim

If the verdict transaction is accepted, then M1 holds for (ROOT of T0, NF, CTX of the transaction's
outputs): there is a note in the tree with that ROOT whose nullifier is NF, and the proof was made
for those outputs. The error is at most 2^-128 by the security calculator. That figure is
**calculated, not proved**, and it holds under the assumptions of §4.

## 2. The entry in short

One transaction with 12 inputs. Every input is locked by the same bare script R (118 B).

| input | role | what it checks |
|---|---|---|
| 0 | HEAD | NF below p, CTX equal to the hash of this transaction's outputs, the transcript, every proof-of-work, and that the two partial constraint sums add up to the quotient identity |
| 1, 2 | CODE | pushes one code blob each. Evaluates its half of the 53 constraints at ζ and checks its own partial sum |
| 3 | FIN | the final polynomial; recomputes the table of query indices and constants (TBL) and checks its own push |
| 4 to 11 | QRY | three queries each: DEEP quotient, FRI folds, final polynomial, full Merkle paths up to the cap |

R holds the SHA-256 of both code blobs, reads them from inputs 1 and 2, and runs them. The second blob
checks the number of inputs and that every input is locked by R, then runs the role of its own
position. A value crosses from one input to another only as a push that its own input checks.

## 3. Where the argument is

`SOUNDNESS-T8.md`, folder `stark/plonky3-batch/` of bch-zk-verifiers. What `RULES.md` §8 asks for:

| §8 item | where | state |
|---|---|---|
| 1. code hashes pinned, byte-identical rebuild | `plan.json` and `SOURCE.json`. `export-entry.mjs <bench> --check` rebuilds every file and compares. | done |
| 2. accepted ⇒ M1, error 2^-λ | SOUNDNESS-T8 §2 (the four parts), §5 (one lemma per round), §9 (where the script differs from the reference verifier), §10.1 (AIR ⇒ relation), §11 (statement) | written, internal review |
| 3. owner table | SOUNDNESS-T8 §7, column a′: groups V (verifying-key constants), S (statement), P (proof items), C (challenges), Q (per-query data), L (hand-overs between inputs) | written, internal review |
| 4. chain lemma | not needed for the transaction graph: there is one transaction. The links between its 12 inputs are Lemma 9 (SOUNDNESS-T8 §8.3). | written, internal review |
| 5. every honest proof fits the limits | §6 below | size: argued. Op-cost: **measured only, no bound** |
| 6. an independent reviewer | none | **missing** |
| 7. promotion set, stock BCHN run | not run for this entry | **missing** |

## 4. What is assumed

- SHA-256 behaves as a random oracle in the Fiat–Shamir transcript, and SHA-256 and the truncated
  Poseidon2 hash are collision resistant (128 bits classical by the birthday convention, about 85
  bits against generic quantum collision search).
- The round terms are the list-decoding (Johnson bound) figures of [BCIKS20], [ADK] and [BGKTTZ] as
  the calculator applies them. λ_IOP is 128.06 with the first fold as the binding round. The strict
  reading of the digest term gives 127.21.
- Plonky3 batches with powers of one challenge. That step rests on [BCIKS20] Thm 7.2 and on the
  project's own `BATCHING-PROOF.md` (zk-verifier-bench `research/pq-stark/`).
- The DEEP-ALI front end is [ADK] Thm 2 as applied. It was not proved again for this protocol.
- The generated script does what the generator's source says. Part B of SOUNDNESS-T8 (script =
  protocol) is an argument supported by tests. It is not a proof and it is not machine checked.
- Binding to the outputs against someone who only saw an honest proof needs simulation
  extractability of the compiled proof. That is assumed, not proved (SOUNDNESS-T8 §11, Lemma 13).
- Zero knowledge is by construction (Plonky3's hiding commitment scheme). Hiding of the FRI layers
  is not analysed.
- The deployment premises in `claims.json`.

## 5. What is internally reviewed only

- `BATCHING-PROOF.md`: every λ figure of this entry carries the label "powers batching, internally
  reviewed only".
- `SOUNDNESS-T8.md` itself, the owner table included: one protocol and soundness review and one
  measurement review inside the project (stage S8b).
- The security calculator `stark/calc/stark_bits.py` and its source `params8.py`.

Nothing here has had an external review.

## 6. Bounds: does every honest proof fit?

- **Size: yes, by construction.** Every push has a fixed length. The proof bytes vary (73,520 to
  77,104 B over the 24 public statements) because Plonky3 shares Merkle siblings between queries. The
  encoder writes a full path per query instead, so the transaction does not vary. Measured: the same
  unlocking lengths in all 40 scored runs (6,454, 9,322, 9,316, 6,462 and 8 × 8,322 B).
- **Transaction size** is 98,656 B plus the serialized outputs: 98,690 B for one P2PKH output and
  98,770 B for the largest output profile of the benchmark. Outputs of up to 1,344 B fit under
  100,000 B. A statement with larger outputs does not fit: this is a limit of the layout.
- **Op-cost: measured, not bounded.** It depends on the proof's values. The worst input in 40 runs
  used 91.02 % of its budget (a QRY input; all QRY inputs were between 90.40 % and 91.02 %). The
  verifier repo measured 90.67 % to 91.01 % on 24 other statements. No argument shows that no honest
  proof can pass 100 %. A reviewed row needs one.
- **Hash iterations:** at most 688 per input, of 4,181 allowed.

## 7. This code and the code SOUNDNESS-T8 argues about

- SOUNDNESS-T8 names the generators at commit `12d47d4`. `gena.mjs`, `genn.mjs`, `layouta.mjs`,
  `ctx.mjs`, `lib/asm.mjs` and `lib/slp.mjs` are byte-identical today. `gen.mjs`, `modela.mjs` and
  `modeln.mjs` differ in a comment and in import paths only (the folders were renamed).
- The only change in the code is the constant ROOT: SOUNDNESS-T8's tests used one tree per statement,
  this entry holds the ROOT of T0. Checked on 2026-12-09: with the ROOT of S7 statement 0, the
  exporter's inputs give R and both blobs byte-identical to the code that the S8b suites ran
  (SHA-256 `bda21d7f…`, `8473f3cb…`, `4f573d03…`).
- The suites of SOUNDNESS-T8 did not run on the T0 code. The benchmark's scorer did
  (`score.json`): 40 honest runs accepted, 51,008 tampered runs rejected, none accepted.
- `encode.mjs` is a port of `layouta.mjs` `witnessesA`. It only arranges proof bytes into pushes.
  Nothing it does is trusted: Script checks every push.
- **Tokens.** R does not read the tokens of its inputs. A token that a statement pays out sits on
  the coin of input 0 (`plan.json`, `statementTokens`). The token output itself is bound by CTX: the
  serialization holds category, capability, commitment and amount of every output.

## 8. Not covered

- Replay. M1 is not a pool. A second transaction with the same proof and outputs is accepted.
- Machine-checked soundness, a QROM bound, and everything `RULES.md` §10 lists.
- Proof lanes are not range-checked. A lane may be written as another 8-byte value with the same
  residue mod p. SOUNDNESS-T8 §9.1 argues this has no effect on soundness. Such an encoding cannot be
  reached by one bit flip, so the benchmark's bit-flip sweep does not exercise it.
