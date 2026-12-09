# Gate fixtures

Small entries that each break one rule (HARNESS-CHANGES tasks 7 and 8). `EXPECTED.json` lists them with
the first gate that must fail. `pnpm test:stark` runs every one through loader, sandbox, plan runner and
gates: `gates.test.ts` for G-accept, G-standard, G-opcost and G-chain, `tamper.test.ts` for G-reject,
and `score.test.ts` for the scorer's exit code and `fail.json`.

All files here except this one and `build.mjs` are written by `node src/stark/fixtures/gates/build.mjs`.
The output is deterministic.

None of these entries verifies a proof. Their scripts are a few opcodes. The three `reject-*-unbound`
and `reject-proof-tail-unchecked` entries have honest encoders and scripts that leave one value
unchecked: they show that G-reject fails when Script, not the encoder, accepts a tamper. They are
toy scripts, not verifiers, and the tampers are the harness's ordinary blind edits. They use two statements of
`fixtures/layout-a/vectors` as input.

| entry | must fail at | what is wrong |
|---|---|---|
| `accept-false-script` | G-accept | the locking script is `OP_0` |
| `standard-unlocking-over-10000` | G-standard | an unlocking of 10,006 B |
| `standard-tx-over-100000` | G-standard | every input within its limits, the transaction is 110,363 B |
| `standard-p2sh20-locking` | G-standard | a P2SH20 locking |
| `standard-p2s-over-201` | G-standard | a bare locking of 202 B |
| `standard-fee-below-1-sat-per-byte` | G-standard | 50 sat of fee for 85 B |
| `standard-dust-output` | G-standard | a non-verdict transaction creates a 100 sat output |
| `opcost-over-budget` | G-opcost | two squarings of a 100-byte number, empty unlocking |
| `opcost-hash-iterations` | G-opcost | 25 hash iterations where the relay limit is 20 |
| `chain-removable-input` | G-chain | two inputs locked by `OP_1`: either can be dropped |
| `chain-independent-second-tx` | G-chain | transaction 1 never looks at what transaction 0 did |
| `chain-input-can-be-added` | G-chain | one input locked by `OP_1`: a coin can be added |
| `chain-inputs-can-be-swapped` | G-chain | two coins that each require two inputs but not their own position |
| `chain-foreign-coin-accepted` | G-chain | two coins that each require two inputs and their own position, but not the other input's locking: a coin of the harness is accepted beside them |
| `chain-unlocking-from-another-run` | G-chain | the unlocking is a dropped digest of the proof: another run's is accepted |
| `chain-output-shape-differs` | G-chain | a non-verdict output's locking depends on the statement (RULES §3) |
| `standard-unlocking-not-push-only` | G-standard | the unlocking is `OP_1 OP_DROP` |
| `standard-dust-funding` | G-standard | a funding output of 100 sat |
| `reject-outputs-unbound` | G-reject | the baked script without its output checks: a changed output is accepted by Script |
| `reject-nf-unbound` | G-reject | NF is pushed and dropped, the proof hash leaves it out: a changed NF is accepted by Script |
| `reject-proof-tail-unchecked` | G-reject | the script checks a hash of the proof up to `input.random.siblings` only: a later change is accepted by Script |
| `reject-push-length-unchecked` | G-reject | the baked script takes the first 32 bytes of its item and drops the rest: the item one byte longer is accepted |
| `reject-pushes-can-be-swapped` | G-reject | two 32-byte items of which the script checks only the XOR: exchanged, they are accepted |
| `reject-only-a-limit-stops-it` | G-reject | one pushed number that must be 1, or the script loops without end: a changed number is stopped by the limit-free VM's own limit, which is not a rejection by a check |
| `reject-encoder-refuses` | G-reject | the encoder throws for a proof it does not know |
| `reject-encoder-ignores-field` | G-reject | the encoder drops the query PoW witness |
| `reject-undeclared-push` | G-reject | a push the script drops unread, not listed in `claims.json` |
| `reject-declared-push` | none | the same, listed: passes, 5 malleable bytes reported |
| `baked-ok` | none | see below |

## The baked entries

`baked-ok` and the `reject-*` entries lock one coin with a script that compares SHA-256(proof ‖
public values) with two constants, and the transaction's single output with the statement's. That
rejects every tamper of the two proofs it was built for, so it passes G-reject. It verifies nothing.

This is the "baked proof" that RULES §6 names. The gates built so far cannot fail it. The fresh
statements (task 9) do: their seed depends on the code, so no entry can hold their proofs. Until task 9
exists, a pass of the gates here says nothing about an entry that could have been built like this one.
