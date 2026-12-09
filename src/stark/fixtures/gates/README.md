# Gate fixtures

Small entries that each break one rule (HARNESS-CHANGES tasks 7 and 8). `EXPECTED.json` lists them with
the first gate that must fail. `pnpm test:stark` runs every one through loader, sandbox, plan runner and
gates: `gates.test.ts` for G-accept, G-standard, G-opcost and G-chain, `tamper.test.ts` for G-reject,
and `score.test.ts` for the scorer's exit code and `fail.json`.

All files here except this one and `build.mjs` are written by `node src/stark/fixtures/gates/build.mjs`.
The output is deterministic.

None of these entries verifies a proof. Their scripts are a few opcodes. They use two statements of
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
| `reject-encoder-refuses` | G-reject | the encoder throws for a proof it does not know |
| `reject-encoder-ignores-field` | G-reject | the encoder drops the query PoW witness |
| `reject-undeclared-push` | G-reject | a push the script drops unread, not listed in `claims.json` |
| `reject-declared-push` | none | the same, listed: passes, 5 malleable bytes reported |
| `baked-ok` | none | see below |

## The baked entries

`baked-ok` and the four `reject-*` entries lock one coin with a script that compares SHA-256(proof ‖
public values) with two constants, and the transaction's single output with the statement's. That
rejects every tamper of the two proofs it was built for, so it passes G-reject. It verifies nothing.

This is the "baked proof" that RULES §6 names. The gates built so far cannot fail it. The fresh
statements (task 9) do: their seed depends on the code, so no entry can hold their proofs. Until task 9
exists, a pass of the gates here says nothing about an entry that could have been built like this one.
