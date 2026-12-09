# Layout a′ fixture (temporary)

The acceptance fixture of HARNESS-CHANGES task 6: the current STARK build (bch-zk-verifiers
`stark/plonky3-batch`, layout a′, statement M1, set Z128 cap 5) packaged as `stark-plan-v1` entries,
with the three committed S7 vectors. `src/stark/run.test.ts` runs it and compares with the recorded
results of the verifier repo. It goes away when the real baseline entry exists (task 12).

It is **not** a valid leaderboard entry. See `stark/DEVIATIONS.md` §5.

| path | content |
|---|---|
| `entries/layout-a-s7-<n>-1tx/` | one entry per S7 vector n = 0, 1, 2: the 1-transaction plan (12 inputs). One per vector because ROOT is a script constant. |
| `entries/layout-a-s7-0-2tx/` | the 2-transaction plan (NFT thread) for vector 0: a test of chained transactions |
| `entries/*/code/*.hex` | `R` (the P2S locking of every input, 118 B) and the two code blobs the CODE inputs push |
| `entries/*/encode.mjs` | the witness encoder: a copy of `encoder/encode.mjs` |
| `entries/*/layout.json`, `vk.json` | what the encoder needs: the generator's plan and the verifying-key data |
| `entries/*/lib/` | byte-identical copies of the verifier repo's model files that the encoder imports |
| `vectors/*.json` | the S7 prover vectors as `stark-vector-v1` |
| `expected.json` | per input: unlocking bytes, op-cost and hash iterations recorded in `onchain/results/grade-a.json` |
| `SOURCE.json` | source commit, and SHA-256 of every copied file and source vector |
| `export.mjs` | regenerates everything above from a checkout of bch-zk-verifiers |

Source: bch-zk-verifiers commit `3f2c8c6`. To regenerate (the output is deterministic; the checkout
must resolve `@bitauth/libauth`):

```sh
node src/stark/fixtures/layout-a/export.mjs <path to bch-zk-verifiers> 3f2c8c6
```

Recorded op-cost: the verifier repo's graders ran an unpatched libauth and added the `OP_DEFINE` body
bytes by hand ("BCHN-adjusted"). `expected.json` holds both figures. The bench's patched libauth
reports the adjusted one directly, which is what the test checks.
