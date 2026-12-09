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
| `vectors/m1-s7-*.json` | the S7 prover vectors as `stark-vector-v1` |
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

## More statements for the tree of vector 0 (`extra-vectors.mjs`)

Tasks 7 and 8 need two runs of one entry, the output profiles of RULES §2.1 and a proof under another
set. `extra-vectors.mjs` makes them with the release prover of bch-zk-verifiers. Every statement keeps
leaf 0 and witness seed 4000, so ROOT is the one in the code of `layout-a-s7-0-*`. NF is the same in
all of them: the prover gives a new ROOT for every leaf, so a second note of the same tree cannot be
made before the benchmark tree T0 exists (task 1).

| vector | what |
|---|---|
| `m1-x0-seed2-Z128_cap5` | the statement of vector 0, another ZK seed (70) |
| `m1-x0-p1-Z128_cap5` | output profile 1: two payments |
| `m1-x0-p2-Z128_cap5` | output profile 2: payment and a P2SH32 output |
| `m1-x0-p3-Z128_cap5` | output profile 3: payment and a token output (an immutable NFT with a commitment and an amount) |
| `m1-x0-cap0-Z128_cap0` | the statement of vector 0 under set Z128+cap=0 |

`SOURCE-extra.json` has the prover case of each, the proof hashes and the SHA-256 of the prover binary.
The script first proves vector 0 again and stops unless the proof bytes are identical to the committed
ones. To regenerate:

```sh
node src/stark/fixtures/layout-a/extra-vectors.mjs <path to pq-stark-batch-prover> 3f2c8c6
```

`export.mjs` empties `vectors/` first, so run `extra-vectors.mjs` after it. `fixtures/gates/build.mjs`
reads two of these vectors: run it last.

`vk/Z128+cap=5.json` is the verifying-key data of the set (`set`, `shape`, `dag`,
`preprocessed_commitment`), the same bytes as each entry's `vk.json`. The reference verifier reads it
(`src/stark/reference.ts`). Task 3 moves it to `stark/statements/private-spend/vk/`.
