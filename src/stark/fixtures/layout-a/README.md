# S7 fixture vectors

Statements with proofs for the gate fixtures (`../gates`) and the generator tests. They come from the
verifier repo's committed S7 vectors (bch-zk-verifiers `stark/plonky3-batch/prover/vectors/S7`), set
Z128 cap 5. Each of the three S7 statements has a tree of its own, so they are **not** statements of
the benchmark tree T0 and the baseline entry rejects them.

The entries that used to live here (a port of layout a′, one per statement) are gone. The baseline
entry is `stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5`, and the same
layout in two transactions is `../layout-a-2tx`. Both run on the statement package
(`stark/statements/private-spend`).

| path | content |
|---|---|
| `vectors/m1-s7-<n>-Z128_cap5.json` | the S7 prover vectors n = 0, 1, 2 as `stark-vector-v1` |
| `vectors/m1-x0-*.json` | more statements for the tree of vector 0 (below) |
| `vk/Z128+cap=5.json` | verifying-key data of the set in the prover's vector form; the tests read it for the reference verifier |
| `SOURCE.json`, `SOURCE-extra.json` | source commit, hashes, prover cases |
| `export.mjs` | regenerates the three S7 vectors from a checkout of bch-zk-verifiers |
| `extra-vectors.mjs` | regenerates the `m1-x0-*` vectors with the prover |

`gen` in these vectors holds the prover's case, leaf and seeds, not `{tree, note, profile, seedHex}`,
so they pass the plain reader (`loadVector`) and not the strict one of the statement package.

```sh
node src/stark/fixtures/layout-a/export.mjs <path to bch-zk-verifiers> 3f2c8c6
node src/stark/fixtures/layout-a/extra-vectors.mjs <path to pq-stark-batch-prover> 3f2c8c6
```

## More statements for the tree of vector 0 (`extra-vectors.mjs`)

Every statement keeps leaf 0 and witness seed 4000, so ROOT is that of vector 0. NF is the same in all
of them.

| vector | what |
|---|---|
| `m1-x0-seed2-Z128_cap5` | the statement of vector 0, another ZK seed (70): two proofs of one statement |
| `m1-x0-p1-Z128_cap5` | output profile 1: two payments |
| `m1-x0-p2-Z128_cap5` | output profile 2: payment and a P2SH32 output |
| `m1-x0-p3-Z128_cap5` | output profile 3: payment and a token output |
| `m1-x0-cap0-Z128_cap0` | the statement of vector 0 under set Z128+cap=0 |

`extra-vectors.mjs` first proves vector 0 again and stops unless the proof bytes are identical to the
committed ones. `fixtures/gates/build.mjs` reads two of these vectors: run it last.
