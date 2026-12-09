# Baseline code for the S7 ROOTs: the exact op-cost test

`s7-<n>/` holds `R.hex`, `blob1.hex` and `blob2.hex` as bch-zk-verifiers
`stark/plonky3-batch/onchain/export-entry.mjs` (branch wip/stark-bench-data, 989b4fa) writes them when
`tree.json` carries the ROOT of S7 statement n (the first four public values of
`../layout-a/vectors/m1-s7-<n>-Z128_cap5.json`) and the vk file is the package's `Z128+cap=5.json`.
The SHA-256 of all nine items equals the earlier fixture (commit 78be78b), which the verifier repo graded.

`expected.json` is copied from bch-zk-verifiers `stark/plonky3-batch/onchain/results/grade-a.json`
(plan 1tx rows of the three statements, `txsDetail[0]`). `run.test.ts` runs the baseline entry with this
code on the three vectors and requires every figure to be equal.
