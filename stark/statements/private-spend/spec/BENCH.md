# Benchmark interface of the prover (`tree`, `vk`, `stmt`, `defects`, `version`)

This is the part of `pq-stark-batch-prover` that a grading harness calls. It proves the statement
"note i of benchmark tree T0, bound to these transaction outputs" (M1, "private spend") and writes a
`stark-vector-v1` file. The trees are defined in [TREE.md](TREE.md), the proof bytes in
[FORMAT.md](FORMAT.md). Code: `src/tree.rs`, `src/bench.rs`.

Everything below was measured on 2026-12-09 with the binary named in "Build". The results are in
`bench-report/`; `gen-bench.sh` reproduces them.

## Build

```sh
# once: copy the 75 dependency crates of Cargo.lock into a folder (46 MB, not in git)
VENDOR_DIR=/abs/vendor ./build-vendored.sh vendor
# offline build from that folder only, empty CARGO_HOME, --locked, source paths remapped
VENDOR_DIR=/abs/vendor CARGO_TARGET_DIR=/abs/target JOBS=6 ./build-vendored.sh build
```

| | |
|---|---|
| sources | `srcSha256` `9e720645174d7923081ff1377f7bd27c183ae0e31119125c287a21acd2a5ecf3` (with `src/defect.rs`, "Defective proofs" below) |
| compiler | rustc 1.97.1 (8bab26f4f 2026-07-14), host x86_64-unknown-linux-gnu, release profile, no target-cpu flag |
| binary of these sources | not built from the vendor folder. A plain `cargo build --release --offline --locked` gave 6,786,872 B, SHA-256 `a05f46e3e46dbacfb983e83adfe1807450bc54472985e4c266c76566dae45f8c`; it contains local paths, so another machine gets another hash |
| earlier sources | `srcSha256` `365def0228d5d585afb05db486381cd639d3c3a8953c632f523a8fb0305dab35` (commit `9dd83a6`): vendored binary 6,894,984 B, SHA-256 `811e5af0ddd8e8a2171a46a66ee782652d093f372b72f85625f666e96115a60a` |
| vendor folder | `./build-vendored.sh digest` gave `36e7a3488dd8ec4493929fee3601845002f880e0f95ce86086b9a7448c5fe956` (the dependencies did not change) |

- For the earlier sources, the same SHA-256 came out of a second build with the crate, the vendor
  folder and the target folder at other paths. It was not tried with another compiler version or on
  another machine. For the current sources the vendored build was not repeated (the vendor folder was
  gone and nothing was downloaded); a harness identifies the prover by `srcSha256`, not by the binary.
- `stmt` writes the same proofs as the earlier sources: the 100 committed vectors of the bench package
  were regenerated with the current binary and only their `prover.srcSha256` field changed.
- `cargo build --release --offline --locked` without the script also works when the crates are in the
  cargo cache. That binary computes the same proofs but has another SHA-256, because it contains local
  source paths.
- `srcSha256` is compiled into the binary and printed by `version`. It is the SHA-256 of the output of
  `sha256sum Cargo.lock Cargo.toml src/*.rs` in this folder (13 files, sorted). It changes with any
  source change and does not depend on the machine.
- `cargo vendor` needs every crate of Cargo.lock, also those that are never compiled on Linux. One of
  them (`r-efi 6.0.0`) was not in the local cache and was downloaded from crates.io. Its SHA-256 is
  the Cargo.lock checksum.

## Commands

```sh
pq-stark-batch-prover version
pq-stark-batch-prover tree --tree 0 --out tree.json [--notes]
pq-stark-batch-prover vk   --set Z128+cap=5 --out vk.json
pq-stark-batch-prover stmt --tree 0 --note 17 --outputs outputs.json --zk-seed 400 --set Z128+cap=5 --out vector.json \
      [--index 0] [--profile 3] [--seed-hex <64 hex>] [--rev <git commit>] [--full-out full.json] [--vk-out vk.json]
pq-stark-batch-prover defects --tree 0 --note 17 --outputs outputs.json --zk-seed 400 --set Z128+cap=5 --out defects.json \
      [--index 0] [--profile 3] [--seed-hex <64 hex>] [--rev <git commit>]
```

| command | what it does |
|---|---|
| `version` | Prints crate, version, Plonky3 pin and `srcSha256` as JSON. |
| `tree` | Writes the tree (`stark-tree-v1`): seed, depth, note count, ROOT, and a self-check over all 1,024 notes. `--notes` adds leaf index, nullifier and leaf per note. Exit 1 if the self-check fails. Takes 0.2 s. |
| `vk` | Writes the verifying-key data of M1 under a set (`stark-vk-v1`): `params`, `shape`, `dag`, `preprocessedCommitment` (null for M1). No proof is made. The harness adds `calc`. |
| `stmt` | Proves one statement and writes a `stark-vector-v1` file. |
| `defects` | For the same statement: proofs that a verifier must reject, each for one reason (`stark-defects-v1`). See "Defective proofs". |

`stmt` arguments:

| argument | meaning |
|---|---|
| `--tree T` | tree id, default 0. Use 1 for the "proof for another tree" case. |
| `--note I` | note index, 0 to 1023 |
| `--outputs FILE` | the outputs of the verdict transaction, as JSON (below). `-` reads standard input. |
| `--zk-seed K` | seed of the hiding randomness (salts, random codewords), 0 to 2^53 − 1 |
| `--set SET` | parameter set: `Z128` (cap 0), `Z128+cap=3`, `Z128+cap=5`, `Z128+cap=7`. It must be a ZK set. `Z128+cap=0` gives the same proof bytes as `Z128` but is another name in the file. |
| `--out F` | the vector file |
| `--index N`, `--profile N`, `--seed-hex H` | copied into the file (`index`, `gen.profile`, `gen.seedHex`). They do not change the proof. |
| `--rev R` | copied into `prover.rev`. The binary does not know its git commit. |
| `--full-out F` | also writes the older full vector (FORMAT.md, "Vector JSON") of the same proof. `check`, `verifier/verify-batch.mjs` and the `onchain/` scripts read that format. It contains timings. |
| `--vk-out F` | also writes the `vk` file. `stmt` requires that the proof's shape and DAG equal it. |

Before it writes, `stmt` runs Plonky3's `verify_batch` on the proof, decodes the p3b-v1 bytes again
and verifies the decoded proof, and compares the public values with ROOT of the tree, the note's
nullifier and the CTX of the outputs.

Exit codes: 0 done; 2 bad arguments or outputs (nothing is written); 1 or 101 an internal failure.

A proof takes about 1 s at 6 threads and 1.04 GB of memory (below).

### Outputs

```json
[ { "lockingBytecode": "76a914…88ac", "valueSatoshis": "899000" },
  { "lockingBytecode": "76a914…88ac", "valueSatoshis": "1000",
    "token": { "category": "<64 hex>", "amount": "1000", "capability": "mutable", "commitment": "c0ffee" } } ]
```

- `valueSatoshis` and `amount` are decimal strings. Hex is lower or upper case.
- `category` is in the byte order of block explorers, which is libauth's `token.category`. The VM
  pushes the reverse, and CTX uses what the VM pushes.
- A token has an NFT exactly when `capability` is present: `"none"`, `"mutable"` or `"minting"`.
  `commitment` needs `capability`. Without `capability`, `amount` must be above 0.
- Unknown fields are refused. So is an empty list.
- The file repeats the outputs in a normal form: lower-case hex, `amount` always present, and
  `commitment` present when there is an NFT.
- `examples/outputs-profile0.json` … `3.json` are one payment, two payments, a payment plus P2SH32,
  and a payment plus a token output.

CTX is the SHA-256 of the serialization in FORMAT.md ("CTX serialization"). `bench-ctx-check.mjs`
compares it with `onchain/ctx.mjs` and shows how to turn the JSON into libauth outputs.

### The vector file

```
{ "schema": "stark-vector-v1", "statement": "private-spend/M1", "set": "Z128+cap=5", "index": 0,
  "format": "p3b-v1",
  "prover": { "crate": "pq-stark-batch-prover", "version": "0.1.0", "plonky3": "0d803737…",
              "srcSha256": "<64 hex>", "rev": "<--rev>" },
  "gen": { "tree": 0, "note": 17, "zkSeed": 400, "profile": 3, "seedHex": "<64 hex>" },
  "publicValues": [ 12 decimal strings: ROOT[4], NF[4], CTX[4] ],
  "outputs": [ … ], "ctx": "<64 hex>",
  "proofHex": "…", "proofSha256": "<64 hex>",
  "sections": [ { "name": "fri[0].siblings", "at": 66288, "len": 8128, "unit": "digest" }, … ] }
```

Differences from the draft schema in `HARNESS-CHANGES.md` §B:

- **Sibling lists are two sections.** In the bytes a sibling list is a u16 count followed by digests.
  The file lists `<name>.count` (2 B, unit `count`) and `<name>` (the digests, unit `digest`), so that
  every section has one unit.
- **Units:** `lane` 8 B, `ext` 24 B (three lanes), `digest` 32 B, `pow` 8 B (a lane), `count` 2 B.
  `bytes` is not used. The sections cover the proof without gaps. A section can be empty (`pow.ood`).
- **`prover.srcSha256` and `prover.version` are added.** `prover.rev` is present only with `--rev`.
- **`index`, `gen.profile` and `gen.seedHex`** are present only when given.
- **`gen.zkSeed`** is a JSON number below 2^53.
- Keys are written in alphabetical order, with two-space indentation and no final newline.

The file has no timings and no thread count. The same arguments give the same bytes.

## Defective proofs (`defects`)

A grading harness tests a verifier with changed proofs. A blind change of a valid proof also changes
the Fiat–Shamir challenges, so the verifier's transcript check rejects it, whether or not the verifier
makes the algebraic checks. `defects` makes the other kind of rejection vector: the prover leaves the
protocol in one place and plays the rest honestly. The transcript of such a proof is consistent, and
exactly one check of a verifier fails.

- **Every one is a proof of a true statement.** The public values are those of the note and the
  outputs, as in `stmt`. No false statement is proved or attempted.
- **Every one is rejected by Plonky3's `verify_batch`.** The command checks this, checks the error
  Plonky3 gives, and checks that the proof first differs from the honest proof in the expected
  section. If any check fails it exits 1 and writes nothing.
- A verifier that accepts one of them does not make the check named in `rejectedBy`.

| `kind` | what the prover does | the check that fails | first section that differs | Plonky3's error |
|---|---|---|---|---|
| `witness#0` … `#2` | one trace cell + 1 after the witness is generated; the public values stay | the constraint check at ζ | `root.trace` | `OodEvaluationMismatch` |
| `pow-batch` | the batch PoW witness is replaced by one that does not meet the difficulty | that PoW check | `pow.batch` | `InvalidPowWitness(Batch)` |
| `pow-commit` | the same for the PoW of the first commit round | that PoW check | `pow.commit` | `InvalidPowWitness(CommitPhase)` |
| `pow-query` | the same for the query PoW | that PoW check | `pow.query` | `InvalidPowWitness(Query)` |
| `fold` | folds the first commit round with β + 1 where the transcript gives β | the folded value against the final polynomial (with more rounds: against the codeword of the next round) | `final_poly` | `FinalPolyMismatch` |
| `deep` | batches the openings with α + 1 where the transcript gives α | the reduced opening against the committed codeword | `fri.roots` | `FinalPolyMismatch` (Plonky3 folds before it checks the commit-phase path) |

- The "first section" column is for a set with one commit round. With more rounds, `pow-commit` and
  `fold` first differ in `fri.roots`, in the root of the second round: the bytes hold every root
  before the commit witnesses. `deep` first differs in the root of the first round. The command checks
  the round as well as the section.
- The trace cell of `witness#k` is taken from a hash of the statement and `k`: a row from 1 to
  n − 2 and a column, moved to the next column until the changed cell violates a base constraint
  (the file gives row, column and the number of violated constraints).
- A PoW site with 0 bits has no case; it is listed under `skipped`.
- The weak PoW witness is the honest witness + 1, stepped on until it does not meet the difficulty.
  The transcript then absorbs it as a verifier replays it.
- The command runs the prover nine times: the honest proof first (it is the proof `stmt` writes;
  its hash is `honestProofSha256`), then one run per case. Measured at 6 threads: 10 s for
  `Z128+cap=5`, 66 s for `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`.
- Sets with OOD or lookup PoW are refused: the grinding sites are counted without them.
- Run on six sets (2026-12-09), each with every check above passing and the JS reference verifier
  rejecting every proof for the matching reason: `Z128+cap=5` and `Z128+cap=7+lb=10+lf=9+q=30` (one
  round), `Z128+cap=8+lb=8+lf=3+arity=4+q=40+bpow=0+qpow=0` (two rounds, two sites without PoW),
  `Z128+cap=3+lf=5+arity=2` and `Z128+cap=0+arity=1+cpow=0` (three rounds), and
  `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`.

How the deviation is made (`src/defect.rs`): every config uses `DevChallenger`, a wrapper around
Plonky3's challenger that passes every call on. Only while `defects` proves does it count the
prover's grinding calls and base-field samples and deviate at one index. In every other command it is
the inner challenger.

What these vectors do not test: a range check (NF lane < p, sample < p, an inverse hint), ζ outside
the trace domain, and a single constraint among many (three cells violate 9 or 10 of the base
constraints each, not every one).

```
{ "schema": "stark-defects-v1", … the statement fields of stark-vector-v1 (no proofHex, no sections) …,
  "honestProofSha256": "<64 hex>",
  "defects": [ { "kind": "witness#0", "rejectedBy": "the constraint check at zeta",
                 "plonky3": "Verification(OodEvaluationMismatch { index: Some(0) })",
                 "firstDifference": "root.trace",
                 "cell": { "row": 397, "column": 0, "baseConstraintsViolated": 10 },
                 "proofHex": "…", "proofSha256": "<64 hex>" }, … ],
  "skipped": [ { "kind": "pow-commit", "reason": "the set has 0 PoW bits at this site" } ] }
```

## Determinism

**M1 proofs do not depend on the thread count.** Measured: for each of the four sets, three statements
were proved in five fresh processes (1, 1, 2, 4 and 6 threads). All 60 vector files were
byte-identical within their statement (`bench-report/measure.json`, `determinism`). 8 threads were not
run, because the machine was shared and jobs were limited to 6 threads.
`DET_THREADS=1,8 ./gen-bench.sh` runs it.

Why it holds, from the Plonky3 source at the pin:

- The hiding randomness is drawn from two seeded generators (`cfg::make_hcfg`). `HidingFriPcs` and
  `MerkleTreeHidingMmcs` take their lock once per call and fill matrices serially.
- All such calls are made in a fixed order by the proving thread, with one exception:
  `get_quotient_ldes` is called once per table inside a parallel loop over the tables
  (`batch-stark/src/prover.rs`, the `into_par_iter` over instances). M1 has one table, so there is
  one call.
- The proof-of-work search returns the smallest witness for any thread count
  (`maybe-rayon/src/search.rs`).

**Proofs with two or more tables and ZK are not reproducible above one thread.** This is that
exception: the tables take the generator in the order in which their threads arrive. It affects M2 and
three of the five Plonky3 test cases, not M1. Measured with the unchanged prover (commit `3f2c8c6`):
regenerating the 17 committed vectors of this kind at 4 threads reproduced 15 of them in one run. Of
the 11 in `vectors/Z128`, another run at 4 threads reproduced 4 and a run at 6 threads 9. At 1 thread
none of the 17 is reproduced, but two builds give the same 17 files. No thread count is pinned in the code, because that would
change those committed vectors. If such proofs are ever needed reproducibly, run them with
`RAYON_NUM_THREADS=1`.

## Time and memory

Statement: note 17 of T0, one payment output. Five fresh processes per row, under `nice`, on a
24-core machine that was running other jobs (load average about 4). The spread is large for that
reason. "prove" is the `prove_batch` call. "process" is the whole `stmt` run. Peak memory is the
process's maximum resident set size.

| set | prove, 1 thread: ms median (range) | prove, 6 threads: ms median (range) | process, 6 threads: ms median | peak memory |
|---|--:|--:|--:|--:|
| `Z128` (cap 0) | 3,871 (2,615–5,007) | 911 (713–1,119) | 1,004 | 1.04 GB |
| `Z128+cap=3` | 3,440 (2,676–3,639) | 898 (758–950) | 989 | 1.04 GB |
| `Z128+cap=5` | 2,924 (2,611–4,301) | 798 (735–1,054) | 896 | 1.04 GB |
| `Z128+cap=7` | 3,984 (2,512–8,993) | 1,018 (722–1,827) | 1,110 | 1.04 GB |

The cap height makes no visible difference in time or memory. The largest peak was 1,087,628 kB. Not
measured: 8 threads, and a machine without other load.

Proof sizes in this run (13 distinct proofs per set; the size varies with the queries):

| set | smallest B | largest B | mean B |
|---|--:|--:|--:|
| `Z128` (cap 0) | 71,984 | 74,800 | 73,471 |
| `Z128+cap=3` | 72,624 | 75,312 | 74,150 |
| `Z128+cap=5` | 74,800 | 77,104 | 76,041 |
| `Z128+cap=7` | 82,864 | 84,912 | 84,055 |

Thirteen proofs do not bound the size. A layout must not rely on these ranges.

## Acceptance (`bench-report/`)

| check | result | file |
|---|---|---|
| every note of T0 gives ROOT (native relation, 1,024 notes); same for T1 | true | `tree-T0.json`, `tree-T1.json` |
| trees rebuilt in Python with `air8_ref.py`'s Poseidon2: seed, ROOT, 1,024 notes each | identical | `crosscheck.txt` |
| 24 `stmt` vectors (4 sets × notes 17, 300, 512, 1023 of T0, a second zk seed, note 17 of T1): public values, `ctx`, `proofSha256`, sections | 24 pass | `crosscheck.txt` |
| the same 24 proofs read back from file: Plonky3 `verify_batch` with a rebuilt verifying key | 24 accepted | `rust-check.txt` |
| the same 24 proofs in the JS reference verifier, transcript compared | 24 accepted, transcripts identical | `js-check.txt` |
| a second zk seed gives another proof of the same statement | 4 of 4 sets | (script stops otherwise) |
| `vk` equals the verifying-key data of a proof made by `stmt` | 16 of 16 | (script stops otherwise) |
| statement-level rejections: 8 cases per set, an honest proof against a statement it was not made for (other NF, NF + 1, other CTX, ROOT of T1, statement of T1, proof for T1, proof of another note, proof under another set) | 32 of 32 rejected by Rust and by JS | `statement-cases.txt` |
| CTX against `onchain/ctx.mjs` | 24 of 24 equal | `ctx-check.txt` |
| committed vectors regenerated at 4 threads: one table, or no ZK | 28 of 28 identical | `regen-check.json` |
| committed vectors regenerated at 4 threads: several tables with ZK | 12 of 17 identical (see "Determinism") | `regen-check.json` |
| all 45 committed cases at 1 thread, this binary against a build of commit `3f2c8c6` | 45 of 45 identical | `regen-check-vs-3f2c8c6-1-thread.json` |

"Identical" for the older vectors means every field except `prove_ms`, `rust_verify_ms`,
`peak_rss_kb_after_prove` and `rayon_threads`.

The CTX check was also run once by hand on fungible-only, plain-NFT and minting-NFT outputs, a
128-byte commitment, a 301-byte locking and an empty locking: 8 of 8 equal. Bad input (10 malformed
output lists, note index 1024, zk seed 2^53, a non-ZK set) gave exit code 2 each time and wrote no
file. Neither test is in the script.

## Reproduce

```sh
BIN=/abs/target/release/pq-stark-batch-prover BENCH_CACHE=/abs/scratch \
AIR8_REF_DIR=<zk-verifier-bench>/research/pq-stark/design-t8 ./gen-bench.sh        # about 7 minutes
```

The CTX step needs libauth 3.1.0-next.8 in `node_modules` at the repo root and is skipped without it.
The comparison with commit `3f2c8c6` is two runs of `regen-check.py` at `RAYON_NUM_THREADS=1`: one with
a binary built from that commit and `--tmp DIR`, one with the new binary and `--ref-dir DIR`.

## Files

| file | role |
|---|---|
| `src/tree.rs` | the trees, the witness of a note |
| `src/bench.rs` | `tree`, `vk`, `stmt`, `version`; outputs parsing and CTX; section units |
| `build-vendored.sh` | vendor the dependencies, offline build with remapped paths, vendor digest |
| `gen-bench.sh` | the acceptance run that writes `bench-report/` |
| `bench-crosscheck.py` | Python rebuild of the trees and of each vector's statement |
| `bench-statement-cases.py` | builds the statement-level rejection cases from honest proofs |
| `bench-ctx-check.mjs` | CTX against `onchain/ctx.mjs` |
| `bench-measure.py` | determinism across thread counts, time and memory |
| `regen-check.py` | regenerate committed vectors and compare |
| `examples/outputs-profile*.json` | four example output lists |
