# Statement package: `private-spend` (M1)

This directory fixes what a `private-spend` entry must verify and holds the public statements with
proofs. It belongs to `stark/RULES.md` §2.1. Code that reads it: `src/stark/statements.ts`.

Status: draft, with the rules. The proofs were made on 2026-12-09 by the prover named below.

## 1. Files

| file | content |
|---|---|
| `SPEC.md` | this file |
| `spec/AIR-SPEC.md` | the relation and its AIR. **§2 and §3 are normative** (M1). §4 (M2) is not part of this statement. |
| `spec/poseidon2-gl8-constants.json` | the Poseidon2 constants that AIR-SPEC §2 names |
| `spec/FORMAT.md` | the proof bytes `p3b-v1`, the transcript, the verifying-key shape and the CTX serialization. Normative. |
| `spec/TREE.md` | the benchmark trees T0 and T1. Normative. |
| `spec/BENCH.md` | the prover's commands and its vector file. Informative. |
| `spec/SOURCE.json` | where each copy comes from: repository, commit, SHA-256 |
| `tree.json` | T0: seed, depth, note count, ROOT (prover output) |
| `other-tree.json` | T1, the tree of the "proof for another tree" rejection case |
| `statements.json` | the 24 public statements without proofs |
| `vk/<set>.json` | verifying-key data of a parameter set, with the calculator's report |
| `vectors/<set>/<nn>.json` | public statement nn with a proof under the set, nn = 00 … 23 |
| `vectors/<set>/other-tree.json` | a valid proof for T1 under the set |
| `vectors/<set>/defects.json` | defective proofs of public statement 00, which is true: each is rejected by one check of a verifier (§5) |
| `MANIFEST.sha256` | SHA-256 of every other file here; `sha256sum -c MANIFEST.sha256` reads it |

The files under `spec/` are byte-identical copies. A test compares them with `spec/SOURCE.json`.
The SHA-256 of `MANIFEST.sha256` is the "vector manifest" version that `score.json` records.

## 2. The statement

**Relation** (`spec/AIR-SPEC.md` §3.1). Public values, 12 lanes below p = 2^64 − 2^32 + 1, in this
order: ROOT[4], NF[4], CTX[4]. The prover knows a nullifier key nk, a blinding r, a leaf index and 30
siblings such that NF = T(P(nk ‖ IV_NF)), leaf = H(NF, r), and the path from the leaf ends in ROOT.

**What an accepted verdict transaction must mean:** there is a note in the tree with root ROOT whose
nullifier is NF, and the proof was made for outputs whose CTX serialization hashes to CTX.

- **ROOT** is the root of T0 (`tree.json`, defined in `spec/TREE.md`). It is the same for every
  statement, so it is a constant of the entry's code:
  `3641507207672338212, 14608417632614513423, 15668533551871998608, 13199674436785279574`.
- **NF** comes with the statement (`publicValues[4..8]`).
- **CTX** is computed from the outputs of the verdict transaction: `ser` and `h = SHA-256(ser)` as in
  `spec/FORMAT.md` "CTX serialization", CTX_k = little-endian integer of h[7k .. 7k+7). The verdict
  transaction's outputs are exactly the statement's outputs, in order.
- **Zero knowledge is required.** Every registered set is a hiding set.

T0 holds 1,024 notes. Their secrets follow from a published seed. This is test data for a verifier
benchmark: the statement is not a pool and nothing here prevents replay.

## 3. Parameter sets

`vk/<set>.json` (`stark-vk-v1`) holds, for one registered set: `params` (the FRI and hiding
parameters), `shape` and `dag` (`spec/FORMAT.md`, "The shape" and "Constraint DAG"),
`preprocessedCommitment` (null for M1), `prover`, and `calc`. The prover writes all but `calc`.
`calc` is the output of `stark/calc/stark_bits.py --vk` on that file.

| set | Merkle cap height | digests per commitment |
|---|--:|--:|
| `Z128+cap=0` | 0 | 1 |
| `Z128+cap=3` | 3 | 8 |
| `Z128+cap=5` | 5 | 32 |
| `Z128+cap=7` | 7 | 128 |

All four: Plonky3 `0d803737`, Goldilocks with the cubic extension, 24 queries, rate 2^-9, final
polynomial of 256 coefficients, fold arity 8, PoW 20 / 2 / 24 bits (batch / commit / query), SHA-256
with 32-byte digests, 3 random codewords, 2 salt elements. The prover's name `Z128` is `Z128+cap=0`.

## 4. Statements from a seed

Public and fresh statements are derived by one rule from a 32-byte seed. Code:
`deriveStatement(seed, k)` in `src/stark/statements.ts`. Strings are ASCII without a terminator;
`u32le`, `u48le` are little-endian integers.

```
H(tag, j)  = SHA-256( seed ‖ tag ‖ u32le(k) ‖ u32le(j) )          for statement k
profile    = k mod 4
note       = u32le(H("note", 0)[0..4)) mod 1024                    note index in T0
zkSeed     = u48le(H("zk", 0)[0..6))                               the prover's hiding seed
value_j    = 1000 + u32le(H("val", j)[0..4)) mod 99000             satoshis
P2PKH_j    = 76 a9 14 ‖ H("pkh", j)[0..20) ‖ 88 ac                 value value_j
P2SH32     = aa 20 ‖ H("sh", 1) ‖ 87                               value value_1
token      = category   H("cat", 1)       (as a transaction id is written; Script sees the reverse)
             amount     253 + u32le(H("amt", 1)[0..4)) mod 65283
             capability (none, mutable, minting)[ H("cap", 1)[0] mod 3 ]
             commitment H("com", 1)[0..8)
```

| profile | outputs of the verdict transaction | serialized bytes |
|--:|---|--:|
| 0 | P2PKH_0 | 34 |
| 1 | P2PKH_0, P2PKH_1 | 68 |
| 2 | P2PKH_0, P2SH32 | 78 |
| 3 | P2PKH_0, P2PKH_1 carrying the token | 114 |

- The lockings are hashes of the seed. Nobody holds a key for them.
- Every length is fixed per profile (the token amount always takes 3 bytes in a transaction, the
  commitment 8), so the size of a run does not depend on the seed. Only the proof can change it.
- The outputs of one statement sum to less than 200,000 satoshis. A plan must fund that plus its fee.
- Two statements of one seed can name the same note. They then share NF and differ in CTX.

**Public set.** seed = SHA-256("verifier.cash/stark/private-spend/public/v1") =
`statements.json` `seedHex`. Statements k = 0 … 23, so each profile appears 6 times. The same 24
statements are proved under every set.

**Other tree.** `vectors/<set>/other-tree.json` is statement 0 of the public seed proved for T1
(`--tree 1`): the same note index and outputs, another ROOT and NF.

**Fresh set** (RULES §2.1), k = 0 … 15:

```
seed = SHA-256( "stark-fresh-v1" ‖ 00 ‖ rules version ‖ 00 ‖ SHA-256(plan.json as stored)
                ‖ u32le(n) ‖ h_1 ‖ … ‖ h_n ‖ u32le(|salt|) ‖ salt )
```

h_1 … h_n are the entry's declared code hashes (SHA-256 of the script bytes) in ascending order. The
rules version is `rulesVersion` of `stark/benchmark.json`. `salt` is empty for a scoring run. A
promotion run uses a salt that contains a BCH block hash mined after the entry was recorded, and
k = 0 … 99.

## 5. Vector files

`stark-vector-v1`, as `spec/BENCH.md` "The vector file" describes it. For the files here:

- `index` = k. `gen` = `{tree, note, zkSeed, profile, seedHex}` with the values of §4.
- `prover` = `{crate, version, plonky3, srcSha256}`. `srcSha256` identifies the prover sources. There
  is no `rev`: a commit id would change when the prover branch is rebased, the sources would not.
- `sections` name every byte range of the proof with a unit (`digest`, `ext`, `lane`, `pow`,
  `count`). The harness's tamper generator places its edits by them.
- The prover checks each proof with Plonky3's `verify_batch` before it writes the file. The
  generator here also requires that the JS reference verifier
  (`src/stark/reference/p3b-v1/verify-batch.mjs`) accepts it.

**Defective proofs.** `vectors/<set>/defects.json` is a `stark-defects-v1` file, as `spec/BENCH.md`
"Defective proofs" describes it: for public statement 00, eight proofs that the prover made with one
deviation each and an otherwise honest run (three changed trace cells, a PoW witness that is not
ground at each of the three sites, a wrong folding challenge, a wrong batching challenge). The
statement is the true one of `00.json` (same public values and outputs; `honestProofSha256` is that
file's proof). The prover writes the file only if Plonky3's `verify_batch` rejects every proof in it;
the generator here also requires that the JS reference verifier rejects each one for the reason the
prover names. RULES §6 says what a scorer does with them.

## 6. Regenerate

```sh
pnpm stark:vectors --verify     # the files against MANIFEST.sha256; needs no prover
pnpm stark:vectors --check      # prove everything again in a scratch directory and compare
pnpm stark:vectors              # rewrite the generated files and the manifest
```

The prover is `pq-stark-batch-prover` 0.1.0 of bch-zk-verifiers, `stark/plonky3-batch/prover`, with
`srcSha256` `4682cae807bac8b62f025139575a176ffa9643f58bb00482046175134e9a752e` (commit `f9eff49` on
branch `wip/stark-candidate`; not on `main` on 2026-12-09). Its `stmt` command writes the same proofs
as the earlier sources (`365def02…`, commit `9dd83a6`); the `defects` command is new. Build it as `spec/BENCH.md` "Build"
says and point `STARK_PROVER` at the binary. M1 proofs do not depend on the thread count
(`spec/BENCH.md` "Determinism").

## 7. Known open point

Profile 3 pays a token. RULES §2.1 lists that profile, but nothing in the rules says which input of
the verdict transaction brings the token, and the category differs per statement. Whole-transaction
validation of such a run fails on the token rules (stark/DEVIATIONS.md §9). The vectors are here as
the rules describe them. Until the rules settle this, an entry cannot pass G-accept on the six
profile-3 statements.
