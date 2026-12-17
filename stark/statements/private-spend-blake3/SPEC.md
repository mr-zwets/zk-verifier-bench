# Statement package: `private-spend-blake3` (M2)

This directory fixes what a `private-spend-blake3` entry must verify and holds the benchmark trees
`T0`, `T1`, and the 24 public statements. It opens the `private-spend-blake3` category
(`private-spend-blake3/M2`) in `stark/benchmark.json` for **100% hash-only, zero-algebraic-hash**
(unmodified BLAKE3 + SHA-256) zero-knowledge private-spend STARK verifiers on Bitcoin Cash.
Code that implements this specification: `src/stark/m2.ts`.

## 1. Files

| file | content |
|---|---|
| `SPEC.md` | this normative specification |
| `tree.json` | benchmark tree `T0` (depth 20, 1,024 notes, unmodified 64-byte BLAKE3 Merkle root) |
| `other-tree.json` | benchmark tree `T1`, used for the "proof for another tree" rejection case |
| `statements.json` | the 24 public statements (`stark-m2-statements-v1`), including outputs and expected `publicValues` |
| `MANIFEST.sha256` | SHA-256 of every other file here; `sha256sum -c MANIFEST.sha256` reads it |

The SHA-256 of `MANIFEST.sha256` is the `vectorManifest` version that `score.json` records.

## 2. The Statement (`private-spend-blake3/M2`)

**Relation.** `M2` is a proof-system-agnostic, **100% standard unmodified BLAKE3** depth-20 Merkle
private-spend relation with **zero Poseidon2 or other algebraic hashes** anywhere in the statement.

**Primitive.** Standard single-chunk 64-byte BLAKE3 compression (`BLAKE3_compress(IV, block[16 x u32le],
counter=0, block_len=64, flags) -> [8 x u32le]` = 32 bytes little-endian), using the unmodified
official BLAKE3 IV (`0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C,
0x1F83D9AB, 0x5BE0CD19`), 7 rounds, standard `G` quarter-round rotations `(16, 12, 8, 7)`, and
standard message permutation `[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]`.

**Domain flags (standard BLAKE3 flags):**
- Note commitment (`cm`): `flags = 0x2B` (`CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_CONTEXT`)
- Nullifier (`nf`): `flags = 0x4B` (`CHUNK_START | CHUNK_END | ROOT | DERIVE_KEY_MATERIAL`)
- Merkle internal node: `flags = 0x0B` (`CHUNK_START | CHUNK_END | ROOT`)

**Public values (12 lanes, `< 2^64`):**
```
publicValues[0..4]  = ROOT[0..4]   4 x u64le words of the 32-byte BLAKE3 Merkle root of T0 (each < 2^64)
publicValues[4..8]  = NF[0..4]     4 x u64le words of the 32-byte BLAKE3 nullifier         (each < 2^64)
publicValues[8..12] = CTX[0..4]    verdict transaction output commitment                   (each < 2^56)
```

**What an accepted verdict transaction must mean:** there exists a private spending key `sk` (32 B),
note randomness `note_rand` (32 B), a 20-bit leaf index (`dirs[0..20]`), and 20 Merkle siblings
`sibs[0..20]` (each 32 B) such that:
1. `cm = BLAKE3_compress(IV, sk || note_rand, 0, 64, 0x2B)` (note commitment),
2. `nf = BLAKE3_compress(IV, sk || cm, 0, 64, 0x4B) == NF` (nullifier),
3. Starting from `cur_0 = cm`, for `d = 0 .. 19`:
   `cur_{d+1} = BLAKE3_compress(IV, (dirs[d] ? sibs[d] || cur_d : cur_d || sibs[d]), 0, 64, 0x0B)`,
   ending in `cur_20 == ROOT`,
4. And the proof is cryptographically bound to the verdict transaction's outputs via `CTX` (the exact
   same `CTX` serialization and 56-bit little-endian lane split as `private-spend/M1` and
   `general-program/G1`: `h = SHA-256(ser)`, `CTX_k = u56le(h[7k .. 7k+7))`).

- **`ROOT`** is the Merkle root of `T0` (`tree.json`). Every note in `T0` proves against this same
  `ROOT`, so an entry's on-chain scripts (`code/*.hex`) may hold `ROOT` as a constant and verify
  statements of `T0` only (rejecting `T1` in `other-tree.json`).
- **Zero knowledge is required (`zeroKnowledgeRequired: true`).** Entries must declare
  `"zeroKnowledge": "yes"` and hide `(sk, note_rand, cm, leafIndex, sibs)` with full B1–B3 ZK.

## 3. Benchmark Trees `T0` and `T1`

Each benchmark tree `T_t` (`t = 0` for `T0`, `t = 1` for `T1`) is a depth-20 sparse BLAKE3 Merkle
tree holding 1,024 notes (`i = 0 .. 1023`), derived deterministically from a published seed:

```
S_t      = SHA-256("verifier.cash/stark/private-spend-blake3/tree/v1" || u32le(t))
E_0      = 0x00^32
E_{d+1}  = BLAKE3_compress(IV, E_d || E_d, 0, 64, 0x0B)                 for d = 0 .. 19

for note i = 0 .. 1023:
  sk_i     = SHA-256(S_t || "sk"   || u32le(i))                         (32 B = 8 x u32le)
  rand_i   = SHA-256(S_t || "rand" || u32le(i))                         (32 B = 8 x u32le)
  low_i    = u32le(SHA-256(S_t || "pos" || u32le(i))[0..4)) mod 2^10
  index_i  = i * 2^10 + low_i                                           (0 <= index_i < 2^20)
  cm_i     = BLAKE3_compress(IV, sk_i || rand_i, 0, 64, 0x2B)
  nf_i     = BLAKE3_compress(IV, sk_i || cm_i,   0, 64, 0x4B)

leaves   : cm_i at index_i; every other of the 2^20 leaves is E_0
nodes    : BLAKE3_compress(IV, left || right, 0, 64, 0x0B)
ROOT_t   : root at depth 20
```

Because the top 10 bits of `index_i` are `i` and the bottom 10 bits are `low_i`, every note sits
alone in its own depth-10 subtree (siblings `0..9` are `E_0..E_9`, siblings `10..19` come from the
1,024-leaf top tree), all 1,024 notes share the exact same `ROOT_t`, and both left and right child
positions are exercised at all 20 Merkle levels.

## 4. Statements from a Seed

Public and fresh statements use the **exact same 4 verdict-output profiles** as `private-spend/M1`
and `general-program/G1` (`profile = k mod 4`, with CashToken outputs at indices
`03, 07, 11, 15, 19, 23` of the 24 public statements):

- **Public seed:** `SHA-256("verifier.cash/stark/private-spend-blake3/public/v1")`, `k = 0 .. 23`,
  tree `T0`.
- **Other tree:** statement `0` of the public seed proved for tree `T1` (`other-tree.json`).
- **Fresh seed:** identical formula to `private-spend/M1` (`freshSeed` over `rulesVersion`,
  `plan.json`, `codeHashes`, and `proverHashes`), `k = 0 .. 15`, tree `T0`.

## 5. Open-System Prover Interface

An open-system `private-spend-blake3/M2` prover (`prover/prover.wasm` or `prover/prover.mjs`)
receives `stark-open-prove-req-v1` on `prove` and `defects`:
```json
{
  "schema": "stark-open-prove-req-v1",
  "statement": "private-spend-blake3/M2",
  "treeId": 0,
  "noteIndex": 318,
  "ctxHex": "<64 lowercase hex chars (32 B)>",
  "zkSeedHex": "<32 lowercase hex chars (16 B)>"
}
```
It returns `stark-open-prove-res-v1` with the 12 `publicValues` (`ROOT[4] || NF[4] || CTX[4]`),
`proofHex`, and `sections`. The harness independently verifies all 12 `publicValues` in pure
TypeScript (`src/stark/m2.ts`) against `buildM2Tree(treeId)`, `noteIndex`, and `outputs`.
On `verify`, it receives `stark-open-verify-req-v1` (`statement`, `publicValues`, `proofHex`) and
returns `stark-open-verify-res-v1`.
