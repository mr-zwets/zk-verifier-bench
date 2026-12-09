# Benchmark trees T0 and T1 (statement M1, "private spend")

A benchmark tree is a depth-30 Merkle tree with 1,024 notes, built from a published seed. Every note
of one tree proves against the same ROOT. A verifier script that holds ROOT as a constant is therefore
the same program for every statement of that tree.

- **T0** (tree id 0) is the benchmark tree.
- **T1** (tree id 1) is a second tree with another ROOT. It exists for one rejection test: a valid
  proof for another tree.

The code is `src/tree.rs`. The seeds are public, so the notes hold no secret. The trees are test data
for a verifier benchmark and nothing else.

## Definition

Notation as in AIR-SPEC §2–3 (bench `research/pq-stark/design-t8/AIR-SPEC.md`): p = 2^64 − 2^32 + 1,
P = Poseidon2-Goldilocks width 8, T(x) = the first four lanes of x, H(a, b) = T(P(a ‖ b)),
IV_NF = (0, 0, 0, 0x76632E6E66763031). `u32le`, `u64le` are little-endian integers. Strings are ASCII
without a terminator.

```
S_t        = SHA-256("verifier.cash/stark/private-spend/tree/v1" ‖ u32le(t))       tree seed, t = tree id
lanes(h)   = ( u64le(h[0..8)) mod p, u64le(h[8..16)) mod p, u64le(h[16..24)) mod p, u64le(h[24..32)) mod p )

for note i = 0 .. 1023:
  nk_i     = lanes(SHA-256(S_t ‖ "nk"  ‖ u32le(i)))
  r_i      = lanes(SHA-256(S_t ‖ "r"   ‖ u32le(i)))
  low_i    = u32le(SHA-256(S_t ‖ "pos" ‖ u32le(i))[0..4)) mod 2^20
  index_i  = i · 2^20 + low_i                      leaf index, 0 ≤ index_i < 2^30
  NF_i     = T(P(nk_i ‖ IV_NF))                    nullifier (public value)
  leaf_i   = H(NF_i, r_i)

leaves     : leaf_i at index_i; every other of the 2^30 leaves is the empty leaf (0, 0, 0, 0)
nodes      : node = H(left child, right child)
ROOT_t     = the node at depth 0
```

The M1 witness of note i is (nk_i, r_i, the 30 path bits of index_i with the lowest bit first, the 30
siblings from the leaf upwards). This is the witness layout of `stmt::Witness` and of AIR-SPEC §3.

Two properties follow from the index rule:

- The top 10 bits of index_i are i. No two notes share a leaf, and each note is alone in a subtree of
  2^20 leaves. Its 20 lowest siblings are roots of empty subtrees: E_0 = (0, 0, 0, 0),
  E_(d+1) = H(E_d, E_d). Its 10 highest siblings come from the other notes.
- The path bits vary on all 30 levels, so the statements use both child positions at every level.

## Values

| tree | seed S_t (hex) | ROOT (4 lanes, decimal) |
|---|---|---|
| T0 | `406de173c730d3c65ac664a5f9d59a9ad5e69f80dacc840f009720fb9ca45395` | 3641507207672338212, 14608417632614513423, 15668533551871998608, 13199674436785279574 |
| T1 | `2f5065a369c8128f7324547dfc98828c1311c12497a9e69e0c01746fc902ea2f` | 3864705153946630960, 5014541645508684053, 16523995606452703434, 824584088006278072 |

`bench-report/tree-T0.json` and `tree-T1.json` are the prover's output for both
(`pq-stark-batch-prover tree --tree T --out F`; add `--notes` for the leaf index, nullifier and leaf of
every note).

## Checks (`gen-bench.sh`, results in `bench-report/`)

- **Same ROOT for every note.** `tree` runs the native M1 relation (`stmt::native`) on the witness of
  each of the 1,024 notes and requires ROOT_t and NF_i. It also requires 1,024 distinct nullifiers and
  leaf indices. Result for T0 and T1: true (`selfCheck` in the tree files).
- **Independent rebuild.** `bench-crosscheck.py` rebuilds both trees from the definition above in
  Python. Its Poseidon2 is `air8_ref.py` (bench), which shares no code with this crate. Seed, ROOT and
  the leaf index, nullifier and leaf of all 1,024 notes agree (`crosscheck.txt`).
- **Proofs.** Notes 17, 300, 512 and 1023 of T0 and note 17 of T1 are proved under each parameter set.
  Plonky3's `verify_batch` and the JS reference verifier accept every proof (`rust-check.txt`,
  `js-check.txt`).
- **Another tree is another statement.** A proof for note 17 of T1 is rejected against the statement
  of note 17 of T0, and the other way round (`statement-cases.txt`).

## Case names

`m1@T<t>@<i>` is note i of tree t; `m1@T<t>@<i>@<64 hex>` binds it to the outputs whose serialization
hashes to the given value (FORMAT.md, "CTX serialization"). Without the fourth part CTX is 0. The older
form `m1@<leaf index>@<witness seed>` is unchanged: it draws a random path, so each such statement has
its own ROOT.
