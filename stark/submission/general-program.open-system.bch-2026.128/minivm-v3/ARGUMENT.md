# minivm-v3

One transaction, 4 inputs, one fixed script for every 32-instruction `G1` program. Unreviewed prototype.

`minivm-v3` replaces `minivm-v2`. In v2 the `SHR2` constraints fix `src - 4*res` to `{0,1,2,3}` modulo
`p` only, so `res` has no owner for its range: `SPEC.md` section 3 asks for `res = floor(src / 4)`, and v2
enforces that only for programs that bound the value in another way. v3 enforces it on every `SHR2` row of
every program. The program format, the public values and the statement are unchanged.

## 1. The SHR2 constraints

`p = 2^64 - 2^32 + 1`, `Q = (p - 1) / 4 = 4611686017353646080`, `d = src - 4*res`. Each row has 22 new
digit columns `x_0 .. x_21`; the `is_zero` bit `b` is reused on `SHR2` rows.

| Constraint | What it fixes |
|---|---|
| `x_i (x_i^2 - 1)(x_i^2 - 4)(x_i^2 - 9) = 0`, every active row | `x_i` is in `{-3 .. 3}` |
| `b (b - 1) = 0` (already in v2) | `b` is a bit |
| `SHR2`: `6 aux + (d - 1)(d - 2)(d - 3) = 0` and `aux d = 0` | `d = 0` with `aux = 1`, or `d` in `{1, 2, 3}` with `aux = 0` |
| `SHR2`: `res = sum 7^i (x_i + 3) + b (W + aux)` | `res` is in `0 .. Q - 1`, or in `0 .. Q` when `d = 0` |

`W = Q - 7^22 = 701864968770658031`, so the largest value of the right side is `Q - 1 + aux` and nothing wraps modulo `p`.
Hence `4*res + d <= p - 1` as an integer and `res = floor(src / 4)`. The value `res = Q` is needed: it is
the correct quotient of `src = p - 1`, which a bound `res < Q` on its own would make unprovable.

The `is_zero` rule is now `(1 - op7 - op8 - op11) * b = 0`. The v2 rule `is_zero * aux = 0` is dropped: it
only fixed the value of `aux` on `EQZ`/`JNZ` rows with a zero source, where nothing reads `aux`.

The Lean file `formal/air/Air/MiniVmG1V3.lean` states these constraints over the base field and proves that a
trace that satisfies them on all 64 rows is a `G1` run with exact floor division, for every valid program. That
file is a hand-written mirror of the constraints. It is **not** a proof about the bytes in `code/blob1.hex`,
and the bytecode gate in `formal/gate` does not cover this entry.

## 2. Soundness and hiding

- Calculated with `stark/calc/whir_bits.py` from `claims.json` (54 opened columns, 84 constraints, degree
  8); `score.json` holds the result. The WHIR geometry, proof of work and query count are those of v2.
- `G1` does not require zero knowledge. The prover keeps the hiding measures of v2: 64 random rows per column
  (digit columns included), Libra masks on both outer sumchecks, a folded selector and a 16-byte leaf salt. All
  cells that hold no witness value are random. The prover command `hiding-check` compares the rank of the
  revealed linear forms on the random cells with the rank on all cells; it is a numerical check on sample
  query sets, not a zero-knowledge proof.

## 3. Who checks what

All inputs are locked by `code/R.hex` (70 B). R checks the input count, that all inputs have
the same locking script, and the SHA-256 of `code/blob1.hex` (8,927 B) on input 1.

| Value | Checked in |
|---|---|
| program bytes | input 0: `SHA256(PROG) = PROG_HASH`, immediates `< p` |
| state in, state out, output context | input 0: `< p`; context recomputed from the outputs |
| transcript, proof of work, both outer sumchecks, WHIR sumchecks, final polynomial | input 0 |
| all 66 evaluations: 11 next-row, `v_g`, 32 main columns, 22 digit columns | input 0: every lane `< p`, absorbed in the transcript, bound to the commitment by the `gamma` batch |
| challenges, query indices and root that inputs 1 to 3 read (`SHARED`) | input 0: compared with the transcript |
| 22 digit checks and the factor `1 - r6` | input 0, continuing the `alpha` Horner sum from `AIR_V` |
| `AIR_V` (first 62 constraints, without `1 - r6`) and `W0_V` | input 1 recomputes both and compares with its own push; input 0 reads that push |
| Merkle openings, folding, value of the final polynomial | inputs 2 and 3 (9 and 8 queries) |

There are no pushes with a free value. Inputs 2 and 3 fill the pruned Merkle paths with checked zero bytes to
4,800 and 4,352 bytes, above the worst case of 4,544 and 4,096 bytes, so the size does not depend on the proof.

## 4. Prover

`prover/prover.wasm` (728,906 B, `wasm32-wasip1`) is deterministic: all randomness comes from
`zkSeedHex`. Besides the six defects of v2 it has `digit-range` (one digit set to 4) and `shr2-link` (one
digit of a `SHR2` row moved by one), both with a consistent transcript.

Source: `bch-zk-verifiers/stark/minivm-v3`.
