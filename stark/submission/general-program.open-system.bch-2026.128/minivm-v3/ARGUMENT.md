# minivm-v3

One transaction, 4 inputs, one fixed script for every 32-instruction `G1` program. Unreviewed prototype.

`minivm-v3` replaces `minivm-v2`. In v2 the `SHR2` constraints fix `src - 4*res` to `{0,1,2,3}` modulo
`p` only, so `res` has no owner for its range: `SPEC.md` section 3 asks for `res = floor(src / 4)`, and v2
enforces that only for programs that bound the value in another way. v3 enforces it on every `SHR2` row of
every program. v3 also checks every control word of the program on chain, which v2 did not. The program
format, the public values and the statement are unchanged. Section 5 lists all changes from v2.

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

### The program check

`SPEC.md` section 3 allows only control words below 1024 with an opcode (low 4 bits) of at most 12. The
constraints see only the slots that execute, so input 0 checks all 32 words, before anything else uses them.
With `E = sum 2^(16 i)` for `i = 0 .. 31`, a product `c E` holds `c` in every word, and the check is

    t = ctl & (0xfc0f E)        (t + 3 E) & (0xfc10 E) = 0

This is the rule word by word:

- A word of `t` is at most `0xfc0f`, and `0xfc0f + 3 < 2^16`, so the addition has no carry between words.
- In one word, bits 4 to 9 of `t` are 0 and the low 4 bits are the opcode `o`. `o + 3 <= 18`, so the addition
  changes only bits 0 to 4: bit 4 becomes 1 exactly when `o >= 13`, and bits 10 to 15 stay those of the word.
- The mask `0xfc10` keeps bit 4 and bits 10 to 15. They are all 0 exactly when `o <= 12` and the word is below 1024.

The script appends a zero byte to the 64 bytes, so bit 15 of the last word is not read as the sign of the
number. The immediates are checked `< p` one by one.

The Lean theorems assume a valid program (`G1ProgValid`: opcode at most 12, both register numbers below 8).
This check discharges that premise: a word below 1024 is `op + 16 dst + 128 src` with `dst, src < 8`. The step
from the bytes to the Lean program is argued here, not proved in Lean.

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
the same locking script, and the SHA-256 of `code/blob1.hex` (8,967 B) on input 1.

| Value | Checked in |
|---|---|
| program bytes | input 0: length 320, `SHA256(PROG) = PROG_HASH`, all 32 control words `< 1024` with opcode `<= 12`, all 32 immediates `< p` |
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

It refuses a program with an invalid control word or immediate, and its verifier rejects one.

## 5. All changes from minivm-v2

| Part | Change |
|---|---|
| constraints | the `SHR2` rules, the `is_zero` rule and the digit checks of section 1; 84 instead of 62 |
| program check | the control words, section 1; new in input 0 |
| committed vector, `z0 = 0` | the 32 main columns: row in `z1..z6`, column in `z7..z11`, `z12 = 1` for the random rows. In v2 the row used `z1..z7` and the column `z8..z12` |
| committed vector, `z0 = 1` | all random in v2. Now `z1 = 0` holds the digit columns (row bits 1 to 5 in `z2..z6`, row bit 0 in `z7`, column in `z8..z12`; columns 22 to 31 are random) and `z1 = 1` is random |
| Libra masks | at `z0 = z1 = 1`, `z4 = z5 = 0`, lane in `z2, z3`. In v2 at `z0 = 1`, `z3 = z4 = z5 = 0`, lane in `z1, z2` |
| order of the evaluations | next-row (11), `v_g`, main (32), digits (22). In v2: main, next-row, `v_g` |
| domain tag | `minivm-d13-v03` |
| `EVAL_EQ`, `EVAL_SHIFT_T` | same functions, rewritten with packed `F_p^3` arithmetic (three lanes in one number) |
| `EVAL_W0` | new weight for the new layout, also packed; the helper `N11` computes the 11-column sum for the shifted and the digit columns |
| zerocheck end check | input 0 now computes `eq(tau, r) (1 - r6) acc + rho v_g`, where `acc` continues the `alpha` sum from `AIR_V` over the 22 digit checks. In v2 the factor `1 - r6` was inside `AIR_V` |
| column batch | the range check of the 54 column evaluations leaves them packed for the `gamma` sum, so they are unpacked once |

Unchanged: the WHIR parameters, the Merkle, fold and final-polynomial code of inputs 2 and 3, and the sumcheck code.

Source: `bch-zk-verifiers/stark/minivm-v3`.
