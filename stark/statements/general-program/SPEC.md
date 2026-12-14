# Statement package: `general-program` (G1)

This directory fixes what a `general-program` entry must verify and holds the 24 public statements.
It opens the `general-program` category (`general-program/G1`) in `stark/benchmark.json` for
universal, program-independent STARK / zkVM verifiers on Bitcoin Cash. Code that implements this
specification: `src/stark/g1.ts`.

## 1. Files

| file | content |
|---|---|
| `SPEC.md` | this normative specification |
| `statements.json` | the 24 public statements (`stark-g1-statements-v1`), including canonical programs, inputs, witnesses, outputs, and expected `publicValues` |
| `MANIFEST.sha256` | SHA-256 of every other file here; `sha256sum -c MANIFEST.sha256` reads it |

The SHA-256 of `MANIFEST.sha256` is the `vectorManifest` version that `score.json` records.

## 2. The Statement (`general-program/G1`)

**Relation.** `G1` is a proof-system-agnostic general-purpose register VM relation over the
Goldilocks prime field $p = 2^{64} - 2^{32} + 1$ (`0xffffffff00000001`).

**Public values (16 lanes, `< 2^64`):**
```
publicValues[0..4]   = PROG_HASH[0..4]   4 x u64le words of SHA-256(PROG_BYTES)  (each < 2^64)
publicValues[4..8]   = STATE_IN[0..4]    initial registers r0..r3 at cycle 0     (each < p)
publicValues[8..12]  = STATE_OUT[0..4]   final registers r0..r3 at cycle 63      (each < p)
publicValues[12..16] = CTX[0..4]         verdict transaction output commitment   (each < 2^56)
```

- **`PROG_HASH`:** SHA-256 of the canonical 320-byte program ROM `PROG_BYTES`. **Universal verifier
  requirement:** an entry's on-chain scripts (`code/*.hex`) MUST be byte-identical across all
  statements and MUST NOT hardcode program bytecode or `PROG_HASH` constants. The exact same
  locking/verifier code verifies every program in the public set, the fresh set, and any valid
  `G1` program.
- **`STATE_IN` / `STATE_OUT`:** Initial (`clk = 0`) and final halted (`clk = 63`) values of
  architectural registers `r0..r3`, each strictly canonical `< p`. Registers `r4..r7`, `pc`, `clk`,
  and `halted` are initialized to `0` at cycle `0`, and the machine must execute `HALT` at or before
  cycle `63` (remaining frozen in `HALT` through cycle `63`).
- **`CTX`:** Computed in Script from the outputs of the verdict transaction using the exact same
  `CTX` serialization and 56-bit little-endian lane split as `private-spend/M1` (`h = SHA-256(ser)`,
  `CTX_k = u56le(h[7k .. 7k+7))`).
- **Zero knowledge:** Declared in `claims.json` (`yes`, `no`, or `not at this pin`); not required by
  the category (`zeroKnowledgeRequired: false`), though entries may prove full ZK hiding of private
  `WIT` witness values.

**What an accepted verdict transaction must mean:** there exists a canonical 320-byte `G1` program
`PROG_BYTES` with `SHA-256(PROG_BYTES) == PROG_HASH` and a private witness stream `witnesses`
(elements `< p`) such that executing `PROG_BYTES` on the `G1` reference machine from `STATE_IN`
reaches `HALT` within 64 cycles with final architectural state `STATE_OUT`, and the proof is bound
to the verdict transaction's outputs via `CTX`.

## 3. Canonical `G1` Reference ISA

- **Registers:** 8 Goldilocks registers `r0..r7` (each `< p`), program counter `pc in [0, 31]`,
  cycle counter `clk in [0, 63]`, halt flag `halted in {0, 1}`.
- **Program ROM (`320 B`):** 32 instructions encoded as
  `PROG_BYTES = PROG_CTL[32 x u16le] || PROG_IMM[32 x u64le]` (64 B + 256 B = 320 B).
  - `PROG_CTL[i] = op | (dst << 4) | (src << 7)` with `op in [0, 12]`, `dst in [0, 7]`, `src in [0, 7]`.
  - `PROG_IMM[i] < p` (full 64-bit Goldilocks immediate).
  - Opcodes `13..15` and control words `>= 1024` are forbidden.
- **Opcodes (13 valid):**

| Op | Mnemonic | Semantics |
|--:|---|---|
| `0` | `HALT` | Freeze VM state (`halted' = 1`, `pc' = pc`, registers unchanged) |
| `1` | `ADD dst, src` | `r[dst] = (r[dst] + r[src]) mod p` |
| `2` | `SUB dst, src` | `r[dst] = (r[dst] - r[src]) mod p` |
| `3` | `MUL dst, src` | `r[dst] = (r[dst] * r[src]) mod p` |
| `4` | `ADDI dst, imm` | `r[dst] = (r[dst] + imm) mod p` |
| `5` | `MOV dst, src` | `r[dst] = r[src]` |
| `6` | `MOVI dst, imm` | `r[dst] = imm` |
| `7` | `EQZ dst, src` | `r[dst] = (r[src] == 0 ? 1 : 0)` |
| `8` | `JNZ src, imm` | If `r[src] != 0` then `pc' = imm`, else `pc' = pc + 1` |
| `9` | `WIT dst` | Load next private witness element `< p` into `r[dst]` |
| `10` | `ASSERT_Z src` | Require `r[src] == 0` |
| `11` | `SHR2 dst, src` | 2-bit range-check shift: `r[dst] = floor(r[src] / 4)` with remainder `d = r[src] - 4*r[dst] in {0, 1, 2, 3}` |
| `12` | `MIX dst, src, imm` | Goldilocks `x^7` sponge round: `t = r[dst] + r[src] + imm`, `r[dst] = (t^7 + r[dst]) mod p` |

Once `halted == 1`, only `HALT` may execute. All non-`JNZ`, non-`HALT` instructions advance
`pc' = pc + 1`.

## 4. Benchmark Programs & Statement Derivation

Public and fresh statements cycle across **4 distinct `G1` programs** and the **4 verdict-output
profiles** (one payment; two payments; payment + P2SH32; payment + CashToken output, identical to
`private-spend/M1` so `profile = k mod 4`, with CashToken outputs at `k = 3, 7, 11, 15, 19, 23`):

| `programIndex` | Name | Description | Instrs | Private Witness |
|--:|---|---|--:|---|
| `0` | `rollup_transfer` | 3-account private balance transfer with exact conservation, 10-bit/8-bit `SHR2` range checks, and `x^7` state root | 32 | `[amt1, amt2]` |
| `1` | `fibonacci_loop` | Deterministic iterated Fibonacci (`N in [2, 8]`), product `F_N * F_{N+1}`, and `x^7` sponge digest | 12 | `[]` |
| `2` | `hash_preimage_chain` | Private 2-lane preimage + `K`-round (`K in [3, 9]`) iterated `x^7` Feistel sponge chain | 14 | `[secret0, secret1]` |
| `3` | `escrow_settle` | Private sealed-bid escrow settlement with 10-bit `SHR2` range proofs (`bid >= reserve`, `bid >= fee`), `EQZ`, and `x^7` commitment | 23 | `[bid]` |

For statement `k` from a 32-byte `seed`:
- `profile = k mod 4`
- `programIndex = (floor(k / 4) + k) mod 4` (every `(programIndex, profile)` pair appears uniformly
  across both the 16 fresh statements and 24 public statements)
- Inputs, private witnesses, and outputs are derived deterministically from `SHA-256(seed || tag || u32le(k) || u32le(j))`
  (`deriveG1Statement` in `src/stark/g1.ts`), and `STATE_OUT` is computed by the reference interpreter `executeG1`.
- **Public seed:** `SHA-256("verifier.cash/stark/general-program/public/v1")`, `k = 0 .. 23`.
- **Fresh seed:** identical formula to `private-spend/M1` (`freshSeed` over `rulesVersion`,
  `plan.json`, `codeHashes`, and `proverHashes`), `k = 0 .. 15`.

## 5. Open-System Prover Interface

An open-system `general-program/G1` prover (`prover/prover.wasm` or `prover/prover.mjs`) receives
`stark-open-prove-req-v1` on `prove` and `defects`:
```json
{
  "schema": "stark-open-prove-req-v1",
  "statement": "general-program/G1",
  "programName": "rollup_transfer",
  "progBytesHex": "<640 lowercase hex chars (320 B)>",
  "stateIn": ["...", "...", "...", "..."],
  "witnesses": ["...", "..."],
  "ctxHex": "<64 lowercase hex chars (32 B)>",
  "zkSeedHex": "<32 lowercase hex chars (16 B)>"
}
```
It returns `stark-open-prove-res-v1` with the 16 `publicValues` (`PROG_HASH[4] || STATE_IN[4] || STATE_OUT[4] || CTX[4]`),
`proofHex`, and optional `sections`. The harness independently verifies all 16 `publicValues`
against `SHA-256(progBytes)`, `stateIn`, `executeG1(progBytes, stateIn, witnesses)`, and `outputs`.
On `verify`, it receives `stark-open-verify-req-v1` (`statement`, `publicValues`, `proofHex`) and
returns `stark-open-verify-res-v1`.
