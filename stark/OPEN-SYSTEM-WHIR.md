# Open-System Tier Integration Spec (`private-spend.open-system.bch-2026.128`)

Status: Design specification (`draft`, 2026-12-13)  
Normative rules: `stark/RULES.md` (§1, §2, §3, §5, §6, §7, §8, §9) and `stark/REVIEW.md` (`R1`–`R6`)  
Target board: `private-spend.open-system.bch-2026.128` (first candidate class: WHIR + Multilinear Zerocheck, e.g. `whir-m1`)

---

## 1. Current Harness State & Exact Blockers

Most of the `zk-verifier-bench` schema and export machinery **already anticipates `open-system`**, but three explicit guards currently refuse scoring:

| Harness Module | Current Behavior for `open-system` | Exact Change Needed |
|---|---|---|
| `stark/benchmark.json` | Already defines `tiers["open-system"] = { needsSet: false, ownProver: true }` and `limits.proverMinutes = 10`, `scorerMemoryGb = 16`, `scorerThreads = 8`. Only lists one `calc` (`stark_bits.py`). | Add `calculators` registry mapping module IDs (`"fri-deep"` -> `calc/stark_bits.py`, `"whir-crs"` -> `calc/whir_bits.py` once externally reviewed). |
| `src/stark/entry.ts` | `validatePlan` allows `set: null` (`resolveSet` returns `null` when `!needsSet`, `types.ts:366–369`), allows `prover/` for `ownProver` (`entry.ts:254`), and preserves `claims.system` (`entry.ts:187`). | Validate required `prover/` artifacts (`prover/prover.wasm` or `prover/prover.mjs` + `prover/verify.mjs` or `prover/verifier.wasm`) and structured `claims.system` schema (`calculator`, `params`, `format`, `transcriptOrder`). |
| `src/stark/score.ts` | **Blocks at line 259:** `if (plan.set === null) throw infrastructure('benchmark', "open-system entries cannot be scored yet...")`. | Branch `plan.set === null` to the open-system flow: run sandboxed entry prover on public/fresh/other-tree statements, run entry reference verifier, dispatch `runCalculator` by `claims.system.calculator`, and invoke `evaluateEntry` with format-agnostic proof tampers. |
| `src/stark/fresh.ts` | **Blocks at line 33:** `freshPlan()` throws when `entry.plan.set === null`. | Allow `set = 'open-system'` (or `null`) in `freshPlan()` so `freshSeed(rulesVersion, planSha256, codeHashes, salt)` + `deriveStatements(seed, count)` work identically for `open-system` entries! (Note: `entryFilesSha256` already pins `prover/` and `claims.json`; include `prover/` hashes in the fresh seed alongside `codeHashes` so changing the prover re-draws fresh statements.) |
| `src/stark/calc.ts` | Hardcodes `benchmark.calc.script` (`stark_bits.py`), requires `schema === 'stark-calc-v1'`, and expects FRI-specific `params` (`logBlowup`, `foldLogArities`, `logFinalPolyLen`, `capHeight`). | Dispatch by `claims.system.calculator` (`"fri-deep"` vs `"whir-crs"`), accept generalized `params` per module, and normalize `whir-calc-v1` (or unify output schema to `stark-calc-v1` with `module: "whir-crs"`). Refuse unreviewed calculators unless marked `no calculator` (`RULES.md` §7). |
| `src/stark/tamper.ts` | `proofCases()` (`tamper.ts:170–172`) throws `infrastructure` if `format` is not in `FORMATS` (only `'p3b-v1'` today). `statementCases()` works for `'private-spend/M1'`. | Add format-agnostic proof-byte tampering (using entry-declared `sections` if valid, plus raw byte-flip / truncation / extension fallback) and open-system defective-proof support (optional `prover` defect hook verified against entry's reference verifier). |
| `src/stark/pipeline.ts` | Already tolerates `entry.plan.set === null` (`pipeline.ts:55, 58`)! Passes `vectors`, `foreign`, `defects`, and `reference` directly to `gateChain` and `gateReject`. | Allow `reference` to be either a built-in verifier (`p3b-v1`) or a sandboxed open-system verifier adapter (`prover/verify.mjs` / WASM `verify`). |
| `src/stark/export.ts` | Already enforces `RULES.md` §8 (`export.ts:313`): `if (b.tiers[row.tier]?.ownProver && row.status.status !== 'reviewed') return 'open-system rows are unranked until reviewed'`. | In `collect()` (`export.ts:392–407`), check the `private-spend` statement package's tree/public-spec manifest rather than fixed-proof vector proofs when `s.set === null`; accept `setKind: 'open-system'` and generalized `security.params`. |
| `src/stark/triage.ts` | Already allows `private-spend.open-system.bch-2026.128` via `parseBoard()` and enforces `<= 64` files, `<= 8 MB`, no symlinks, no hidden files (`RULES.md` §3). | Verify WASM binaries fit comfortably inside the `8 MB` entry limit (`whir-m1` zero-dep Rust compiles to ~`150–300 KB` in release `wasm32-wasip1`, well under `8 MB`). |

---

## 2. Wiring `claims.json` (`calculator: "whir-crs"`) -> `stark/calc/whir_bits.py`

### 2.1 `claims.json` `system` Schema (`open-system`)

Per `RULES.md` §3 and §7, an `open-system` entry supplies `claims.json` with a structured `system` object:

```json
{
  "schema": "stark-claims-v1",
  "zeroKnowledge": "yes",
  "malleablePushes": [],
  "deploymentPremises": ["..."],
  "system": {
    "schema": "stark-open-system-v1",
    "calculator": "whir-crs",
    "name": "WHIR-GL3-M1-lb9-k53",
    "proofFormat": "whir-m1-v1",
    "field": "goldilocks",
    "extensionDegree": 3,
    "hash": "sha256",
    "digestBytes": 32,
    "whir": {
      "m0": 15,
      "logInvRate0": 9,
      "foldFactors": [5, 3],
      "domainShrink": [1],
      "oodSamples": [1],
      "queries": [23, 16],
      "caps": [0, 0],
      "powBits": { "fold": [27, 28], "ood": [0], "query": [28, 28], "combine": [0] },
      "multifoldConservative": false
    },
    "outerAir": {
      "name": "M1-multilinear",
      "logRows": 10,
      "width": 16,
      "nextCols": 8,
      "constraints": 51,
      "maxDegree": 4,
      "hasShift": true,
      "publicValues": 12,
      "zkMaskSumcheck": true
    },
    "zk": {
      "declared": "yes",
      "blindingPoly": true,
      "outerEvalBlinding": true,
      "whirSumcheckMask": true,
      "saltBytes": 16
    },
    "transcriptOrder": [
      "init(params)", "observe(ROOT,NF,CTX)", "observe(rt0)",
      "outer-zerocheck(10)", "observe(outer-evals)",
      "outer-shift-sc(10)", "observe(sigma_shift,v_g_sh)",
      "whir-r0-fold(5,pow=27)", "observe(rt1)", "ood(1)",
      "query-pow(28)", "queries(23)", "combine(gamma1)",
      "whir-r1-fold(3,pow=28)", "observe(a_final)",
      "final-sc(7)", "query-pow(28)", "queries(16)"
    ]
  }
}
```

### 2.2 Promotion Gate for `whir_bits.py` (`RULES.md` §7)

Per `RULES.md` §7:
> *"WHIR, STIR or another field needs a reviewed calculator module first. Until then the row shows 'no calculator'."*

Concrete prerequisites before `benchmark.json` promotes `whir-crs` from `experimental, unreviewed` to `reviewed`:

1. **Resolve audit finding `M2`** (`WHIR-M1-SOUNDNESS-AUDIT.md` §6.2):
   - Add missing non-binding round terms (`outer_zerocheck_tau`, `outer_shift_beta`, `outer_eta_batch`, `final_sumcheck`) so every round has an explicit bit figure and theorem.
   - Add the Final 7-round Sumcheck (`+336 B`) and exact outer ZK scalar bytes (`+40 B`) to `whir_proof_bytes`.
   - Strengthen the ZK structural check so `zk.declared == "yes"` requires explicit confirmation of outer-evaluation blinding (`outerEvalBlinding`), additive companion blinding (`blindingPoly`), and WHIR sumcheck masking (`whirSumcheckMask`) rather than only `mask_dof` and `salt_bytes`.
   - Emit `schema: "stark-calc-v1"` (with `module: "whir-crs"` and `restsOn: "published theorems only ([BCIKS20] Thm 7.4 + [ACFY25] Thm 4.8/5.1/5.6/Lem 5.3/5.5)"`) so `src/stark/calc.ts` parses both FRI and WHIR uniformly.
2. **Independent external calculator review:** One independent reviewer cross-checks `whir_bits.py` line-by-line against `[BCIKS20]` (ECCC TR20-083 rev. 3) Thm 7.4 and `[ACFY25]` (ePrint 2024/1586) Thm 4.8, 5.1, 5.6, Lemma 5.3, 5.5 (stored at `stark/reviews/shared/calc-whir-<handle>.md`).
3. **Graceful `"no calculator"` fallback (`src/stark/calc.ts`):** While `claims.system.calculator` names an unreviewed or unknown module, `score.ts` may still score the entry as **claimed & unranked** with `calc.status = "no calculator"`, refusing promotion to `reviewed` / ranked until the module is reviewed and pinned in `benchmark.json`.

---

## 3. Deterministic WASM32 Prover Execution Contract

Per `RULES.md` §3 (`prover/`: *"open-system only: a deterministic prover as WASM or JavaScript. No native code, no containers"*) and §7 (*"10 minutes, 16 GB and 8 threads per proof on the reference machine"*):

### 3.1 Directory Layout Inside Entry

```
stark/submission/private-spend.open-system.bch-2026.128/<id>/
├── plan.json          # set: null (or omitted)
├── claims.json        # system: { calculator: "whir-crs", ... }
├── ARGUMENT.md        # soundness, AIR => M1 relation, ZK, PoW, owner table, bounds
├── encode.mjs         # pure encoder (proofBytes, publicValues, outputs) -> unlockings
├── code/*.hex         # locking/redeem/code blobs (SHA-256 pinned in plan.json)
└── prover/
    ├── prover.wasm    # deterministic WASI Preview 1 (wasm32-wasip1) binary
    └── manifest.json  # optional metadata: { "schema": "stark-prover-v1", "runtime": "wasi-p1", "sha256": "..." }
```

*(JavaScript-only provers may supply `prover/prover.mjs` instead of `prover/prover.wasm`, executed in the same bubblewrap + Node permission sandbox with `prover/` read-only.)*

### 3.2 Stdin / Stdout JSON+Hex WASI Protocol (`wasi_snapshot_preview1`)

Running a single `prover.wasm` via Node's built-in `node:wasi` (`WASI({ version: 'preview1', args, stdin, stdout, stderr, preopens: {} })`) inside the existing **bubblewrap** strict sandbox (`src/stark/sandbox.ts`, `--unshare-all --disable-userns --ro-bind <entry> /entry --remount-ro /`) requires **zero new host dependencies**, gives zero filesystem write access, zero network access, and deterministic execution!

**Subcommands (`args[1]`):**

1. **`prove` — Generate a deterministic proof for one M1 statement**
   - **Stdin (UTF-8 JSON, `stark-open-prove-req-v1`):**
     ```json
     {
       "schema": "stark-open-prove-req-v1",
       "statement": "private-spend/M1",
       "treeId": 0,
       "noteIndex": 318,
       "ctxHex": "4af56fe4d9af7cc7475e4e32b4d38d482240e6565b0509f090728c5f7c63616a",
       "zkSeedHex": "0000000000000000000085a8f49d561b"
     }
     ```
     *(Using a 128-bit `zkSeedHex` — 16 bytes — derived by the harness from `SHA-256("stark-zk-seed-v1" || seed || index)` fixes `whir-m1` finding `m2` and guarantees byte-for-byte determinism.)*
   - **Stdout (UTF-8 JSON, `stark-open-prove-res-v1`):**
     ```json
     {
       "schema": "stark-open-prove-res-v1",
       "format": "whir-m1-v1",
       "publicValues": ["3641507207672338212", "...", "..."],
       "proofHex": "...",
       "sections": [
         { "name": "rt0", "at": 0, "len": 32, "unit": "digest" },
         { "name": "outer.h_zc", "at": 32, "len": 24, "unit": "ext" },
         "..."
       ]
     }
     ```
     - The harness **independently checks** `publicValues` against `T0`/`T1` (`tree.json`, `other-tree.json`) and `ctx_lanes_from_hash(ctxHex)` — a prover cannot substitute another statement's public values!
     - `sections` is optional metadata enabling structured proof-level mutations (`lane`, `ext`, `digest`, `pow`, `bytes`, `count`); the harness validates that `sections` partitions `0..proofBytes.length` without overlap and falls back to raw byte sweeps if omitted (see §4).

2. **`verify` — Entrant's independent reference verifier**
   - **Stdin (UTF-8 JSON, `stark-open-verify-req-v1`):**
     ```json
     {
       "schema": "stark-open-verify-req-v1",
       "statement": "private-spend/M1",
       "publicValues": ["...12 decimal strings..."],
       "proofHex": "..."
     }
     ```
   - **Stdout (UTF-8 JSON, `stark-open-verify-res-v1`):**
     ```json
     { "schema": "stark-open-verify-res-v1", "accept": true, "why": "" }
     ```
   - Every honest proof emitted by `prove` **must** be accepted by `verify`; every tampered or defective proof **must** be rejected by `verify` (with non-empty `why` naming the failing check).

3. **`defects` — Generate defective proofs of a true statement (for `G-reject` check coverage)**
   - **Stdin:** Same as `prove` (`stark-open-prove-req-v1`).
   - **Stdout (`stark-open-defects-res-v1`):**
     ```json
     {
       "schema": "stark-open-defects-res-v1",
       "defects": [
         { "kind": "witness#0", "rejectedBy": "outer zerocheck terminal check", "proofHex": "..." },
         { "kind": "pow-r0-fold0", "rejectedBy": "WHIR R0 fold PoW 0", "proofHex": "..." },
         { "kind": "pow-r0-query", "rejectedBy": "WHIR R0 query PoW", "proofHex": "..." },
         { "kind": "pow-r1-fold0", "rejectedBy": "WHIR R1 fold PoW 0", "proofHex": "..." },
         { "kind": "pow-r1-query", "rejectedBy": "WHIR R1 query PoW", "proofHex": "..." },
         { "kind": "fold-r0", "rejectedBy": "WHIR final sumcheck / Tree 0 fold", "proofHex": "..." },
         { "kind": "fold-r1", "rejectedBy": "Tree 1 final poly mismatch", "proofHex": "..." },
         { "kind": "shift", "rejectedBy": "outer shift sumcheck terminal check", "proofHex": "..." }
       ]
     }
     ```
   - The harness runs `verify` on every returned defective proof and **refuses** any defect that `verify` accepts. As in fixed-proof (`RULES.md` §6), the harness records `gates.reject.defectiveProofInputs` so `R3` reviewers can cross-check rejecting inputs against the `R2` owner table.

### 3.3 Determinism & Resource Enforcement

- **Determinism check (built into `score.ts`):** On statement `public/00`, the harness runs `prove` **twice** in fresh WASI instances and asserts byte-identical `proofHex` (and rejects any WASI imports that read wall-clock time or OS randomness: `clock_time_get` returns fixed epoch `0`, `random_get` returns `ENOSYS`!).
- **Resource caps (`RULES.md` §7):**
  - **Wall time:** `10 minutes` (`600,000 ms`) per proof call (enforced by child-process timeout inside `sandbox.ts`; overall scorer ceiling `60 min`).
  - **Memory:** `16 GB` RSS poll + `RLIMIT_DATA` cap via `prlimit` (exact same mechanism as `src/stark/sandbox.ts:31–43`). Note that `whir-m1`'s streaming coset FFT uses only **`105 MB` peak RSS** — over `150×` below the 16 GB cap!
  - **Threads:** Up to `8` threads (`benchmark.limits.scorerThreads`). Under single-threaded `wasm32-wasip1`, the harness can instead run up to `min(threads, 8)` WASI prover instances **in parallel across statements** (e.g., 8 statements concurrently -> `~8×` throughput for the 24 public + 16 fresh statements!).
    - *Timing estimate for `whir-m1` on `wasm32-wasip1`*: On native x86_64 (24 cores), `whir-m1 --pow prod` takes `46.4 s` (mostly PoW grinding: $5 \times 2^{27} + 5 \times 2^{28} \approx 2.01 \times 10^9$ single-block SHA-256 compressions). On 1 WASM32 thread (~`1.5×–2.5×` slower than native scalar Rust), one proof takes ~`3–5 min` (fits under the `10 min` per-proof cap!), and running `8` statements concurrently across `8` threads proves all `24 + 16 = 40` statements in ~`15–25 min` (fits under the `60 min` scorer cap!). If `wasm32-wasip1-threads` (WASM atomics + `SharedArrayBuffer`) is enabled in a future harness revision, single-proof wall time drops to `< 45 s`.

### 3.4 Host Toolchain Status Check (`wasm32`)

Checked read-only on this machine (`rustc 1.97.1 (8bab26f4f 2026-07-14)`):
- `rustc --print target-list | grep wasm32` lists all 8 standard targets:
  `wasm32-unknown-emscripten`, `wasm32-unknown-unknown`, `wasm32-wali-linux-musl`, `wasm32-wasip1`, `wasm32-wasip1-threads`, `wasm32-wasip2`, `wasm32-wasip3`, `wasm32v1-none`.
- `rustup target list --installed` currently has **only `x86_64-unknown-linux-gnu`** installed.
- **Action needed when building `prover.wasm`:** Run `rustup target add wasm32-wasip1` (and gate `std::thread::scope` in `whir-m1` behind `#[cfg(not(target_arch = "wasm32"))]`, per audit finding `M4`), then compile with:
  ```bash
  rustc --edition 2021 -O --target wasm32-wasip1 prover/src/main.rs -o prover/prover.wasm
  ```

---

## 4. Open-System Tamper & Defective-Proof Gate Design (`G-chain` & `G-reject`)

Because an `open-system` entry defines its **own** proof wire format, the harness cannot hardcode a `p3b-v1` parser inside `src/stark/tamper.ts`. Instead, `G-chain` and `G-reject` combine **100% wire-format-agnostic gates** with **optional section-guided + reference-verifier-checked proof tampers**:

### 4.1 Wire-Format-Agnostic Gates (Zero Knowledge of Proof Format Required)

All of the following existing `zk-verifier-bench` checks work **verbatim** on any `open-system` entry without knowing a single byte of its proof format:

1. **`G-accept`, `G-standard`, `G-opcost`:** Unchanged. Evaluates every public (24) and fresh (16) run on `bch-2026` standard and consensus VMs.
2. **`G-chain` (`src/stark/gates.ts`):** Unchanged. Tests input drop, input add (harness coin + duplicate coin), input swap, unlocking swap, foreign coin (`ANY_UNLOCKING`), cross-run unlocking mixing, and cross-run non-verdict tx mixing.
3. **`G-reject` — Transaction Level (`src/stark/tamper.ts:925–928`):** Unchanged!
   - Verdict output mutations (`outputCases`: satoshi value, recipient locking bytecode, extra output, CashToken amount/category/commitment) -> tests `CTX` introspection!
   - Unlocking push bit-flips (`pushCases`: full sweep on 2 runs, stride 7 on long pushes; first/last on remaining runs) -> catches any unchecked push bytes (`malleablePushes`).
   - Unlocking push length changes (`shapeCases`: 1 byte shorter, 1 byte longer, extra item under each input's stack).
   - Equal-length push swaps (`swapCases`: intra-input and cross-input).
4. **`G-reject` — Statement Level (`statementCases`):** Unchanged!
   - `NF` lane mutated (`+1 mod p`); `NF` lane non-canonical (`>= p`).
   - Valid `T1` proof (`other-tree`, generated by the entry's own `prover.wasm` with `treeId: 1` and checked by `verify` against `T1_ROOT`!) presented against `T0` statement.
   - Proof from statement A paired with statement B (`proof-swap`).

### 4.2 Format-Agnostic Proof-Level Tampers (Replacing Hardcoded `FORMATS['p3b-v1']`)

In `src/stark/tamper.ts`, extend `proofCases()` for `open-system` formats:

- **Mode A (Entry supplies `sections` in `prove` output):**
  - Validate `sections` covers `[0, proof.length)` with contiguous non-overlapping `{ name, at, len, unit }` ranges (where `unit ∈ { lane, ext, digest, pow, count, bytes }`).
  - Use the field modulus from `claims.system.field` (`goldilocks`, `koalabear`, `babybear`, `m31`) instead of hardcoded `FORMATS[format]`.
  - Apply the exact same `lane`/`ext`/`digest`/`pow`/`bytes` value-changing mutations + non-canonical lane checks as `p3b-v1`, **and** verify every generated tamper is rejected by the entry's own `prover.wasm verify`!
- **Mode B (Fallback / Mandatory Sanity Sweep even with `sections`):**
  - Even if an entry omits `sections` (or marks parts as `count`), run a **raw byte-flip sweep** across `proofHex` (every `k`-th byte on the 2 full runs, e.g., stride `max(1, floor(proofLen / 256))`, plus first/last byte), skipping only mutations that `prover.wasm verify` unexpectedly accepts (which itself triggers a `candidate` finding: *"proof contains unchecked malleable bytes at offset X"*!).
  - **Encoder rule preserved verbatim:** `encode()` must encode every shape-valid tampered proof (must not throw and must not produce the exact same unlocking bytes as any honest run).

### 4.3 Open-System Defective Proofs & `R1`–`R6` Review Requirements

Because the entry supplies its own `prover.wasm`, an adversarial entry could lie in `defects` or in `verify`. Therefore, `RULES.md` §8 strictly enforces:
1. **Unranked until `reviewed`:** Every `open-system` row with status `unreviewed` is exported as **claimed and unranked** (`rank: null`, `unranked: "open-system rows are unranked until reviewed"` — already enforced in `src/stark/export.ts:313`).
2. **Full `R1`–`R6` Independent Review (`stark/REVIEW.md`) extended for `open-system`:**
   - **`R1` (Proof System & Calculator Soundness + AIR ⇒ M1 Relation + ZK):** For WHIR, `R1` replaces Plonky3 powers-batching with auditing:
     1. `stark/calc/whir_bits.py` against `[BCIKS20]` + `[ACFY25]`,
     2. `ARGUMENT.md` proof of **AIR ⇒ M1 relation** (`RULES.md` §8 item 2: *"Open-system adds AIR ⇒ relation"*),
     3. **Zero-knowledge construction** (confirming no `B1`/`B2`/`B3`-class leaks and verifying hiding DOF), and
     4. Deterministic `prover.wasm` matches the declared protocol and `verify` checks every declared equation.
   - **`R2` (Owner Table & Deployed Bytecode):** Every proof field, fixed parameter, transcript step, 10 PoW checks, lane range `< p`, `CTX` `< 2^56`, and cross-input link has an explicit on-chain owner in `code/*.hex`.
   - **`R3` (Encoder Non-Verdict & Defective-Proof Ownership):** Line-by-line audit of `encode.mjs` (zero verdict logic) + cross-check of `gates.reject.defectiveProofInputs` against `R2` owners (and verifying `prover.wasm defects` actually creates genuine single-deviation proofs!).
   - **`R4` (Analytical Worst-Case Size & Op-Cost Bounds):** Especially critical for WHIR because pruned Merkle sibling counts vary per proof (`sizeConstant: false` unless padded): must prove analytical upper bounds on max siblings (`q0`, `q1`), worst-case unlocking $\le 10{,}000\text{ B}$, tx $\le 100{,}000\text{ B}$, and worst-case op-cost $\le (41 + \text{unlock}) \times 800$.
   - **`R5` (Parameter/PoW Non-Amortization & Calculator Cross-Check):** Independent cross-check of every round term in `score.json` `calc`, `h >= 32 B`, PoW $\le 28$ bits/site, and single-block non-amortization.
   - **`R6` (100-Statement Promotion + Stock BCHN Replay):** Maintainer runs 100 fresh statements with a post-submission BCH block hash `--salt` through `prover.wasm` and replays `pnpm stark:node-check` on unmodified BCHN (`testmempoolaccept` + block connect).

---

## 5. Minimal Implementation Sequence (PR Breakdown)

To keep changes surgical and leave fixed-proof scoring 100% untouched:

1. **PR 1 (Calculator promotion — prerequisite):** Fix `whir_bits.py` (`M2` items), unify output schema to `stark-calc-v1` (`module: "whir-crs"`), complete independent external review, and register `calculators["whir-crs"]` in `benchmark.json` + `src/stark/calc.ts`.
2. **PR 2 (WASI prover runner & schema):** Add `src/stark/open-prover.ts` (bubblewrap + `node:wasi` `preview1` runner with `10 min / 16 GB`, deterministic `clock`/`random` stubs, double-run determinism check, parallel statement pool up to `scorerThreads`) and extend `entry.ts` / `fresh.ts` (include `prover/` hashes in fresh seed).
3. **PR 3 (Format-agnostic tamper & scorer wiring):** Extend `tamper.ts` (`proofCases` with `claims.system.field` + raw byte-flip fallback), wire `plan.set === null` in `score.ts`, and update `export.ts` (`setKind: 'open-system'`, statement-package manifest check without fixed-proof vectors).
4. **PR 4 (First candidate submission):** After `whir-m1` resolves ZK blockers `B1`–`B3` and `M1`/`M3`/`M4`, compile `prover.wasm` (`wasm32-wasip1`), submit to `stark/submission/private-spend.open-system.bch-2026.128/`, score with `pnpm stark:score`, and queue `R1`–`R6` review.
