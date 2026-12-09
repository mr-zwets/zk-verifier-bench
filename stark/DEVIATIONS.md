# Where the harness differs from RULES.md, or had to fill a gap

Written while building HARNESS-CHANGES tasks 4, 5 and 6 (2026-12-09). Each item says what the rules
say, what the code does and why. "Gap" means the rules were silent and the code had to choose. Nothing
here is approved: each item is a proposal for the next rules revision.

Code: `src/stark/` (`types.ts`, `entry.ts`, `sandbox.ts`, `sandbox-child.mjs`, `vectors.ts`, `run.ts`).
Tests: `pnpm test:stark`.

## 1. Entry format

**1.1 Encoder interface (gap).** RULES §3 says `encode.mjs` is a pure function from (proof bytes,
public values, statement outputs) to the unlocking of every input and the outputs of non-verdict
transactions. The code fixes it as:

```js
// encode.mjs
export function encode({ proof, publicValues, outputs }) {
  // proof: Uint8Array. publicValues: bigint[]. outputs: [{lockingBytecode: Uint8Array,
  //   valueSatoshis: bigint, token?: {category: hex string, capability?, commitment?: Uint8Array, amount?: bigint}}]
  return { txs: [ { unlockings: [Uint8Array, ...], outputs: [...] }, ... ] };
}
```

- One element of `txs` per plan transaction, in plan order.
- `unlockings[i]` is the complete unlocking bytecode of input i. For a P2SH32 input it ends with the
  push of the redeem script. The harness adds nothing.
- `outputs` is required for a transaction that is not the verdict and forbidden for the verdict.
- Byte values may be returned as `Uint8Array` or hex, amounts as `bigint`, safe integer or decimal
  string. `encode` may be `async`.
- A token category is hex in the order a transaction id is written (libauth's order). Script sees the
  reverse.

**1.2 Code hashes (gap).** `plan.json` `sha256` is the SHA-256 of the script bytes, not of the `.hex`
file. A `.hex` file is lowercase hex with at most one trailing newline, so one script has one file
form. Every file under `code/` must be declared.

**1.3 `claims.json` field names (gap).** `{schema: "stark-claims-v1", zeroKnowledge, malleablePushes:
[{tx, input, push, reason}], deploymentPremises: [string], baseline?: {id, changedFiles}, system?}`.
`system` (open-system declarations) is stored as given and not checked yet.

**1.4 Plan graph, stricter than the text.**
- The verdict transaction must be the last one. RULES §6 says tampers must be rejected "at or before
  the verdict transaction", which only makes sense if nothing follows it.
- Every declared funding output must be spent, exactly once. An unspent one would sit outside the
  score.
- An input may spend only a funding output or an output of an earlier transaction, and no output twice.

**1.5 Loader additions.** File and directory names are limited to letters, digits and `. _ + = @ -`.
Hard links are refused as well as symlinks. `plan.json` `id` must equal the directory name. A
`prover/` directory in a fixed-proof entry is refused. On a category that requires zero knowledge,
`claims.json` must say `yes` or the entry is refused at load.

**1.6 "8 MB"** is read as 8,000,000 bytes.

**1.7 What the loader leaves to the gates.** P2SH20, P2S lockings over 201 B, unlockings over 10,000 B,
transactions over 100,000 B, fee and dust are not checked at load. HARNESS-CHANGES task 7 wants each
to fail at its gate "and at no earlier one". The runner reports the figures the gates need.

## 2. Encoder sandbox

**2.1 Linux and bubblewrap.** Node 24's permission model can deny file reads outside a directory,
file writes, child processes, worker threads, native addons, WASI and `process.binding`. It has no
network permission. The network is therefore cut by a network namespace (`bwrap --unshare-all`).
- `strict` mode (default) needs a working `bwrap`. Without it the run fails as `infrastructure`.
- `weak` mode (`STARK_SANDBOX=weak`) uses the permission model alone. The operating system does not
  block the network then. In-process guards record and refuse network calls, but entry code runs in
  the same process and can undo them. Weak mode is for a contributor's own entry on a machine without
  bubblewrap (macOS, Windows). CI and maintainer runs must use strict mode. The mode is returned with
  every run (`isolation`), so task 11 can write it into `score.json`.

**2.2 "Read access to the entry directory only".** Inside the sandbox the entry directory is mounted
read-only at `/entry` and Node is started with `--allow-fs-read=/entry`. The sandbox root also holds
the Node binary and the system library directories (`/usr`, `/lib*`), which the Node process needs to
start. Entry code cannot read them through Node's file API.

**2.3 Limits (gap).** RULES gives limits for the whole scorer, not for the encoder. The code uses, per
sandbox process: 20 s to start, 20 s per call, 2,048 MB of V8 heap, resident memory of the process
tree at most heap limit + 512 MB (polled every 100 ms, Linux only), 64 MB of output. They are in
`benchmark.json` under `limits.encoder`. There is no cgroup, so the memory limit is not a hard one:
a fast allocation can overshoot between two polls. CPU threads are not limited (worker threads are
denied, so entry JavaScript runs on one thread). The process runs at nice 10.

**2.4 Purity check.** Every request is encoded twice in one process and once in a second process. All
three answers must be byte-identical. This catches use of time, randomness, call order and leftover
state. It does not catch an encoder written to behave during the check (RULES §6 says the same of the
tamper tests).

**2.5 What is reported as a violation.** A network call, a child process or a worker thread is
recorded even if the entry catches the exception, and fails the run as `candidate`. A denied file
read fails the run only if the exception reaches the harness. A denied read that the entry catches is
not seen. It also gave the entry nothing.

**2.6 A refusal is data.** If `encode` throws for a request, the sandbox returns that as a per-request
outcome. G-reject needs this to apply the encoder rule ("a refusal fails the gate") per tamper. For
honest runs `expectEncodings` turns the first refusal into a `candidate` failure.

**2.7 WebAssembly** is available inside the sandbox (an open-system prover will need it). WASI is not.

## 3. Plan runner

**3.1 Transaction fields (gap).** Every plan transaction has version 2, locktime 0 and sequence number
0 on every input (`benchmark.json` `transaction`). An entry cannot choose them. A verifier that reads
them by introspection sees these values.

**3.2 Funding transaction.** "Real transactions with real txids" needs the funding outputs to sit at
real outpoints. The runner builds one funding transaction whose outputs are the plan's funding outputs,
in order. Plan inputs spend `<its id>:<i>`. Its own inputs are synthetic: a fixed base outpoint, plus
one outpoint `<category>:0` per token category that the funding declares, which is how a category is
created on chain. The funding transaction is not evaluated and not counted. Only the bytes of its
outputs enter the score. A plan that needs a token therefore declares (bakes) its category. The node
check (task 15) already expects a rebuild for the rig's category.

**3.3 Accept criterion.** An input is accepted when libauth's own success test passes (no error, a
true top item; libauth enforces the clean stack and push-only rules during evaluation). The Groth16
harness also requires the top item to be exactly `0x01`. The STARK runner does not, because a
rejection test must use the node's criterion: a state that the node accepts must never count as
rejected.

**3.4 Op-cost and hash iterations.** As RULES §6 says, the larger of the standard and the consensus
figure is used. They differ: relay policy charges 192 per hash iteration and consensus 64, so the
standard op-cost is larger by 128 × iterations. The recorded "BCHN-adjusted" figures of the verifier
repo are the standard ones. The hash-iteration limit ⌊(41 + unlocking)/2⌋ is the relay limit. The
consensus limit is seven times higher.

**3.5 Output lockings.** An output of a non-verdict transaction is accepted if its locking is a
declared code item under either wrap (P2S or P2SH32). "Only token commitments and values may differ
between runs" compares runs and is not checked by the runner. It belongs to a gate.

**3.6 Whole-transaction verification** is libauth's `verify` on both VMs. It re-evaluates every input,
so one run costs four evaluations per input (about 1.3 s for layout a′ on one core, measured).

## 4. Registry

**4.1** `benchmark.json` names the verifying-key file of each set (`statements/private-spend/vk/…`).
Those files do not exist until task 3. Nothing reads them yet.

**4.2** Sets are keyed by the name in the vectors (`Z128+cap=5`). The 100-bit floor has no set, so no
fixed-proof entry can load on a 100-bit board (RULES §2.3 says the same).

**4.3** A board id is refused when its category is closed. Boards are not listed in `benchmark.json`.
They are the products category × tier × regime × floor.

## 5. The layout a′ fixture is not a valid entry under the rules

`src/stark/fixtures/layout-a/` is the acceptance fixture of task 6. It is temporary.
- It is three entries, not one. ROOT is a script constant and each S7 statement has its own tree
  (RULES §11.1), so each vector needs its own code. An entry under the rules has one code set for all
  statements. That needs the benchmark tree T0 (task 1).
- A fourth entry is the two-transaction plan (NFT thread) for vector 0. It tests chained
  transactions. Its token category is a test constant.
- The vectors are the committed S7 prover vectors converted to `stark-vector-v1`. `gen` holds the
  prover's case, leaf and seeds, not `{tree, note, profile, seedHex}`. `unit` was assigned from the
  section names by the exporter, and each `siblings` section was split into its 2-byte count and the
  digests. Task 3 should emit units from the prover.
- All three statements use output profile 0 (one payment).
- Each entry carries byte-identical copies of the encoder model files of bch-zk-verifiers
  (`SOURCE.json` lists commit and hashes).

## 6. Observations for the rules (not deviations)

- **Dead weight counts a real witness.** RULES §4 reports all-zero pushes as dead weight. In S7 vector 1
  the commit-phase PoW witness is 0, so its 8-byte push (9 B with the opcode) is reported as dead
  weight although it is part of the proof. With 2 PoW bits this happens for about one proof in four.
  A length threshold, or naming the column "all-zero pushes", would avoid the wrong reading.
- **Baseline score.** Layout a′ in one transaction scores 100,214 B for profile 0 (98,690 B of
  transaction plus 12 funding outputs of 127 B). RULES §4 had this as an estimate. It is now measured
  by the runner, for the three S7 statements only.
- **Sandbox trust.** The harness now executes entry code. `sandbox.ts` and `sandbox-child.mjs` have
  had no independent review. HARNESS-CHANGES asks for one.
