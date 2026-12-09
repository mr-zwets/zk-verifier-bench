# Where the harness differs from RULES.md, or had to fill a gap

Written while building HARNESS-CHANGES tasks 4, 5 and 6 (2026-12-09). Each item says what the rules
say, what the code does and why. "Gap" means the rules were silent and the code had to choose. Nothing
here is approved: each item is a proposal for the next rules revision.

Code: `src/stark/` (`types.ts`, `entry.ts`, `sandbox.ts`, `sandbox-child.mjs`, `vectors.ts`, `run.ts`).
Tests: `pnpm test:stark`.

Sections 6 to 8 were added with tasks 7 and 8 (`gates.ts`, `tamper.ts`, `tamper-worker.ts`,
`reference.ts`, `pipeline.ts`, `sweep.ts`).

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
between runs" compares runs and is not checked by the runner. G-chain checks it (§6.6).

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

## 6. Gates G-accept, G-standard, G-opcost, G-chain

**6.1 Order of the gates (gap).** RULES §6 lists the gates without an order of evaluation. The code
uses accept, standard, opcost (per run, from the runner's measurements), then chain, then reject, then
security, and reports the first one with a finding. A gate later in that order is not run after a
failure.

**6.2 One cause, one gate (deviation from the text of G-accept).** By the text, G-accept needs every
input true on the regime's VMs. Those VMs also reject an input that is too long or over its op-cost
budget, so such a run would always fail G-accept and never G-standard or G-opcost. HARNESS-CHANGES
task 7 wants each fixture to fail at its own gate. The code names the cause:
- G-standard owns size, locking type, push-only, dust and fee. It reads bytes and runs no VM.
- G-opcost owns the op-cost budget and the hash-iteration limit.
- G-accept owns the rest. An input that a regime VM rejects is run once more on the limit-free VM. If
  it fails there, the script says no, and that is G-accept whatever the other gates found. If it passes
  there, the rejection belongs to G-standard or G-opcost when one of them has a finding for that input
  about a rule the VM enforces (unlocking size, push-only, op-cost, hash iterations). If neither has
  one, it is G-accept again, with the VM's error (test: a 12,800 B stack item). A failed
  whole-transaction check is treated the same way with the rules that check enforces (sizes,
  bare-script length, dust). The fee and the P2SH20 rule are enforced by G-standard alone, so they
  explain no rejection.

A run passes only when all three gates have no finding, so the rule decides the name of a failure and
never whether there is one.

**6.3 What G-standard checks itself.** Transaction size, unlocking size, push-only, the type of every
spent locking and of every output of a non-verdict transaction (P2SH32, or bare script up to 201 B;
P2SH20 refused), dust on those outputs, and the fee of each transaction (not of the run). The verdict
transaction's outputs belong to the statement and are not type-checked. libauth's whole-transaction
check still sees them, and a failure there that no gate explains is a G-accept finding.
- A plan cannot name a P2SH20 wrap. A P2SH20 locking is still possible: a declared code item that is
  itself the P2SH20 pattern, used bare. The fixture does that.

**6.4 G-chain cases (gap).** The rules say dropping, adding or swapping an input and mixing must be
rejected. They do not say which inputs. The code tries, per transaction:
- drop: every input, when the transaction has at least two;
- add: one more input locked by `OP_1` (a coin the harness makes up) at the end and at the front, and
  at the end a second coin like an input's own with that input's unlocking;
- swap: two inputs change places, and (when their coins differ) only their unlockings do. A pair with
  the same unlocking, locking and token is skipped: only the values would move;
- mixing: each input's unlocking, and each whole non-verdict transaction, taken from the next run.

The first two runs try every pair and a copy of every input. The others try neighbouring pairs and
copies of the first and last input. An edit that yields exactly another honest run is not a tamper and
is skipped. That happens when two runs prove the same statement.

**6.5 "Rejected" is judged input by input.** RULES says rejected always means rejected by Script. The
code evaluates each input on the limit-free VM and does not call libauth's whole-transaction check
for tampers. A tamper is therefore never counted as rejected because output value exceeds input value
or because a token rule fails. An attacker could fund the transaction differently.

**6.6 "Only token commitments and values may differ between runs" (RULES §3).** Checked in G-chain:
the outputs of a non-verdict transaction must have the same count, lockings, token categories and
capabilities in every run. Satoshi values, commitments and token amounts may differ.

**6.7 Partial-check transactions.** Listed, not a failure: a transaction that a tamper changed, whose
inputs all evaluated true, before a later transaction rejected the run. For the 2-transaction layout
a′ plan this lists transaction 0 for the mixing case (transaction 0 of another run is a valid
transaction 0).

## 7. Tamper generator and G-reject

**7.1 Units.** The generator places its edits by the vector's `sections` and `unit` and knows nothing
else about p3b-v1.
- `lane` and `ext`: every 8-byte lane is one case, so an extension element gets three. The lane
  becomes v + d mod p, with d cycling through 1, p − 1, 2^32 and 2^63 mod p.
- `pow`: the witness plus 1. `digest`: one bit, at a position that moves with the unit index.
- `count`: no case. A changed sibling count is a container malformed by length (RULES §6).
- For vector 0 this gives 5,313 cases: 1,452 digests, 1,554 extension lanes, 2,304 base lanes and 3 PoW
  witnesses. A test derives the same element map from the wire format alone (the reference parser and
  the verifying key) and compares.

**7.2 Non-canonical lanes (stricter than the text).** RULES asks for value-changing mutations. The
code also sets the first and last lane of every lane section to 2^64 − 1, which is not below p. The
format says such a proof must be rejected, and the reference verifier does. 25 cases per run.

**7.3 Reference verifier.** `src/stark/reference/p3b-v1/verify-batch.mjs` is a byte-identical copy of
the verifier repo's file (hash pinned, tested). Every proof-level tamper and every changed NF is
checked against it before it goes to the entry. If the reference accepts one, the run stops as
`infrastructure`. It reads verifying-key data from a file the caller names
(`fixtures/layout-a/vk/Z128+cap=5.json` today, `stark/statements/…/vk/` after task 3).

**7.4 Encoder rule.** A tampered proof is encoded once (honest statements are encoded three times,
§2.4). The answer must differ from the honest run's answer, and from both honest answers for "proof A
with statement B". An answer that does not fit the plan counts as a refusal.
- A proof under another parameter set may be refused: it has other lengths, so it is not shape-valid
  for this set. If the encoder does encode it, Script must reject it.
- ROOT and CTX lanes of the public values are not mutated. ROOT is a script constant and CTX is
  computed from the outputs, so an encoder may ignore both. CTX is covered by the output cases.
- "Proof A with statement B" needs two runs with different statements. Two proofs of one statement
  are skipped: that combination is a valid run.

**7.5 Bit flips in unlocking pushes (gap: how many).** "Bit flips in every unlocking push" does not
say how many. Every bit of 98 KB would be 780,000 cases per run. The code flips:
- full sweep (two runs): pushes up to 8 B, the lowest and highest bit of every byte; up to 64 B, one
  bit of every byte; longer, one bit of every 7th byte plus the highest bit of the last byte. Stride 7
  walks through all eight byte positions of a lane and all eight bits.
- light sweep (the other runs): three bits per push.

The flipped item is pushed again in its minimal encoding, so a flip is never rejected for a
non-minimal push. An empty item becomes `0x01`.

**7.6 Malleable pushes.** A push is named by (transaction, input, instruction index), the same in
every run. An accepted flip in a push that `claims.json` does not list fails the gate. A listed push
that no run has fails it too. `malleableBytes` is the encoded size of the listed pushes.

**7.7 Threads.** Cases run on worker threads, at most `limits.scorerThreads` (8). The measurements
below used 6. A worker starts one encoder sandbox process per batch of 24 cases, so at most one core
per worker is busy. The sandbox processes run at nice 10. The worker threads have the priority of the
command: start it under `nice`. When one worker reports a failure the others are stopped at once. An
encoder process they had started is not killed: it ends with its batch, or with the scorer process.

**7.8 What the sweep does not show.** Everything in RULES §6 "What the gates do not show" holds. In
addition: `fixtures/gates/baked-ok` is an entry whose script compares a hash of the proof with a
constant. It passes every gate built so far. Only the fresh statements (task 9) fail it.

## 8. Measured on the baseline (2026-12-09)

`pnpm stark:sweep` on the layout a′ fixture, 6 worker threads, strict sandbox, under `nice`, other
agents active on the machine. Four statements of one tree: vector 0, a second proof of it, and output
profiles 1 and 2. Two runs with the full sweep, two with the light one. Foreign proofs: two for other
trees, one under Z128 cap 0.

| | 1 transaction (12 inputs) | 2 transactions (11 + 5 inputs) |
|---|--:|--:|
| G-accept, G-standard, G-opcost | passed | passed |
| G-chain cases, all rejected | 310 | 378 |
| G-chain time | 1.3 s | 1.5 s |
| G-reject cases | 39,621 | 49,145 |
| proof level (of these, non-canonical lanes) | 10,772 (100) | 10,772 (100) |
| statement level | 23 | 23 |
| verdict outputs | 38 | 38 |
| bit flips in unlocking pushes | 28,784 | 38,308 |
| tampers accepted | 0 | 0 |
| encoder refusals, same-bytes answers | 0 | 0 |
| accepted bit flips (malleable pushes) | 0 | 0 |
| checked against the reference verifier, accepted by it | 10,788, 0 | 10,788, 0 |
| G-reject time on 6 threads | 174 s | 179 s |
| the same, summed over threads: encoder, reference, VM | 214 s, 114 s, 664 s | 221 s, 118 s, 661 s |
| whole command | 180 s | 185 s |
| partial-check transactions | none | transaction 0, for the 4 mixed-transaction cases |

- One full-sweep run of the 1-transaction plan (vector 0) has 5,338 proof-level cases and 14,206 bit flips.
- Averaged over all cases, one case costs 25 ms of one core. The encoder takes 20 ms per encoded
  case, the reference verifier 11 ms per checked case, and the VM 17 ms per case on average.
  HARNESS-CHANGES estimated 0.15 s per case.
- An earlier run of the same sweep, before the non-canonical cases were added, took 199 s for G-reject
  (39,521 cases). The machine was shared, so times vary by about 15 %.
- The light sweep alone (`--full-runs 0`), 2-transaction plan, four runs: 1,117 G-reject cases in
  5.5 s. Measured before the non-canonical cases were added (25 per run).
- Not measured: the full public set (24 runs, 22 of them light) and the fresh set. A light run has
  about 270 cases, so 22 more runs would add about half a minute. This is an estimate.

## 9. Observations for the rules (not deviations)

- **Dead weight counts a real witness.** RULES §4 reports all-zero pushes as dead weight. In S7 vector 1
  the commit-phase PoW witness is 0, so its 8-byte push (9 B with the opcode) is reported as dead
  weight although it is part of the proof. With 2 PoW bits this happens for about one proof in four.
  A length threshold, or naming the column "all-zero pushes", would avoid the wrong reading.
- **Baseline score.** Layout a′ in one transaction scores 100,214 B for profile 0 (98,690 B of
  transaction plus 12 funding outputs of 127 B). RULES §4 had this as an estimate. It is now measured
  by the runner, for the three S7 statements only.
- **Output profile 3 (a token output) has no source for the token.** RULES §2.1 has a statement that
  pays a token. G-accept needs whole-transaction verification, which includes the token rules, and
  nothing says which input brings the token. Measured with a profile-3 statement: every input of the
  1-transaction layout a′ accepts it on both VMs (98,766 B), and the transaction fails token validation.
  The 2-transaction layout rejects it in Script: its verdict transaction requires that no output
  carries a token (the NFT thread). The rules need a funding rule for statement tokens, or profile 3
  has to go.
- **Output profiles change the size.** Layout a′ in one transaction: 98,690 B for profile 0, 98,724 B
  for profile 1 and 98,734 B for profile 2 (measured, one statement each). The score is the largest
  run, so the baseline's score depends on the public set's largest output profile.
- **Two notes of one tree.** The prover gives a new ROOT for every leaf of `m1@LEAF@WSEED`, so the
  fixture's extra statements share NF. A second note under the same ROOT needs T0 (task 1).
- **Sandbox trust.** The harness now executes entry code. `sandbox.ts` and `sandbox-child.mjs` have
  had no independent review. HARNESS-CHANGES asks for one.
