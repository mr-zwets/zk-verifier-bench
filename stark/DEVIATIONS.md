# Where the harness differs from RULES.md, or had to fill a gap

Written while building HARNESS-CHANGES tasks 4, 5 and 6 (2026-12-09). Each item says what the rules
say, what the code does and why. "Gap" means the rules were silent and the code had to choose. Nothing
here is approved: each item is a proposal for the next rules revision.

Code: `src/stark/` (`types.ts`, `entry.ts`, `sandbox.ts`, `sandbox-child.mjs`, `vectors.ts`, `run.ts`).
Tests: `pnpm test:stark`.

Sections 6 to 8 were added with tasks 7 and 8 (`gates.ts`, `tamper.ts`, `tamper-worker.ts`,
`reference.ts`, `pipeline.ts`, `sweep.ts`).

Sections 10 to 13 were added with tasks 3, 9 and 10 (`statements.ts`, `prover.ts`, `vectors-gen.ts`,
`fresh.ts`, `calc.ts`, `stark/calc/stark_bits.py`, `stark/statements/private-spend/`).

Sections 14 to 16 were added with tasks 11 and 12 (`score.ts`, the baseline entry under
`stark/submission/`, `stark/AGENTS.md`). §5, §9 and §10.4 describe the state before them: the fixture
entries of §5 are gone, and §14 answers the open point about output profile 3.

Section 17 was added with task 13 (`export.ts`, the `stark` section of `results.json`).

Section 18 is the rules-and-gates review. Section 19 is the fix phase after it, with the declared
parameter sets of RULES §2.3 (`declared.ts`). Section 20 is the integration of the sandbox worker and
the candidate entry. Section 21 is the independent review before the merge. Section 22 is the BCHN
run of task 15 (`node-check.ts`, `bchn.ts`). Section 23 is triage (task 16). Section 24 is the fix
phase after §21: the defective proofs (task 18), the node check and the declared-set record in the
export. Figures in §16 to §22 are those of their day; the scores of both entries were made again in §24.
Section 25 is the re-review before the merge. Section 26 closes its finding: the entries' encoder
gives no verdict, and `score.json` names the inputs that reject each defective proof.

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
network permission. Worker threads are allowed (`--allow-worker`), see 2.3. The network is therefore cut by a network namespace (`bwrap --unshare-all`).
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
a fast allocation can overshoot between two polls. The process runs at nice 10.

The heap limit is the limit of one thread. The sandbox process runs entry code on a worker thread
with `resourceLimits` (old generation 2,048 MB, young generation 48 MB, stack 4 MB). At the limit
Node stops the thread, and the run fails as `candidate` with "out of memory (heap limit N MB)". The
process does not crash. Before, the limit was the process's `--max-old-space-size`: V8 called
`abort()` at the limit, and each such run left a SIGABRT core dump. The main thread of the sandbox
process runs no entry code and is the only writer of protocol lines.
- *No heap flag for the process.* V8 applies `--max-old-space-size` to every thread, over a worker's
  `resourceLimits` (measured on Node 24: a worker with a 64 MB limit grew to the flag's 4,096 MB).
  The main thread therefore has V8's default limit. Its memory is inside the resident-memory limit.
- *Not covered.* V8 gives a thread at its limit a small allowance. One allocation larger than that
  (seen at a 64 MB limit: `new Array(1 << 24).fill(1.5)`) still ends in `abort()`. That run fails as
  `candidate` too, with the same "out of memory" text. To keep it from being recorded as a crash,
  Node is started through `prlimit --core=1:1` where `/usr/bin/prlimit` exists: with a core-file
  limit of 1 byte the kernel does not pass the dump to a handler such as systemd-coredump (a limit
  of 0 does not have that effect). Without `prlimit` (macOS, Windows, some Linux systems) this case
  leaves a core dump as before.
- *Worker threads of entry code.* Node's permission model has to allow worker threads for the
  harness's own. Entry code is kept from starting more by an in-process guard only (2.5), and entry
  code can undo guards. A thread started that way has the same permissions and namespaces, its
  memory counts in the resident-memory limit and the time limits end the whole process. So CPU
  threads are not limited by a barrier, only by that guard.
- *Messages.* Entry code can post messages to the main thread. The main thread accepts one `loaded`
  and one answer per request, in order, and nothing else, so a forged message can only be the
  entry's own answer. The nonce of the protocol never reaches the worker.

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
They exist since task 3 (§10). `loadPublicSet` gives the path to the reference verifier.

**4.2** Sets are keyed by the name in the vectors (`Z128+cap=5`). The 100-bit floor has no set, so no
fixed-proof entry can load on a 100-bit board (RULES §2.3 says the same).

**4.3** A board id is refused when its category is closed. Boards are not listed in `benchmark.json`.
They are the products category × tier × regime × floor.

## 5. The layout a′ fixture is not a valid entry under the rules

**Replaced in task 12.** The fixture entries were removed. The tests now run the baseline entry
(`stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5`) on the statement package,
and a two-transaction export of the same layout (`src/stark/fixtures/layout-a-2tx/`). The S7 vectors
stay under `src/stark/fixtures/layout-a/vectors/` as statements for the gate fixtures. The text below
is what the fixture was.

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
  fixture's extra statements share NF. A second note under the same ROOT needs T0 (task 1). Done:
  the statement package (§10) has 24 statements of T0 with 24 notes.
- **Sandbox trust.** The harness now executes entry code. `sandbox.ts` and `sandbox-child.mjs` have
  had no independent review. HARNESS-CHANGES asks for one.

## 10. Statement package and public vectors (task 3)

**10.1 All four sets are committed.** `stark/statements/private-spend/` holds 24 public vectors and
one other-tree vector for each of cap 0, 3, 5 and 7: 100 vector files of about 153 KB, 115 files and
16.2 MB in all, about 9 MB compressed (the repository's pack was 152 MB before). That was judged small enough. The gain: `--fast` on any
registered set needs no prover.

**10.2 Layout beyond HARNESS-CHANGES §B (gap).**
- `spec/` holds byte-identical copies of AIR-SPEC.md, the Poseidon2 constants, FORMAT.md, TREE.md and
  the prover's BENCH.md, with `spec/SOURCE.json`. `SPEC.md` says which parts are normative and adds
  what no source file had: the derivation of statements from a seed.
- `other-tree.json` (T1) and `vectors/<set>/other-tree.json`: the "valid proof for another tree" of
  RULES §6. It is public statement 0 proved for T1.
- The "valid proof for another set" is public vector 0 of the next registered set.
- `statements.json`: the 24 statements without proofs.
- The manifest covers every file of the directory, the specification included.

**10.3 Statement derivation (gap).** RULES §2.1 says statements cycle through four output profiles.
It does not say how notes and outputs are chosen. `deriveStatement(seed, k)` fixes it (SPEC.md §4):
profile k mod 4, note and hiding seed from hashes of the seed, outputs with hashed lockings.
- **Sizes are fixed per profile** (34, 68, 78, 114 B of outputs). Otherwise the score, which is the
  largest run, would depend on the seed, and an entrant could search for a seed with small outputs.
- **Values are 1,000 to 99,999 sats per output.** A plan's funding is fixed in `plan.json`, so the
  outputs need an upper bound that a plan can fund: under 200,000 sats per statement.
- **The public seed** is SHA-256("verifier.cash/stark/private-spend/public/v1"). The same 24
  statements are proved under every set.
- **Notes can repeat inside a set.** The 24 public statements happen to use 24 different notes.

**10.4 Profile 3 is in the set and cannot pass (open, §9).** Six public statements and four fresh
ones pay a token. The token category differs per statement, so a plan cannot bake it either. The
vectors follow the rules as written. The rules must add a funding rule for statement tokens or drop
the profile. Dropping it is a change of `PROFILE_COUNT` and one regeneration.

**10.5 Vector details.**
- `prover.rev` is left out. The prover's commit (`9dd83a6`) is on a `wip/` branch and would change
  on a rebase. `prover.srcSha256` identifies the sources and is what the harness checks.
- The strict reader `validateProvedVector` is used for package and fresh vectors. It checks the
  prover identity, `gen`, the outputs and ROOT against the derived statement. The fixture vectors of
  §5 have another `gen` and stay on the plain reader.
- The unit `bytes` stays in the schema. The prover does not use it and the strict reader refuses it.

**10.6 `vk/<set>.json`.** The prover writes `params`, `shape`, `dag`, `preprocessedCommitment` and
`prover`. The generator adds `calc`, the calculator's report on that file, by editing the text: the
DAG holds integers above 2^53, which a JavaScript round trip would change. `benchmark.json` gained
`prover` (crate, version, Plonky3 pin, source hash) and `calc` (script, version).

**10.7 Where the prover comes from.** The binary is not in this repository. The harness takes it from
`STARK_PROVER` or `.cache/stark/prover/pq-stark-batch-prover` and requires the pinned `srcSha256` from
its `version` command. The binary's own SHA-256 is recorded as the reference build and not required:
another compiler gives another file. Nobody has checked that another compiler gives the same proofs.
The public vectors would show a difference (`pnpm stark:vectors --check`); fresh proofs have no such
check beyond the reference verifier accepting them.

## 11. Fresh statements (task 9)

**11.1 Seed bytes (gap).** RULES §2.1 gives the seed as a concatenation without separators. The code
hashes `"stark-fresh-v1" ‖ 00 ‖ rules version ‖ 00 ‖ SHA-256(plan.json) ‖ u32le(n) ‖ n code hashes
in ascending order ‖ u32le(|salt|) ‖ salt`, so no field can run into the next.

**11.2 `plan.json` is hashed as stored.** A space added to `plan.json` gives another seed at no cost
in bytes. An entrant can therefore try many seeds. With fixed output sizes (§10.3) this cannot lower
the transaction overhead, but it can select 16 statements whose proofs are small, or statements that
a faulty verifier happens to accept. The promotion set (100 statements, a later block hash in the
salt) is the answer the rules already have. Hashing a canonical form of the plan would remove the
free choice; a code byte would still give one. Not changed here.

**11.3 What is outside the seed.** `encode.mjs` and `claims.json`. An encoder can be edited without
moving the statements. It sees the proofs only when the harness hands them over, and Script must
accept them, so it cannot bring a proof the code was built around.

**11.4 Promotion.** `--salt <hex>` bytes go into the seed as they are. How a block hash becomes the
salt is not coded. `counts.promotion` statements are k = 0 … 99 of that seed.

**11.5 Cache.** `<cache>/fresh/<source hash, 16 hex>/<set>/<seed>/<kkk>.json`. A file is used only
if the strict reader accepts it as the vector of the derived statement. Anything else is proved again.
The cache is not shared between prover versions.

**11.6 Not built.** Fresh statements for open-system entries (their own prover in the sandbox).

**11.7 "The same 16 statements on two machines" was not tested on two machines.** What was run:
- the statements without proofs are a pure function of the files (known-answer tests);
- the 16 fresh proofs of `fixtures/gates/baked-ok` were made twice, at 1 thread and at 6, into two
  caches: 16 of 16 files byte-identical;
- the whole public package was written at 6 threads and regenerated at 3: 107 of 107 files identical.
8 threads was not run (machine limit of 6 for this work). One machine, one compiler.

## 12. Calculator (task 10)

`stark/calc/stark_bits.py` 1.0.0. Standard-library Python. Every figure is calculated, not proved.

**12.1 What was packaged.** The functions that `params8.py --asbuilt` uses, copied without change of
arithmetic from `params5.py`, `bytes8.py` and `params8.py` (the file marks each block).
`stark/calc/crosscheck.py` runs both code bases on every registered vk and requires equal round
figures for every list-size parameter m = 3 … 24. They are equal.

**12.2 Refusals (exit 3).** A digest below the floor's minimum (32 B for 128, 25 B for 100), more than
28 PoW bits at any site, a floor without a board, a proof format other than p3b-v1, a vk whose shape
is not the one the model gives for its parameters, or whose `params` and `shape` disagree.
RULES §7 says PoW bits count "at most 28 per site". The code refuses a set above 28 instead of
counting 28, as task 10 asks.

**12.3 Below the floor (exit 1).** The row is computed and `failures` says why. The decision uses the
unrounded figure. The printed ones are rounded to 0.01.

**12.4 The three shown columns.**
- strict digest: min(λ_IOP, 4h − log2(3)/2) = 127.21 for h = 32.
- quantum: 8h/3 = 85.33 bits, generic collision search on the digest.
- preprint: λ_IOP with the DKT26 line count in place of the BCIKS20 terms: 131.29 for M1 under Z128,
  query round binding, at m = 24, the end of the search range. For one table it equals
  `params5.rounds_p3` with regime `DKT` (checked). The sums for several tables are formed as in the
  ranked rows and have no test vector. **BCHKS25 is not implemented**, although RULES §7 names it.

**12.5 Zero knowledge.** With a `yes` declaration the calculator requires a hiding set, the hiding
budget, random codewords ≥ extension degree and salt ≥ 128 bits. The salt is counted as 64 bits per
element. Two Goldilocks elements hold 128 − 6.7·10⁻¹⁰ bits of entropy; the report says so.

**12.6 Open-system input (`--system`, schema `stark-calc-input-v1`).** One module exists, `fri-deep`:
the Plonky3 batch-stark arrangement over Goldilocks with SHA-256. The declaration gives the tables,
the FRI parameters, the theorem of every round and the transcript order. Theorem names and order must
be the ones the module computes; anything else is refused. LDE heights, fold arities and batched
openings are derived from the declared tables, not declared. A system with another arrangement of the
same components cannot be expressed yet. Example: `stark/calc/examples/m1-z128-cap5.system.json`.

**12.7 What the calculator does not tie down.** It reads `params` as the prover wrote them. That the
Script enforces these parameters is not checked by any gate. For a fixed-proof entry the tamper
sweep and the reference verifier work on the same vk; for the rest see RULES §6 "What the gates do
not show".

**12.8 LogUp rows.** The LogUp round uses Haböck 2022/1530, which is not in the accepted list of
RULES §7. Such a row gets a note in `restsOn`. M1 has no lookups.

**12.9 Not wired.** `calc.ts` returns the columns of `score.json`. The G-security gate itself and the
check that an entry's set is the one the row was computed for belong to task 11.

## 13. Measured for tasks 3, 9 and 10 (2026-12-09)

Under `nice`, machine shared with other agents.

| | |
|---|--:|
| `pnpm stark:vectors`, 4 sets, 100 proofs, each checked by the reference verifier, 6 threads | 122 s |
| `pnpm stark:vectors --check`, the same at 3 threads | 174 s, 0 of 107 files differ |
| 16 fresh statements, cap 5, 1 thread | 66 s |
| the same, 6 threads | 17 s |
| the same, from the cache | 0.7 s |
| reference verifier on the 100 package proofs | 4.3 s |
| `pnpm test:stark` with the prover: 146 tests (142 and 4 skipped without it, 22 s) | 31 s |

Proof sizes of the 24 public statements (they vary with the query positions):

| set | smallest B | largest B | mean B |
|---|--:|--:|--:|
| `Z128+cap=0` | 71,984 | 75,056 | 73,337 |
| `Z128+cap=3` | 72,752 | 75,696 | 74,298 |
| `Z128+cap=5` | 73,520 | 77,104 | 75,813 |
| `Z128+cap=7` | 83,120 | 84,912 | 84,197 |

The 16 fresh proofs of the baked fixture were 75,184 to 76,848 B. These samples do not bound the size.

Calculator, all four sets: λ_IOP 128.06 (fold1 binding, m = 5), λ 128, strict digest 127.21, rounds
ali 174.94, deep 155.17, batch 136.33, fold1 128.06, query 128.70.

**Not run:** the layout a′ baseline on the T0 vectors. The fixture entries hold the ROOT of their own
trees, so they reject every T0 statement. The baseline must be exported again for T0 (task 12).
**Shown instead:** the baked-proof fixture passes on the statements it was built for and fails
G-accept on its fresh statements (`prover.test.ts`).

## 14. Statement tokens: who brings the token of output profile 3 (rule added, task 12)

RULES §2.1 has a statement that pays a token. RULES §6 G-accept needs whole-transaction verification,
which includes the token rules. Nothing said which input brings the token (§9, §10.4). Without an
answer no entry can pass: measured on the baseline without the rule below, all 12 inputs accept the
six public profile-3 statements and the six transactions fail token validation. That is a gap in the
rules, not a property of the verifier.

**The rule the code now has.** A plan may mark one funding output with `"statementTokens": true`.
- When the statement's outputs carry a token, the harness puts the same token (category, capability,
  commitment, amount) on that funding output, for that run. The funding transaction creates the
  category, as for a declared token (§3.2).
- The marked output declares no token of its own and must be spent by the verdict transaction.
- Without a mark nothing changes, and a statement with a token fails G-accept as before.
- The token prefix is part of the funding output, so it is counted in the score (46 B for profile 3).
- A statement with more than one token output is not covered: one coin holds one token. The
  registered statements have at most one.

**Why this form.** A verifier may pin its number of inputs (the baseline does), so the harness cannot
add an input of its own. A real deployment would hold the token on a coin of the contract; the mark
says which coin. The entry still has to bind the token output: CTX covers it, and the tamper sweep
removes the token and changes its category, capability, commitment and amount (5 cases per profile-3 run).

**What it does not test.** That the entry's code looks at the token on its input. The baseline does
not: the token is bound through the outputs only. An entry whose verdict transaction forbids token
outputs (the two-transaction layout a′ does, because of its NFT thread) still cannot pass profile 3.
That is a property of such a plan and stays a G-accept failure.

`plan.json` is hashed into the fresh seed as stored, so adding the mark changes the fresh statements.

**Output tampers move the token with them (added in the rules-and-gates review).** Before, a tamper of
the verdict outputs (token removed, other category, capability, commitment or amount, a token added)
left the honest token on the marked coin. A script that only compared the output's token with the
coin's would then reject every token tamper without binding the token to the statement, although
anyone can fund a coin with the same locking and another token. Now `editSpec` puts the token of the
changed outputs on the marked coin (`carryStatementToken` in `run.ts`), so only the script's binding
of the outputs (CTX) can reject these cases. Outputs with two tokens keep the honest funding. The
baseline still rejects every case (`tamper.test.ts`, and `--fast` on the public set: 6,482 G-reject
cases, all rejected). No gate fixture shows a script that compares tokens only.

## 15. Scorer `pnpm stark:score` (task 11)

`src/stark/score.ts`. It loads the entry, the public set and the fresh statements, runs the calculator,
calls `evaluateEntry`, adds G-security and writes `score.json` or `fail.json`.

**15.1 Flags (gaps in HARNESS-CHANGES §C).**
- `--fresh <n>` belongs to a promotion run and needs `--salt`. Alone it is refused: a scoring run with
  fewer than 16 fresh statements would be a weaker check under the same file name.
- A promotion run is the scoring run plus n more statements (default `counts.promotion`, 100) from the
  salted seed. `score.json` then has a `promotion` field. The score is the largest run of all three sets.
- `--fast` takes no `--salt`, `--fresh` or `--out`.
- Added: `--prover <binary>`, `--cache <dir>`, and `--fixture` for an entry outside
  `stark/submission/<board>/`.
- `--threads` defaults to `limits.scorerThreads` (8), or the machine's cores if fewer. A larger value is
  refused. The same number goes to the prover.

**15.2 Which runs get the full sweep.** RULES §6 says "full sweep on two runs". The scorer takes public
statement 0 and fresh statement 0, so one of the two cannot be known before the code is final.

**15.3 What `score.json` holds beyond §C.** `scoreRun` (the run that gives the score), `statements`
(counts), per run `deadWeightBytes`, in `gates.reject` the runs with the full sweep, the number of
tampers checked against the reference verifier and the malleable pushes, and in `versions` the calculator
and the sandbox isolation. `deadWeightBytes` at the top is the largest figure over the runs.
- **Nothing in it changes from run to run.** Wall time, threads and memory are printed, not written.
  Two runs of one entry on one harness commit give byte-identical files (tested by
  `pnpm test:stark:full` against the committed file, the commit id aside).
- `sizeConstant` is true when every run has the same unlocking length on every input.
- `versions.harnessCommit` ends in `+dirty` when tracked files differ from the commit.

**15.4 `fail.json`** also holds the first findings of the failed gate (at most 50). `id` is null when the
entry could not be loaded.

**15.5 One file at a time.** Writing `score.json` removes an older `fail.json` and a candidate
failure removes an older `score.json`, so a directory never shows a score next to a failure. An
infrastructure failure (no prover, time limit, the machine) never removes a `score.json`: next to one
it is printed and not written (changed in the measurement review: a run without the prover used to
delete the committed score). Without `--out` the scorer creates no directory.

**15.6 Exit codes.** 0 pass, 1 candidate, 2 infrastructure. Also 2: a bad command line, and a candidate
failure whose `fail.json` could not be written.

**15.7 G-security (RULES §7), as built.** The calculator runs on the vk file of the entry's set with the
board's floor, the PoW cap and the entry's zero-knowledge claim. The gate fails (candidate) when the
calculator refuses the set, reports a failure (digest, hiding budget, salt) or computes fewer bits than
the floor. For a fixed-proof entry all of that is decided by the set it names. The check that the
Script enforces those parameters is not automatic (§12.7).

**15.8 Limits of RULES §5.**
- *Time:* a run that passes `limits.scorerMinutes` (60) stops with an `infrastructure` failure, because
  the scorer cannot tell a slow entry from a slow machine. Maintainer runs on the reference machine
  should read it as a candidate failure. The check runs between steps: a single step that blocks
  (one proof, one honest run) is not interrupted.
- *Threads:* worker threads and prover threads are capped as in 15.1. The honest runs are evaluated on
  one thread.
- *nice:* the command sets its own priority to 10 at the start. Threads and processes started after
  that inherit it.
- *Memory (16 GB):* not enforced. The main process peaked at 2.2 GB on the baseline.
- *Offline:* the scorer opens no network connection. Nothing blocks one outside the encoder sandbox.
- *Pinned Node:* the version is recorded, not checked.

**15.9 Open-system entries** are refused as `infrastructure` ("not built"): there are no fresh
statements for them (§11.6).

**15.10 Tests.** `score.test.ts` sends every gate fixture and ten sandbox fixtures through the scorer
and checks exit code, class and gate. The gate fixtures are built for two statements of their own, so
the scorer takes them through a test-only option (`testStatements`) that replaces the public set,
skips the fresh statements and can never write a score. The full run on the baseline is
`pnpm test:stark:full` (needs the prover, about 5 minutes).

## 16. The baseline entry (task 12), measured 2026-12-09

`stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5/`, written by
bch-zk-verifiers `stark/plonky3-batch/onchain/export-entry.mjs <bench checkout>` from the package's
`vk/Z128+cap=5.json` and `tree.json`. `--check` rebuilds it and compares every file.

**Same code as the verifier repo tested, apart from ROOT.** With the ROOT of S7 statement 0, the
exporter's inputs give R and both blobs with the SHA-256 of the earlier fixture (`bda21d7f…`,
`8473f3cb…`, `4f573d03…`). That fixture reproduced the recorded op-cost of `grade-a.json` exactly on the
three S7 statements (task 6). The T0 code was not run by the verifier repo's own suites.

**Exact op-cost test, restored (measurement review, 2026-12-09).** `src/stark/fixtures/layout-a-s7/`
holds the code `export-entry.mjs` writes for the ROOT of S7 statements 0, 1 and 2 (written with a
`tree.json` whose root is the statement's; SHA-256 equal to the earlier fixture for all nine items) and
the per-input figures of `grade-a.json`. `run.test.ts` copies the baseline entry, swaps in that code,
and runs the committed S7 vector: all 36 inputs equal `grade-a.json`'s "BCHN-adjusted" op-cost, hash
iterations, budget and unlocking length exactly, and the 12-input totals (64,105,734, 64,106,217,
64,103,869) match. The encoder, layout and plan are the baseline's. "BCHN-adjusted" is the unpatched
libauth figure plus the OP_DEFINE bodies (36,844 B per input); the node check (research/node-check,
Track 8) found the patched libauth equal to it on 672 inputs and BCHN accepting all 24 statements, but
BCHN reports no per-input op-cost, so agreement with the node itself is by acceptance only (task 15).

**Result: every gate passes.** `pnpm stark:score`, 6 threads, strict sandbox, under `nice`, machine shared.

| | |
|---|--:|
| score (largest run, public statement 3, output profile 3) | 100,340 B |
| run totals per output profile 0, 1, 2, 3 | 100,214 / 100,248 / 100,258 / 100,340 B |
| transaction per output profile | 98,690 / 98,724 / 98,734 / 98,770 B |
| funding outputs | 12 × 127 B, plus 46 B of token prefix in profile 3 |
| honest runs accepted | 40 of 40 (24 public, 16 fresh) |
| G-chain cases, all rejected | 1,750 |
| G-reject cases, all rejected | 49,258 (13,256 checked against the reference verifier first) |
| encoder refusals, same-bytes answers, accepted bit flips | 0 |
| worst input | 91.02 % of its op-cost budget (a QRY input of a fresh statement) |
| hash iterations, at most | 688 |
| all-zero pushes | 9 B in 6 of 40 runs (a PoW witness that is 0, §9) |
| calculator | λ 128, λ_IOP 128.06, strict digest 127.21, "powers batching, internally reviewed only" |
| whole command | about 280 s (16 fresh proofs 17 s, G-chain 10 s, G-reject 213 s) |
| `--fast` | 56 s; 984 + 6,482 cases, the 24 honest runs counted in each |

**What the open risks of HARNESS-CHANGES task 12 turned out to be.**
- *The bit-flip sweep:* 35,480 flips, none accepted, no push declared malleable.
- *The token-output profile:* the CTX code handles it. The failure was the missing funding rule (§14).
- *The 1,310 B margin:* it is 1,230 B on the largest output profile. Unlocking lengths are the same in
  all 40 runs, so the size does not depend on the proof. A statement with more than 1,344 B of outputs
  would not fit in one transaction. The benchmark has no such statement.
- *Op-cost* is the figure that moves with the proof: QRY inputs used 90.40 % to 91.02 % of their
  budget. Nothing bounds it. `ARGUMENT.md` of the entry says so (RULES §8 item 5 is not met).

**Not done.** The promotion run (100 statements with a block hash), the BCHN run (task 15), and any
review. The row is `unreviewed`.

**Found on the way.**
- HEAD's hash iterations grow by one or two with the output profile (CTX hashes a longer string).
- The fresh seed depends on `plan.json` as stored. Re-exporting the entry with other argument or claims
  text keeps the seed; changing a funding value changes it.

## 17. The `stark` section of `results.json` (task 13)

`src/stark/export.ts`, `pnpm stark:export [outfile] [--check]`. Status table: `STARK_REVIEW_STATUS` in
`src/harness/review-status.ts`. Reference rows: `stark/references.json`. Tests: `export.test.ts`.

**17.1 A separate command, not part of `pnpm benchmark:json` (choice).** HARNESS-CHANGES task 13 names
`export-json.ts`. On this machine the stored `inputHash` of the existing Groth16 rows does not match the
one computed now (probably the Node.js version), so `pnpm benchmark:json` would re-run every Groth16
row. That was not done, and no Groth16 row was touched. Instead:
- `pnpm stark:export` reads `results.json`, replaces or adds the one top-level key `stark` (the last
  key), and writes the file back. It runs no entry code, no prover and no Groth16 row.
- It refuses a file that does not round-trip through `JSON.stringify(x, null, 2)`, and before writing it
  checks that the file minus `stark` is byte for byte what it read minus `stark`.
- `pnpm benchmark:json` now carries an existing `stark` key forward unchanged. A file without the key is
  written exactly as before (`stark: undefined` is left out by `JSON.stringify`). This part was not run:
  running it would re-run the Groth16 rows (above). The test covers the serialization only.
- Measured on the committed `results.json`: after `pnpm stark:export`, the file minus `stark` equals
  the old file byte for byte (checked with Node and with Python's `json`).
- A no-op run keeps the old `generatedAt` of the section and leaves the file untouched.

**17.2 Which score.json is used.** Only `score.json` files (never `fail.json`) under
`stark/submission/<board>/<id>/`. Each must still describe what is on disk: the same rules version, the
same vector manifest (and the package must match its manifest), and the same fresh seed, recomputed
from `plan.json` and the code hashes (RULES §2.1). If one does not, the export fails with exit 1 and
names it. It never drops or keeps a stale row silently.
- *Gap:* the seed does not cover `encode.mjs`, `claims.json` or `ARGUMENT.md`. A change to those after
  scoring is not detected. A later `score.json` field with the SHA-256 of every entry file would close
  this; it needs a scorer change and a new scoring run.
- An entry directory with no `score.json` is printed as "not listed". Failed runs are not exported yet
  (RULES §9 says failed runs are public). STARK score history is not built either.

**17.3 Status (gap).** RULES §8 names the statuses but not where they live. They live in
`STARK_REVIEW_STATUS`, keyed `<board>/<id>`, next to the Groth16 table, so an entry can never set its own
status. Only `reviewed`, `unreviewed` and `withdrawn` are accepted. A scored entry that is not listed is
`unreviewed`. The baseline is listed as `unreviewed` with the §8 items it does not meet.

**17.4 Ranking and the record, as built.**
- Ranked: fixed-proof rows that are `unreviewed` or `reviewed`, and open-system rows that are
  `reviewed`. Not ranked, but listed: `withdrawn` rows and unreviewed open-system rows. Each unranked
  row carries the reason.
- Order (RULES §4): score, then fewer inputs, fewer transactions, lower worst-input op-cost %, earlier
  acceptance. *Gap:* "earlier acceptance" needs a date. It is the optional `accepted` field of the status
  table. Rows without it come after rows with it, then by id.
- The record of a board is the first ranked row with status `reviewed`, or null. A smaller unreviewed
  row does not take it (tested). Today the record is null: the only row is unreviewed.
- `ranked` of a board is false for the separate boards (`txv5`, floor 100). Their record is still
  computed the same way.
- Only boards with at least one scored entry are exported (RULES §1).

**17.5 Reference rows.** RULES §9: the four Track 5 test rows become unranked reference rows. They are
data in `stark/references.json`, copied from `research/pq-stark/REPORT.md` Track 5 §6 (totals, inputs,
transactions, bits, proof bytes) and `research/pq-stark/verifier/results/tables.md` (worst input). They
were measured by the Track 5 grader, not by `pnpm stark:score`: no T0, no fresh statements, no
funding-output bytes in the total, no scorer tamper sweep. The old M1 row (98,690 B) is not a reference
row: it is the baseline entry, whose score includes the funding outputs.

**17.6 What a row holds.** Every column of RULES §9 (board, bytes, transactions, inputs, worst-input
op-cost %, hash iterations, dead weight, malleable bytes, bits, regime, rests-on, strict digest, preprint
sensitivity, quantum figure, zero knowledge, status, set, vector manifest, rules version), plus honest
runs accepted, tamper cases and rejections (G-chain and G-reject, honest runs and skipped cases left
out), the number of partial-check transactions, the scorer's other versions, and the paths and SHA-256
of the score file. The section also carries a short scope list (RULES §10). Its review line is computed
from the rows, so it cannot claim a review that is not in the table.

## 18. Rules-and-gates review (2026-12-09)

An independent review of the scorer against RULES.md: who enforces each rule, which invalid fixture
shows it fires, the encoder sandbox, and ways to lower a score without a smaller verifier. A review of
the benchmark, not of any verifier's cryptography. Run: `pnpm test:stark` with the prover (189 tests,
0 skipped, before the changes below), the sandbox fixtures in both modes, probes of the strict sandbox
(below), `--fast` on the baseline, and the full score of the baseline again (§18.5).

**18.1 Machine-enforced rules: owner and fixture.** "Fixture" is an invalid entry or encoder that must
fail at that place; "unit" means only a unit test of the code exists.

| rule | owner | fixture |
|---|---|---|
| §1 closed category, board/set from registry | `types.ts` `parseBoard`, `resolveSet` | `entry.test.ts` (closed board) |
| §3 64 files, 8 MB, no symlinks, MIT, schema, one verdict, graph | `entry.ts` | `entry.test.ts` |
| §3 every locking wraps a declared code item | `entry.ts` (funding), `run.ts` `planSpec` (outputs) | unit |
| §3 only commitments and values differ between runs | `gates.ts` `outputShapeFindings` | unit |
| §3 P2SH32 or P2S ≤ 201 B, no P2SH20 | `gates.ts` `gateStandard` | `standard-p2sh20-locking`, `standard-p2s-over-201` |
| §2.1 zero knowledge required | `entry.ts` | `entry.test.ts` |
| §2.1 fresh set from code hashes | `statements.ts`, `fresh.ts` | `baked-ok` fails on fresh (`prover.test.ts`) |
| §4 score = largest run, funding outputs counted | `run.ts` `evaluateRun`, `score.ts` | full test against score.json |
| §5 score.json only on pass, fail.json class, threads, time | `score.ts` | `score.test.ts` |
| §6 G-accept | `gates.ts` `gateAccept` | `accept-false-script`; profile 3 without the token mark |
| §6 G-standard size, tx, fee, dust | `gateStandard` | `standard-*` (5 fixtures) |
| §6 G-standard push-only | `gateStandard` | unit |
| §6 G-opcost | `gateOpcost` | `opcost-over-budget`, `opcost-hash-iterations` |
| §6 G-chain drop, mix-transaction | `gates.ts` `chainCases`, `gateChain` | `chain-removable-input`, `chain-independent-second-tx` |
| §6 G-chain add, swap, mix-unlocking | same | unit (case generation) only |
| §6 G-reject encoder rule (refusal, same bytes) | `tamper.ts` | `reject-encoder-refuses`, `reject-encoder-ignores-field` |
| §6 G-reject malleable pushes | `tamper.ts` | `reject-undeclared-push`, `reject-declared-push` |
| §6 G-reject proof, statement, output cases judged by Script | `tamper.ts` `judge` | unit (`judge`); no fixture whose script accepts them |
| §6 reference verifier accepts a "tamper" | `tamper.ts` | unit (`reference-accepts`) |
| §7 G-security | `score.ts`, `calc.ts`, `stark_bits.py` | calculator unit tests; no scorer fixture |
| §8 status only from the maintainer, record only reviewed | `review-status.ts`, `export.ts` | `export.test.ts` |
| §8 any change returns the row to unreviewed | `export.ts` `effectiveStatus` (§18.4) | `export.test.ts` |
| sandbox: network, reads, child, worker, purity, limits | `sandbox.ts`, `sandbox-child.mjs` | `fixtures/sandbox/` (18 encoders) |

**No owner in code:** a PR touches only its own directory and at most 3 open PRs (CI, task 16); the
16 GB limit; the pinned Node version (recorded only); offline outside the sandbox; failed runs and
history public (not exported); the BCHN agreement (task 15); the block-hash salt of the promotion set;
the BCHKS25 column (§12.4); the PoW rules of RULES §7 (review only).

**18.2 Encoder sandbox.** Read and probed in strict mode with test encoders. Denied: every file read
outside `/entry` (`/proc/self/status`, `/usr/lib/os-release`, ESM `import` of a file under `/etc`),
every write (`/entry`, `/tmp`, `/dev/shm`), child processes, worker threads; the network namespace has
only a down loopback. Non-determinism (clock, `Math.random`, call order) is not denied but caught by the
purity check (fixtures `clock`, `random`, `counter`). Found and fixed:
- Entry code could replace `fs.writeSync` and so read the protocol nonce and drop its own violation
  lines (an attempt on the network then passed as a clean run; the namespace still blocked it). The
  child now binds `writeSync` and `JSON.stringify` before entry code loads, and violation payloads have
  no prototype. Fixture `socket-hidden`. *(Since §20.1 another thread writes the lines; the property is
  kept by other code, and "worker threads denied" above no longer holds at the permission level.)*
- The UTS namespace kept the machine's host name, which an encoder could put in an error message and
  so into a public `fail.json`. bubblewrap now sets `sandbox`. Fixture `hostname`.

*Residual risk for a maintainer who runs a stranger's entry in strict mode:* the kernel. bubblewrap runs
with no seccomp filter, so a kernel bug reachable from an unprivileged user namespace, or a V8 bug that
escapes Node's permission model and then the kernel, is the way out. Memory is polled, not capped by a
cgroup, so a fast allocation can overshoot for up to 100 ms on a shared machine. The encoder can still
read kernel release, total memory and uptime, and put up to 2,000 characters of text into `fail.json`.
Weak mode isolates nothing that matters (network, `process.kill` of the scorer) and must never run a
stranger's entry; the export now refuses a weak-mode score. Advice: run strangers' entries in a
disposable VM or CI runner.

**18.3 Ways to lower a score without a smaller verifier.**
- *Padding in the funding transaction:* closed. The harness builds it; only the plan's funding outputs
  exist, each counted in full (value, token prefix with commitment, locking ≤ 201 B or P2SH32), and each
  must be spent once (§1.4). Script cannot read anything else of that transaction.
- *Work in unbound transactions:* closed for bytes. Every plan transaction is counted, inputs come only
  from funding or earlier plan transactions, and G-chain mixing shows whether the verdict binds them.
- *Statement-specific code:* closed for proofs: one code set, ROOT a constant, fresh statements from
  the code hashes. Whether a script verifies rather than recognises statements is for review.
- *Proofs embedded in code:* closed by the fresh set (`baked-ok`). Residual: `plan.json` hashed as
  stored lets an entrant re-draw the 16 fresh statements at the cost of 16 proofs per draw (§11.2).
- *Proof-dependent cost with only cheap proofs in the public set:* open for unreviewed rows. The score is
  the largest of 40 samples and op-cost has no bound; re-drawing fresh statements helps. Closed for
  `reviewed` by RULES §8 item 5 and the promotion set. `sizeConstant` is exported but not shown as a
  warning.
- *statementTokens:* the token prefix is counted; the mark carries only the statement's token. Found and
  fixed: output tampers left the honest token on the marked coin, so comparing tokens could stand in for
  binding them (§14).
- *Removing checks:* open, and the reason this review does not pass the board. RULES §6 says the gates do
  not show soundness, and a hill-climbing agent will find that removing a check passes every gate. The
  record is safe (reviewed only), but unreviewed fixed-proof rows are ranked, the site's hero shows the
  smallest ranked row as "Smallest entry", and a declined review (no owner table) has no status that
  takes a row out of the ranking. Proposed rules change: rank only reviewed rows; list unreviewed rows
  as "candidates" without a rank and outside the hero; add a `declined` status (unranked, reason shown).
- *A score.json written by the entrant:* the export checks consistency, not origin. Only a maintainer
  run may produce a listed score; task 16 should refuse a PR that adds `score.json` or `fail.json`.

**18.4 Changes made in this review.** (1) sandbox fixes of §18.2; (2) output tampers move the
statement's token (§14); (3) `score.json` gains `entrySha256`, the SHA-256 of every entry file except
`score.json` and `fail.json`, and the export refuses a row whose files changed after scoring (closes the
gap of §17.2), a score from the weak sandbox, and a score from a dirty or unknown harness commit; (4) a
`reviewed` status must pin `entrySha256`, and a row whose files changed is exported as `unreviewed` with
the reason (RULES §8). Before, a status was keyed by board and id only and survived a code change.

Measured after the changes: the full score of the baseline (`pnpm stark:score`, 6 threads, strict
sandbox, under `nice`, 448 s) gives a `score.json` byte-identical to the committed one apart from the new
`entrySha256` and the harness commit: 100,340 B, 40 of 40 honest runs, every chain and reject case
rejected. So the token change of §14 changed no outcome of the baseline. `pnpm test:stark` with the
prover: 198 tests, 198 pass. `results.json` was exported again (the row's score hash, commit and pin).

**18.5 Judgement of §1 to §17.** Accepted as they stand, except: §2.5 (changed, §18.2); §11.3 and §17.2
(changed: the files are pinned); §14 (changed: tokens move); §17.3 (changed: pin); §17.4 (change
proposed: rank reviewed rows only, see §18.3); §11.2 (change proposed: hash a canonical `plan.json`;
this narrows re-drawing but a code byte still re-draws, so the promotion set stays the real answer);
§9 dead weight (proposed: name the column "all-zero pushes"); §12.4 (BCHKS25 named in RULES §7 but not
computed: implement it or drop it from the rules). The funding transaction (§3.2) does not check dust
on funding outputs; it changes no byte of the score.

## 19. Fix phase after the two reviews, and declared parameter sets (2026-12-09)

Two reviews of the scorer (a measurement review, §15.5 and §16; the rules-and-gates review, §18) and one
rules change of the maintainer: **parameter sets are automatic in the fixed-proof tier** (RULES §2.3).

**19.1 Declared sets, as built.**
- `benchmark.json` `declaredSets.families.Z128`: the keys an entry may set (`cap`, `lb`, `lf`, `arity`,
  `q`, `qpow`, `cpow`, `bpow`), each with the prover's field, its default and its range. Zero knowledge,
  random codewords, salt, OOD and lookup PoW are not keys, so they stay at Z128's values.
- Ranges (gap: the rules name the kinds of parameter, not their bounds). PoW 0 to 28 per site (the cap
  of RULES §7). Rate 2^-8 to 2^-12: 2^-12 needs about 9 GB per proof, 2^-13 would pass the 16 GB prover
  ceiling. Cap 0 to 8. Fold arity 2^1 to 2^4 and final polynomial 2^3 to 2^9: the shapes the exp-params
  sweep ran the layout-a′ generator family on. Queries 1 to 64. The calculator decides the rest: it
  refuses a vk whose shape is not the one its model gives.
- One name per set (`types.ts` `parseDeclaredSet`): `Z128+cap=<c>`, then the keys that differ from the
  default, in the fixed order. Another spelling is a `candidate` failure at the entry and the message
  gives the canonical name. A registered name is also canonical; the registry entry wins.
- `declared.ts` `ensureDeclaredSet`, called by the scorer before anything else: copies `tree.json` and
  `other-tree.json` from the package, runs the prover's `vk`, checks that the vk's parameters are the
  ones the name asks for, runs the calculator, and only then proves the 24 public statements and the
  other-tree statement (each accepted by the reference verifier). Written to a temporary directory and
  renamed, with a `MANIFEST.sha256`, under `<cache>/sets/<prover source hash, 16 hex>/<set>/`.
- A refusal, a failure, a figure below the floor or a missing round term is a `candidate` failure at
  G-security, raised before any proof is made (tested: `Z128+cap=5+q=20`, one `vk` call, nothing kept).
- `loadPublicSet` reads a declared set from that directory with the same checks as the package, and
  requires its trees to be the package's. The "proof for another set" tamper uses vector 0 of the first
  registered set.
- `score.json` gains `setKind` (`registered` or `declared`); `versions.vectorManifest` is the hash of
  the declared directory's manifest. The export checks it against the cache of the machine that
  exports, and refuses the row (stale, with the command to make the files) when the cache does not have
  it.
- `pnpm stark:vectors --declared <set> [--check]` makes the files, or makes them again in a scratch
  directory and compares.
- `--fast` needs the prover once for a declared set that is not cached.

**19.2 Every round term shown.** `calc.ts` now returns, and `score.json` and the exported row carry, the
bits and theorem of every round, the decoding regime, m, the PoW bits per site and the FRI parameters.
G-security fails when a round has no figure or no theorem (`missingRoundTerms`). The export treats a
`score.json` without round terms as stale (written by an older scorer).

**19.3 Findings fixed.**
- *Owner but no fixture* (§18.1): fixtures now fail at G-chain for add-input, swap-inputs,
  mix-unlocking and the output-shape rule; at G-standard for push-only and for a dust funding output;
  at G-reject for three cases judged by Script (verdict outputs unchecked, NF unchecked, the proof
  checked only up to `input.random.siblings`); and at G-security through the scorer (a declared set
  below the floor). The G-reject fixtures are toy scripts with honest encoders, not verifiers; the
  tampers are the generator's ordinary blind edits. Still without a fixture: the token-carrier move
  (unit test only; a fixture needs profile-3 vectors in `fixtures/layout-a`) and the
  "proof-A-statement-B" and other-tree/other-set cases judged by Script.
- *Push-only belonged to G-accept.* Every VM, the limit-free one too, refuses a non-push unlocking, so a
  push-only fixture failed at G-accept although the file head says G-standard owns the rule. A rejection
  on an input that G-standard found not push-only is now G-standard's alone (unit test changed).
- *Funding outputs were not checked for dust* (§18.5): G-standard checks them.
- *A declined review had no status* (§18.3): `declined` (STARK rows only): listed with the reason,
  never ranked.
- *The site hero showed the smallest unreviewed row as "Smallest entry"* (§18.3): it now shows the
  record (reviewed only, "None yet" today) and, separately, the smallest candidate labelled "not checked
  for soundness". Rows carry warnings: not reviewed; size depends on the proof; declared set.
- *"Dead weight"* is labelled "all-zero pushes" on the site and in RULES (the `score.json` field keeps
  its name).
- *The git-history test of `export.test.ts`* is skipped outside a git checkout that has `cd511b2`.
- *Rules no machine checks* are marked *(review)* in RULES.md: one directory per PR, no `score.json` or
  `fail.json` in a PR, 3 open PRs, 16 GB, offline outside the sandbox, the Node version, strangers'
  entries in a disposable VM, the PoW argument, an encoder that deceives the tampers, the BCHN run, the
  promotion block hash, failed runs and history. BCHKS25: RULES now says it is not computed.

**19.4 Findings not changed, and why.**
- *Rank of unreviewed rows* (§18.3): a rules decision for the maintainer. Ranking, record and hero are
  now separate: the record and the headline need `reviewed`; unreviewed fixed-proof rows keep a
  candidate rank, labelled. RULES §8 and §11 list the decision as open.
- *Canonical `plan.json` hashing* (§11.2, §18.5): not done. A funding value (one sat of fee) or an
  equivalent opcode re-draws the fresh statements at no cost in bytes, so a canonical plan would only
  move the knob. RULES §2.1 now says that picking among draws is possible and that the promotion set,
  with a block hash the entrant cannot know, is the answer.
- *Proof-dependent op-cost, no bound* (§16): a property of the entry, not of the scorer. RULES §8 item 5
  is the requirement; the row warns when sizes differ between runs.
- *BCHN agreement* (task 15) and *CI* (task 16): not this phase.
- *Sandbox residuals* (§18.2): no seccomp filter, memory polled, kernel release readable, error text in
  `fail.json`. Not fixable cheaply; RULES §5 says strangers' entries run in a disposable VM.

**19.5 Measured after the changes** (6 threads, strict sandbox, under `nice`, machine shared).
- Full score of the baseline at harness commit `0059148`: 100,340 B (public/03), 40 of 40 honest runs,
  1,750 G-chain and 49,258 G-reject tampers (honest runs not counted), all rejected; worst input
  91.02 %; 272 s. `score.json` differs from the previous one only in `setKind`, the new calculator
  fields and `versions.harnessCommit`. `results.json` exported again.
- `pnpm test:stark` with the prover: 220 of 220 pass. `pnpm test:stark:full`: 1 of 1. Groth16 suites
  (scenario-contract, entry, define-cost): 23 of 23. `tsc` passes.
- Declared set `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` (B28 of `wip/exp-params`):
  `pnpm stark:vectors --declared` made its vk and 25 proofs in 334 s (6 threads, about 9 GB per proof,
  one prover job at a time). Calculator: λ_IOP 128.52 (query binding), λ 128; rounds ali 171.94,
  deep 149.17, batch 133.83, fold1 128.56, query 128.52; PoW query/commit/batch 23/13/28. The same
  figures as exp-params RESULTS.md. Public proofs 65,408 to 68,608 B. No entry for this set is scored:
  none has been exported for tree T0. *(Since §20.2 one is: `b28-p1-1tx-cap5`.)*

## 20. Integration: the sandbox worker, the candidate entry as a declared set (2026-12-09)

Branch `wip/stark-integrated` = `wip/stark-harness` (`095875e`) + the sandbox change of
`wip/stark-sandbox-oom` (`ccb39e6`) + the entry of `wip/stark-candidate` (`af43c00`). Nothing here
reviews a verifier.

**20.1 Sandbox.** `ccb39e6` applies without a conflict: `wip/stark-harness` did not touch `sandbox.ts`
or `sandbox-child.mjs` after `f02b8ad`, the commit `ccb39e6` was made on. The hardening that §18.2
describes (bound `writeSync`, the host name) is from `039955a`, before that commit, so `ccb39e6` was
already written on top of it. Both versions were read in full. What changes against the text of §18.2,
and what was added here:

- *Who writes a protocol line.* §18.2: the child binds `fs.writeSync` and `JSON.stringify` before
  entry code loads. Now the main thread of the child writes every line and runs no entry code; entry
  code has its own copies of the built-in modules and cannot replace the main thread's. The nonce stays
  in the main thread. What entry code can reach is the worker's port, so `postMessage` is bound before
  entry code loads. Fixture `socket-hidden-port` replaces `postMessage` on the port and on
  `MessagePort.prototype`; it must fail with the network violation, and it does. Checked once against
  a child without the bind: there the fixture hides its attempt and the test fails, so the test tests
  the bind.
- *Worker threads.* §18.2 lists them as denied. That was Node's permission model. It now has to allow
  them (`--allow-worker`), so only the guard stops entry code from starting one (§2.3). There was no
  fixture for it; `worker` is one (a caught `new Worker` fails the run as `candidate`). A barrier was
  given up here for the heap limit without a crash. What entry code could gain by undoing the guard:
  more CPU threads, inside the same permissions, namespaces, time limits and resident-memory limit.
- *A second writer on descriptor 1 (new with the worker).* Entry code can call `fs.writeSync(1, …)`
  from its thread while the main thread writes: Node's permission model does not check a write to an
  open descriptor (measured). Entry code has no nonce, so it cannot write a protocol line. But the
  kernel may place its bytes inside a long line of the main thread, and a violation line cut before
  its mark would be read as noise. A violation line is now at most 4,096 bytes (`what` 100 and
  `detail` 500 characters, 6 bytes each at most in JSON), which the kernel writes in one piece: PIPE_BUF for a pipe;
  the child's stdout is a Unix stream socket here, where a write of that size is one buffer. Fixture
  `violation-long`. This is a change made by reading the code. No interleaved write was built or
  looked for, so there is no measurement that the old line could be cut.
  Result and error lines can be long. Bytes of the entry inside one change the entry's own answer or
  make the line unreadable, and then the run fails.
- *Kept, read again:* the namespaces and the read-only root of `bwrapArgs` (the only change to the
  command is `prlimit --core=1:1` in front of Node), the host name `sandbox`, the empty environment,
  no file read outside `/entry`, no write, no child process, the purity check, the time and output
  limits, the resident-memory poll, violation payloads without a prototype, one `loaded` and one
  answer per request in order.
- *Core dumps.* `coredumpctl list` had 138 entries before the first test run in this worktree and 138
  after the last one (§20.4): the `heap` fixture no longer leaves two per run.

**20.2 The candidate entry.** `stark/submission/private-spend.fixed-proof.bch-2026.128/b28-p1-1tx-cap5`
is the directory of `wip/stark-candidate` (`af43c00`), without its `score.json`. Its `plan.json` already
named the set by what is now the canonical declared name, so no file of the entry changed and the plan
format did not change either. Not brought over: the set's line in `benchmark.json` `sets` and
`setFamilies`, its vk and 25 vectors in the statement package, 26 manifest lines, the edits of
`types.test.ts` and `statements.test.ts`, and that branch's §17. The scorer makes the vk and the
vectors (§19.1).
- *The files are the exporter's.* bch-zk-verifiers `layout-x/export-entry-x.mjs` at `5f5e9ff` with
  `--check` gives "16 files identical", against the `wip/stark-candidate` checkout and against a scratch
  view that holds this checkout's `tree.json` and the vk the scorer generated here.
- *Gap in the exporter (not changed, it is in the other repository).* It takes the set from
  `benchmark.json` `sets` and the vk from the statement package, so it cannot run against this branch
  as it is. `SOURCE.json` of the entry names `stark/statements/private-spend/vk/<set>.json`, a file
  this branch does not have; the hash it gives (`f1e67129…`) is the hash of the generated vk in the
  cache. The exporter should take a vk path.
- *Three generations of the set agree.* The declared directory made here is byte-identical to the one
  in the `wip/stark-harness` checkout's cache, and its 25 vectors and vk to the hand-registered files
  of `wip/stark-candidate`.
- *The score is the same.* `score.json` differs from the one of `af43c00` only in what the newer scorer
  adds (`setKind: declared`, `entrySha256`, the round terms and parameters of the calculator), in
  `versions.vectorManifest` (now the manifest of the declared directory) and in the harness commit.
- *Status.* The row is `unreviewed`, with no line in `STARK_REVIEW_STATUS` (only the maintainer edits
  it). It is first in the board's order and is not the record: the board has none.
  `export.test.ts` checks that on the real files, and that with the baseline marked reviewed the
  record is the baseline at 100,340 B although the candidate is smaller.

**20.3 A committed row of a declared set needs the set in the cache.** `pnpm stark:export` checks
`versions.vectorManifest` against the cache of the machine that exports (§19.1). With `score.json` of a
declared-set entry in the repository, a checkout without that cache directory cannot export: the
command stops with exit 1, names the row and the command that makes the files
(`pnpm stark:vectors --declared '<set>'`: the prover, about 5 minutes and 9 GB for this set). Its first
line says "run pnpm stark:score again", which is not what is needed in this case. `export.test.ts`
skips the candidate's test with that reason and passes otherwise (run with an empty `STARK_CACHE`:
10 pass, 1 skipped). Not changed: a machine that builds the site from `results.json` does not export,
and the alternative (a committed manifest of the declared set) is a rules question.

**20.4 Measured** (harness commit `51c31a7`, 6 threads, strict sandbox, under `nice`, machine shared;
the tests and documents committed after it do not touch the scorer).

| | candidate `b28-p1-1tx-cap5` | baseline `layout-a-1tx-cap5` |
|---|--:|--:|
| score (public statement 3, output profile 3) | 83,932 B | 100,340 B |
| transaction per output profile 0, 1, 2, 3 | 82,536 / 82,570 / 82,580 / 82,616 B | 98,690 / 98,724 / 98,734 / 98,770 B |
| funding outputs | 1,270 B (1,316 with the token) | 1,524 B (1,570) |
| transactions, inputs | 1, 10 | 1, 12 |
| largest unlocking | 9,474 B | 9,322 B |
| honest runs accepted | 40 of 40 | 40 of 40 |
| tampers rejected (G-chain + G-reject) | 1,464 + 41,848, all | 1,750 + 49,258, all |
| of them checked by the reference verifier first | 11,704 | 13,256 |
| worst input | 90.58 % of its op-cost budget (CODE 2) | 91.02 % |
| hash iterations, at most | 656 | 688 |
| all-zero pushes, malleable bytes | 0, 0 | 9, 0 |
| calculator | λ 128, λ_IOP 128.52 (query round) | λ 128, λ_IOP 128.06 (fold1) |
| whole command | 655 s: the declared set 256 s, 16 fresh proofs 176 s, G-chain and G-reject 190 s | 292 s: 16 fresh proofs 18 s, G-chain and G-reject 235 s |

- The baseline's `score.json` differs from the committed one in `versions.harnessCommit` only.
- `pnpm typecheck` passes. `pnpm test:stark` with the prover: 227 of 227 pass, none skipped (220 before: six more
  sandbox tests, three fixtures in two modes, and one export test; two export tests changed to find
  the baseline row by its id). `pnpm stark:export --check`: exit 0,
  two rows, record none. `results.json` exported again (only the `stark` key changes).
- `pnpm test:stark:full` was not run: it scores the baseline and compares with the committed file,
  which the scoring run above did.

## 21. Independent review before the merge (2026-12-09)

A second review of the scorer on `wip/stark-integrated`, by a reviewer that took no earlier report on
trust: RULES, this file, AGENTS and all of `src/stark` were read; the figures below were measured
again. Nothing here reviews a verifier's cryptography, and no accepting input was built or looked for:
every case is a blind edit of a valid run, and the only question asked is whether it is rejected.

**21.1 What each rejection family depends on.** The checks are those of the baseline's owner table
(bch-zk-verifiers `stark/plonky3-batch/SOUNDNESS-T8.md` §7, layout a′). "Depends": would the family's
cases still be rejected if the script lacked this check and nothing else? Reasoned from the families
and the owner table; no changed verifier was built.
- **yes**: only this check (or a consensus rule) rejects the cases.
- **joint**: this check or one other check on the same value rejects them. Removing one passes the
  gates; removing both does not.
- **masked**: the tampered value is hashed into the transcript, so every later challenge changes and
  the Merkle paths no longer fit. The cases are rejected with or without this check.
- **none**: no blind edit of a valid run reaches the check.

| check (owner table) | owner in layout a′ | tamper family | depends |
|---|---|---|---|
| V: shape constants, DAG, constraint ranges are the reviewed ones | code blobs, SHA-256 checked by R | `tx:push-bit-flip`, `tx:push-length` on the blob pushes | partly: a changed blob that breaks the code is rejected anyway; one bit of every 7th byte is tried |
| V: FRI schedule, queries, PoW bit counts, cap height | constants of the blobs, in the domain separators | `statement:other-set` | masked (the separators are in the transcript) |
| V: ROOT | transcript constant | `statement:other-tree` | yes (as a transcript constant); none for its use in the DAG |
| V: the transaction's inputs: count, every locking = R, role by position | last blob | `chain:drop-input`, `add-input`, `swap-inputs`, `swap-unlockings`, **`foreign-coin`** | yes. Before this review no case replaced a coin: "every locking = R" had no case |
| S: NF size | HEAD | **`tx:push-length`** | yes |
| S: NF lanes < p | HEAD | **`statement:nf-out-of-range`** | masked (the bytes are observed) |
| S: NF bound to the proof | transcript | `statement:nf-changed`, `proof-A-statement-B`, **`tx:push-swap`** (NF and CTXW) | yes |
| S: CTX recomputed from the outputs | HEAD `ctxCode` | `tx:verdict-outputs` | yes: nothing else changes in these cases |
| P: sizes of caps, opened values, PoW witnesses, FRI cap, final polynomial | HEAD, FIN | **`tx:push-length`** | yes. Before: no case changed a length |
| P: caps and FRI caps observed, and used as Merkle roots | transcript, QRY | `proof:root.*`, `proof:fri.roots`, bit flips | joint |
| P: opened values used by the constraint check at ζ | CODE_j, HEAD | `proof:ood[]`, `proof:random_values` | **masked** |
| P: PoW witnesses checked against the bit counts | HEAD `powCheck` | `proof:pow.*`, `tx:push-swap` of two witnesses | **masked** (probe below) |
| P: final polynomial evaluated and compared with the folded value | FIN, QRY | `proof:final_poly` | **masked** |
| C: challenge samples < p; Z_H(ζ) ≠ 0, ζ^n ≠ −1 | HEAD | | none |
| C: query indices, α′ powers, A sums, DEEP constants (TBL) | FIN recomputes TBL, QRY reads it | bit flips and `tx:push-length` on TBL | joint (FIN's comparison, or what QRY does with a wrong value) |
| Q: blob length | QRY | **`tx:push-length`** | yes |
| Q: rows of every matrix: authenticated, and used in the DEEP sums | QRY | `proof:input.*.rows`, non-canonical lanes, bit flips, **`tx:push-swap`** of two queries' blobs | joint (the Merkle path, or the DEEP and fold arithmetic) |
| Q: salts | QRY | `proof:*.salts` | yes (only the Merkle path sees them) |
| Q: FRI sibling values | QRY | `proof:fri[].values` | joint (the FRI Merkle path, or the fold comparison) |
| Q: inverse hints | QRY | bit flips in the blobs | joint (the inverse check, or the fold comparison after it); none for hint < p |
| Q: full paths: length, levels, cap entry at the index, nothing left | QRY | `proof:*.siblings`, bit flips, **`tx:push-length`**, **`tx:push-swap`** of two queries' paths | yes |
| Q: stack shape (DEPTH) | every role | **`tx:stack-depth`** | joint with the consensus rule that one item is left |
| L: partial sums ACC_j | CODE_j compares, HEAD sums | bit flips, **`tx:push-swap`** of ACC_1 and ACC_2, `chain:mix-unlocking` | joint, but only inside the constraint check: a script without that check has no ACC push |
| L: HEAD's pushes read by the other inputs | parsers with exact headers | `chain:mix-unlocking`, `tx:push-length` | yes |

Families in bold are new (21.2). What follows from the table:
- **No case depends on the constraint check at ζ, on a PoW check, or on the final-polynomial
  comparison.** And the fold and DEEP arithmetic of a query is only "joint" with the Merkle paths. So a
  script that keeps the transcript, the Merkle paths, CTX and the pin of its inputs, and drops all of
  the algebra, rejects every case of every family. For the baseline that script would have no CODE
  inputs: about 81.4 kB instead of 100,340 B (*estimate*: 18,638 B of unlocking, two outpoints and two
  coins less; not built). It would be the smallest candidate on the board and it verifies nothing.
- **The encoder is the larger hole, and no rejection family can close it.** RULES §6 names "an encoder
  written to deceive" in one sentence. Concretely, by reasoning through each gate (nothing was built):
  an entry whose encoder checks the proof itself, and whose script checks the input count, the outputs
  against a pushed hash, and one value the encoder sets only for a proof it accepted. Every proof-level
  and statement-level tamper goes through the encoder and comes back with the other value; every
  transaction-level tamper hits a checked push; fresh statements are honest proofs. The encoder rule
  only asks that a tampered encoding differ from the honest one. Such an entry is a few hundred bytes.
  Variants that push the whole proof and bind it with a tag over a script constant pass any rule of
  the kind "every proof byte must reach Script". So: the gates can keep an honest entrant from
  dropping a check by accident (with the vectors of 21.2); they cannot keep a non-verifier off the
  candidate list. Only review can, and `declined` is the status for it.
- These stay review items, because no blind edit of a valid proof can reach them: the constraint
  check and the quotient recomposition; the three PoW checks and their bit counts; the final-polynomial
  evaluation; fold and DEEP arithmetic (when the paths stay); NF lane < p, challenge sample < p,
  hint < p; ζ outside the trace domain; the arithmetic on lanes that are not reduced
  (SOUNDNESS-T8 §9.1); that the DAG in the blobs is the AIR of M1.
- With an encoder that does not look at validity, the encoder rule and the bit flips do hold one thing
  that matters: a proof byte that the encoder drops, or that Script never looks at, is found, or is
  listed as malleable in a public column. An honest entrant cannot drop the Merkle paths by accident.

**21.2 Rejection families added, and one that cannot be.**
- `tx:push-length`: every pushed item one byte shorter and one byte longer. Counted per push like a bit
  flip: accepted on a push that `claims.json` lists as malleable it is counted there, on another push it
  fails the gate. `MalleablePush` gains `acceptedLengths` and `triedLengths`.
- `tx:stack-depth`: one empty item under each input's stack.
- `tx:push-swap`: two pushed items of the same length and different bytes change places, inside one
  input (each item with the next of its length) and between two inputs at the same instruction index
  (every pair of inputs in the two full runs, neighbours in the others). A bit flip gives a value that
  is valid nowhere; this gives a value that is valid in another place. Accepted, it fails the gate
  unless both pushes are listed as malleable.
- `statement:nf-out-of-range`: an NF lane of 2^64 − 1, checked against the reference verifier first. An
  encoder may refuse it (it is not a statement of the format); both entries encode it.
- `chain:foreign-coin` (G-chain): one input spends a coin of the harness with the same value, token and
  unlocking and a locking that accepts every push-only unlocking (`tamper.ts` `ANY_UNLOCKING`). Only for
  a transaction with two or more inputs. If the harness coin itself does not accept, the run stops as
  `infrastructure`. *Stricter than the text of RULES §6,* which named drop, add and swap; RULES now
  names it.
- Fixtures that fail on the new cases only: `chain-foreign-coin-accepted`,
  `reject-push-length-unchecked`, `reject-pushes-can-be-swapped`. Toy scripts, as the others.
- Measured on the baseline: 1,850 G-chain and 58,230 G-reject cases, all rejected (before: 1,750 and
  49,258). Of the new ones: 100 foreign coins, 4,960 lengths, 480 depths, 3,372 swaps, 160 NF lanes.
  The run takes about 20 s longer. The candidate: 21.5.
- **Not possible: a case for the PoW checks.** Tried: a valid proof of the same statement under the
  set with one PoW bit less at one site, which has the same layout. Measured with the reference
  verifier only, under the entry's verifying key: for the batch site it fails at "batch PoW"; for the
  query site it already fails at "commit PoW", the first PoW after the FRI separator. The domain
  separators hold the PoW bit counts (`Fixed(<bits>)`, reference `pcsSeparator`, `friSeparator`), so
  the transcript of such a proof is another transcript and a script without any PoW check rejects it
  as well. SOUNDNESS-T8 §4 lists the FRI schedule as "not in the transcript"; for the PoW bit counts,
  the query count and the final length that is not so at this pin. The family was not built.
- **What would close the gap of 21.1** (not done; a decision for the maintainer). Vectors from the
  pinned prover that one check alone rejects: a witness that does not satisfy the relation (rejected
  by the constraint check only), a PoW witness that is not ground (by that PoW check only), a final
  polynomial that is not the fold (by the comparison only). Every STARK library has the first kind as
  a test. It needs a prover change in bch-zk-verifiers and new vectors, and it sits next to the rule
  "no accepting inputs": such a vector is accepted by exactly the scripts that lack the check.

**21.3 Sandbox, after the worker-thread change.** Each property again from the code, with the fixture
that shows it. 53 sandbox tests pass (23 in each mode and 7 that belong to one mode).

| property | what holds it | fixture or measurement |
|---|---|---|
| no network | network namespace (strict). Weak mode: guards only | `socket*`; the test with plain Node inside the same bubblewrap |
| no child process | Node permission model; pid namespace behind it | `spawn`, `violation-long` |
| no read outside the entry | Node permission model. Behind it the root holds only Node, `/usr`, the library directories and `/entry`; no `/proc`, no home directory | `read-outside`, `read-outside-at-load` |
| no write | Node permission model; behind it every mount is read-only | a test with plain Node inside the same bubblewrap (new) |
| nonce hidden from entry code | only the main thread reads standard input; the worker's data has no nonce | read from the code; `socket-hidden`, `socket-hidden-port` |
| no forged protocol line | no nonce; a forged port message can only be the entry's own answer, once per request and in order | **`forged-line`** (new): lines with a guessed nonce on descriptor 1 are noise |
| heap bounded without an abort | `resourceLimits` of the worker thread | `heap`; no core dump in any test run |
| memory outside the heap bounded | the 100 ms poll, and now a kernel limit | `rss`; measured below |
| time | 20 s to load, 20 s per call, 60 minutes for the run | `loop` |
| output | 64 MB per line, and now per process | **`big-output`** (new) |
| determinism | three encodings of every honest request, two processes | `counter`, `random`, `clock` |

Changed here:
- *A kernel limit on writable memory.* `prlimit --data` (RLIMIT_DATA) = the poll's limit + 2,048 MB,
  next to `--core=1:1`. The poll alone lets a fast allocation overshoot: one thread filling 256 MB
  buffers reached 2,641 MB against 2,560 MB before it was killed; four threads of the libuv pool
  2,609 MB. Neither is large, but nothing bounded it. With the limit an allocation fails whatever its
  speed. The margin is 2,048 MB because the process has about 1.2 GB of such mappings before entry
  code allocates (with 1,024 MB the limit came before the poll, at 2,379 MB resident). Linux with
  `prlimit` only.
- *No user namespace inside the sandbox* (`bwrap --unshare-user --disable-userns`, tried once per
  process; an older bubblewrap runs without it). Measured: without the flag `unshare -U` works inside
  the sandbox, with it it fails. With no seccomp filter this is the cheapest cut of the kernel surface
  that code which got past the JavaScript engine could reach.
- *Nothing in the sandbox is writable.* bubblewrap's root and its `/dev` are memory file systems and
  were writable: measured with plain Node inside the same bubblewrap, `/x`, `/dev/x` and `/dev/shm/x`
  could be written. Only Node's permission model stood in front of that, and memory written there is
  counted by neither the poll nor the kernel limit. Both are now remounted read-only.
- *All output of one process* is limited to 64 MB + 2 MB per request. Before, only one line was, and
  80 answers of 60 MB each would have been held by the scorer.
- *The scorer takes protocol lines in order only:* `loaded` once, then one answer per request. The
  child's main thread already sends nothing else. Before, any `result` line restarted the clock of a
  call, so the time limit rested on the nonce staying secret. It is not known to leak; the worker
  thread shares a process with the thread that holds it, and Node hands out uninitialised memory
  (`Buffer.allocUnsafe`), which was not examined further.
- **The limit-free VM had no limit at all, outside the sandbox.** The entry's scripts are evaluated
  inside the scorer on tampered inputs. A script whose loop count or item size comes from a pushed
  value could run without end, or double a stack item until memory is gone: measured on a coin of the
  harness, a 64 MB item in 79 ms with nothing to stop the next doubling. `run.ts` `freeVm` now has
  limits of 100 times the regime's (op-cost 80,000 per byte, 50 hash iterations per byte, items of
  1,000,000 B, stack depth 100,000). Before, it also kept the consensus hash limit unlifted, so a
  tamper could be "rejected" by a limit, which RULES §6 says does not count. Now an evaluation that
  reaches any of these limits is `stopped`: a finding at G-reject or G-chain, not a rejection. Fixture
  `reject-only-a-limit-stops-it`. No case of either entry is stopped.

*Residual risk for a maintainer who scores a stranger's entry.* (1) The JavaScript engine is the only
barrier in front of the kernel: there is no seccomp filter, and Node's documentation says its
permission model is not a boundary against hostile code. bubblewrap then leaves the entry's code a
read-only view of `/usr` and no network, but every system call. (2) The scorer itself is not confined:
it parses the encoder's answers and runs the entry's scripts in libauth with up to 8 threads and no
memory limit of its own (RULES §5's 16 GB is not enforced); the VM limit above bounds one evaluation,
not the run. (3) An entry can use the full 60 minutes and all 8 threads. (4) The encoder can read the
kernel release, total memory and uptime, and put 2,000 characters into a public `fail.json`.
**Advice: yes, PR triage belongs in a disposable VM or a CI runner without secrets,** with the strict
sandbox inside it. The sandbox is a second barrier, not the first.

**21.4 Declared sets.** Can a declared set reach the board with a figure the argument does not cover?
- *The calculator is the research calculator on the whole range.* `stark/calc/crosscheck.py` on the vk
  of eleven sets made by the pinned prover: no difference in any round for m = 3 … 24.

| set | λ_IOP | binding | fold schedule |
|---|--:|---|---|
| `Z128+cap=5` (baseline) | 128.06 | fold1 | [3] |
| `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` (candidate) | 128.52 | query | [3] |
| `Z128+cap=0+lb=8+q=30+qpow=28+cpow=28+bpow=28` | 144.70 | batch | [3] |
| `Z128+cap=8+lb=12+lf=3+arity=1+q=18+qpow=28+cpow=28+bpow=28` | 133.52 | query | eight folds of 2 |
| `Z128+cap=3+lb=10+lf=9+arity=4+q=22+qpow=28+cpow=28+bpow=28` | 136.08 | query | [2], below the maximum arity |
| `Z128+cap=0+lb=11+lf=6+q=19+qpow=28+cpow=20+bpow=28` | 131.02 | query | [3, 2] |
| `Z128+cap=0+lf=9+arity=2+cpow=6` | 129.23 | query | [2] |
| `Z128+cap=0+lf=4+arity=4+cpow=6` | 129.61 | query | [4, 3] |
| `Z128+cap=0+lf=5+arity=2` | 127.92 | query | below the floor: G-security |
| `Z128+cap=0+lb=12+lf=3+arity=4+q=64+qpow=0+cpow=0+bpow=0` | 110.39 | batch | below the floor |
| `Z128+cap=0+q=1` | 28.47 | query | below the floor |

- *Nothing else can be declared.* A name with `zk`, `rc`, `salt`, `oodpow` or `lpow` (keys the prover
  knows), a value outside its range, another family, or a spelling that is not canonical is refused at
  the entry (tried: 12 names). The digest is 32 B in the prover and the calculator refuses less; the
  PoW cap of 28 is in the key ranges and again in the calculator; `checkDeclaredParams` requires a
  zero-knowledge vk and the calculator checks the hiding budget, the random codewords and the salt.
- *Finding: the range of fold shapes was described wrongly.* RULES §2.3 and `benchmark.json` said the
  range is what the layout-a′ generator was run on. The exp-params record shows runs of one shape (one
  arity-8 fold, final 2^8, at three rates) and one arity-16 run whose valid proofs did not fit the
  op-cost budget; the other shapes are rows of its calculator table. Both texts now say so. The figure
  itself is covered: SOUNDNESS-T8 §5 Lemma 4 is stated for any arity, and the schedule always ends at
  the final height. The calculator reports `fullArity: false` for three sets above and does not refuse
  them; the generator asserts a full-arity grid, so an entrant on such a set needs a script of its own.
- *Finding: the PoW bits are counted and not tested.* 21.2. In the candidate's set the query round is
  105.52 bits without its PoW and the batch round 105.83.
- A written argument exists for two sets: SOUNDNESS-T8 (Z128) and the candidate's addendum. Any other
  declared set reaches the board as a candidate with "calculated, not proved" and the declared-set
  warning, and no argument until its entry brings one.

**21.5 Measurement.**
- *Recount.* A separate script (Python, its own serializer for transactions, outputs and token
  prefixes) on the encoder's unlockings of all 40 statements of each entry: 100,340 B and 83,932 B,
  both at public/03; all 80 run totals, transaction sizes and funding sizes equal the `score.json`.
- *Twice.* The full scorer twice on the baseline at one commit (`29509fe`, with the new families,
  302 s and 338 s on 6 threads): the two `score.json` files are byte-identical.
- *Against the earlier files.* At `59b49b6`, before any change of this review: the baseline's
  `score.json` equals the committed one except `harnessCommit` (282 s).
- *Final files.* Both entries scored again at `868418a`, the last commit that changes code (6 threads,
  strict sandbox, under `nice`, machine shared):

| | candidate `b28-p1-1tx-cap5` | baseline `layout-a-1tx-cap5` |
|---|--:|--:|
| score (public statement 3) | 83,932 B | 100,340 B |
| honest runs accepted | 40 of 40 | 40 of 40 |
| tampers rejected (G-chain + G-reject) | 1,560 + 48,888, all | 1,850 + 58,230, all |
| of them: foreign coins, lengths, depths, swaps, NF lanes out of range | 96, 4,080, 400, 2,400, 160 | 100, 4,960, 480, 3,372, 160 |
| checked by the reference verifier first | 11,864 | 13,416 |
| stopped at a limit of the limit-free VM | 0 | 0 |
| worst input | 90.58 % | 91.02 % |
| whole command | 235 s | 289 s |

  Against the files of §20.4 only `gates` (the new families) and `versions.harnessCommit` differ: the
  run sizes, the calculator columns, the fresh seed and the entry hash are the same. The baseline's
  file equals the one made at `29509fe` except the commit, so the limits of the limit-free VM and the
  read-only sandbox changed no outcome. `results.json` exported again: only the `stark` key changes;
  rows now carry `candidate`.
- `pnpm typecheck` passes. `pnpm test:stark` with the prover: 248 of 248 pass, none skipped (227
  before). `pnpm test:scenario-contract` (Groth16): 23 of 23. `pnpm test:stark:full` was not run: it
  scores the baseline and compares with the committed file, which the run above did.
- One core dump was recorded during this review, by a probe of the reviewer outside the harness (Node
  started by hand under a 512 MB data limit, without the core-file limit the sandbox sets). The count
  of `coredumpctl list` did not change over any test or scoring run.

**21.6 The maintainer's decision on unreviewed rows.** RULES §8 and §11 still called it open; §8 now
states the decision. The export gives every listed row `candidate` (true when it is not reviewed); the
record is the first row that is ranked, reviewed and not a candidate, or null. Tested with rows of all
four statuses. The stale-row message no longer says "run pnpm stark:score again" when the line names
another command (§20.3).

**21.7 Not changed.**
1. *The gap of 21.1.* The board orders candidates by a score that drops when the algebra is removed.
   Decision 1 keeps such a row away from the record; it does not keep it off the top of the list.
2. *No CI* (task 16): "a PR touches only its own directory" and "no score.json in a PR" are checked by
   hand, and scoring is not in a VM.
3. *A row of a declared set needs that set in the exporting machine's cache* (§20.3).
4. *The candidate's exporter* cannot run against this branch (§20.2); it is in the other repository.
5. *The candidate has no line in `STARK_REVIEW_STATUS`*, so its row shows no reason text.
6. *§18.1 says 18 sandbox fixtures;* there are 23 now. Left as the record of that review.
7. *BCHN agreement* (task 15), the promotion run and the op-cost bound of the baseline: as in RULES §11.

## 22. BCHN agreement: `pnpm stark:node-check` (task 15, 2026-12-09)

RULES §8 item 7 asks that "a stock BCHN run (`testmempoolaccept` and block connect) agrees with libauth
on verdicts and bytes". HARNESS-CHANGES task 15 asks for a command that replays an entry's public runs
and compares verdicts, bytes and op-cost with `score.json`. The command is `pnpm stark:node-check
<entry-dir>` (`src/stark/node-check.ts`; the node and the rig in `src/stark/bchn.ts`). It was run on
both entries. No accepting input was built or looked for: the honest runs are the scorer's, and every
rejection case is one of the tamper generator's blind edits that the scorer already rejects.

**22.1 What it does.** One fresh regtest node of stock BCHN (found at `BCHN_BIN`, never downloaded or
built; without it the command stops with exit code 2), started and stopped by the run, reachable from
this machine only, relay policy at its defaults with `acceptnonstdtxn=0`.
- *Honest runs.* For every run of `score.json`:
  - relay policy: the transaction that creates the plan's coins and then the plan's transaction go
    through `testmempoolaccept` and `sendrawtransaction`; the node assembles each block from its own
    mempool (`generatetoaddress`);
  - block connect: a second set of coins, the same transaction on them, in a block that never saw the
    mempool: `validateblocktemplate`, then `submitblock`. The node's script and signature caches are
    off.
  - the bytes the node got go through libauth as in the scorer, and sizes, op-cost and hash iterations
    are compared with the run's line in `score.json`.
- *Rejections.* Two cases of every tamper family (and every changed-output case), spread evenly over
  the generator's cases for two honest runs. Each is built by the generator's code (`tamper.ts`
  `tamperRequest` and `editSpec`, `gates.ts` `chainCases`), given real coins, and must be refused by
  `testmempoolaccept`, by `sendrawtransaction` and as a block.
- *Result.* `node-check.json` next to `score.json`: `agreement`, a line for the board's column, the
  counts, every run, every difference. It holds nothing that changes from run to run; times are printed.
  It names the entry hash and the score it checked. Exit code 0: no difference; 1: a difference; 2:
  the harness or the machine.

**22.2 Where it differs from the rule and the task, or fills a gap.**
1. *Token statements run as twins.* A statement of output profile 3 pays a token whose category is
   `H("cat", 1)` of the seed. On a node a category is the id of a transaction, so that statement cannot
   exist there, and CTX binds the outputs, so the proof cannot be reused with another category. Such a
   run is replayed as its **token twin**: the same note, values, capability, commitment and amount,
   with the rig's category (the id of the rig's first coinbase, fixed), proved by the pinned prover and
   cached under `<cache>/node-check/`. A category has 32 bytes either way, so every size must equal
   `score.json`'s, and does. The twin is another proof: its op-cost is not compared with `score.json`.
   This covers 10 of the 40 runs of each entry, and **the score run itself** (public/03) is one of
   them: the bytes that give the score are checked on the node by size and by a twin's acceptance, not
   byte for byte. Without the prover (and without cached twins) those runs are left out, named, and
   the result says "partly run".
2. *Outpoints.* The scorer funds a run from an outpoint it makes up (`FUNDING_BASE_OUTPOINT`). On the
   node the coins come from a real transaction of the rig, so the 32-byte transaction id inside every
   outpoint differs. Nothing else does (`rebaseRun`, tested). For both entries op-cost and hash
   iterations of all 30 scored proofs are equal on the scorer's outpoints and on two different sets of
   coins on the node: these scripts do not depend on where their coins come from.
3. *The token's origin.* The scorer mints a statement's token in the funding transaction by a genesis.
   On the node it is cut from the rig's minting NFT and fungible supply. The coin the plan spends is
   the same either way.
4. *Op-cost is agreed by acceptance.* BCHN reports a verdict and no op-cost. The node adds one fact to
   the scorer's figures: every input is accepted under standard flags (mempool) and under consensus
   flags (block). The worst inputs are at 91.02 % and 90.58 % of their budget, so this does not test
   the budget's edge. The only edge measurement is the OP_DEFINE probe of the earlier node check
   (`research/node-check/README.md`: BCHN equals the patched libauth to within one unlocking byte), on
   other verifiers.
5. *The rejections are a sample.* 91 cases per entry, of about 60,000 (baseline) and 50,000
   (candidate) that the scorer runs.
   5 sampled cases per entry were not sent: they put a token of another category in an output or a
   coin, which cannot exist on the node. One case per entry is refused by the node before any script
   runs (an input dropped that carries the value: `bad-txns-in-belowout`), so it says nothing about
   the script; it is counted apart ("by a failed script").
6. *Fresh runs are included,* though the task says "public runs": the proofs are in the cache of the
   scoring run. `--public` leaves them out. Promotion runs of a promotion score are replayed as well
   (§22.3, tested on a small one).
7. *What the node's settings change.* `upgrade12activationheight=0` puts the May 2026 rules on the
   regtest chain from its first block. `acceptnonstdtxn=0` gives regtest the standardness rules that
   mainnet has by default; the run checks it by probe (a bare locking of 201 B is allowed, of 202 B
   refused). `par=1`, caches off, `debug=bench`: for the timing line and so that a block always runs
   its scripts. Fee, dust and size policy are untouched (relay fee floor read back: 1,000 sat per
   1,000 B, G-standard's figure).
8. *Not built.* Plans of more than one transaction (the earlier Track 8 node check did a two-transaction
   plan by hand). Plans that bake a token category into a funding output: the task's "rebuild for the
   rig's category, supplied by the entrant". Both stop with exit code 2 and say so.
9. *Nothing reads `node-check.json` yet.* The export has no BCHN column and the site shows none. The
   file is a result file like `score.json` (`entry.ts` `RESULT_FILES`): it is not part of the entry
   hash and does not belong in a pull request. A reader must check its `score.entrySha256` against the
   entry before showing it.
10. *One change to reviewed gate code.* `tamper.ts`: the eight lines that turn a proof-level or
    statement-level case into the encoder's request moved out of `createProcessor` into the exported
    `tamperRequest`, unchanged, so that the node check sends the generator's cases and not a copy of
    them. `score.json` of both entries was not made again for this (`harnessCommit` 868418a stays); the
    test suite passes.

**22.3 Measured** (harness `1c2ca66`, BCHN v29.1.0-b31ed10b4, 6 prover threads, under `nice`, machine
shared, load average 2 to 3).

| | baseline `layout-a-1tx-cap5` | candidate `b28-p1-1tx-cap5` |
|---|--:|--:|
| score checked | 100,340 B | 83,932 B |
| runs replayed (scored proof + token twin) | 40 of 40 (30 + 10) | 40 of 40 (30 + 10) |
| accepted by relay policy, mined by the node | 40, 40 | 40, 40 |
| accepted by block connect | 40 | 40 |
| the funding transaction (12 or 10 bare lockings of 118 B) allowed by relay policy | 40 | 40 |
| sizes equal `score.json` | 40 | 40 |
| op-cost and hash iterations equal `score.json` | 30 of 30 scored proofs | 30 of 30 scored proofs |
| worst input (libauth) | 91.02 % | 90.58 % |
| tampered transactions sent, 39 families | 91 | 91 |
| refused by relay policy (by a failed script) | 91 (89) | 91 (90) |
| refused as a block (by a failed script) | 91 (90) | 91 (90) |
| differences between libauth and BCHN | 0 | 0 |
| node script-check time per transaction | 15.9 ms (15.6 to 16.7) | 14.4 ms (14.1 to 15.0) |
| whole command, twins in the cache | 98 s | 85 s |
| the 10 twin proofs, once | 10 s | 110 s |

- The times are the node's own "Verify" line for a block with one transaction, one script thread,
  median of 5 `validateblocktemplate` calls, no core pinned: indicative. The baseline's figure fits the
  earlier pinned measurement (16.6 to 17.0 ms, Track 8).
- The baseline's second policy refusal that is not a script's: a copied input makes the transaction
  107,135 B, over the relay limit (`tx-size`); as a block its script refuses it.
- Each entry was run three times, each on a fresh node (harness `acae7cf`, `b02c2b4`, `1c2ca66`). The
  three `node-check.json` files of an entry differ in the harness commit and nothing else. The
  committed files and `research/node-check/raw/stark-*.jsonl` are those of the last run.
- *Promotion runs.* A scratch copy of the baseline was scored with `--salt 00 --fresh 4` (307 s) and
  checked: 44 of 44 runs agree (33 scored proofs and 11 twins; of the 4 promotion runs, 3 and 1), with
  one tamper per family (55 sent, all refused). Not committed: a salt of `00` is not a promotion.
- `pnpm typecheck` passes. `pnpm test:stark` with the prover: 259 of 259 pass, none skipped (248
  before). `pnpm test:scenario-contract`: 23 of 23. The node itself is tested in
  `src/stark/full/node-check.test.ts` (one run and a tamper per family, 10 s; skipped without the
  BCHN binary).
- After every run: no `bitcoind` process, no node directory left.

**22.4 What the board's "BCHN agreement" column may say.** For both entries, from their
`node-check.json`:

> agrees: BCHN v29.1.0, 40 of 40 runs accepted by relay policy and by block connect (10 as token
> twins), 91 tampered transactions refused; op-cost by acceptance only

- It is a statement about execution: the node runs these transactions as libauth does. It is not a
  statement about soundness, and for the candidate it does not change "unreviewed": RULES §8 item 7 is
  one of seven.
- "Token twins" must stay in the cell or in its note, because the score run is one of them.
- A local regtest node, not mainnet and not relay between nodes.

**22.5 Open.**
1. The export and the site do not show the result (22.2 item 9).
2. Plans of two or more transactions and baked token categories (22.2 item 8).
3. No edge test of the op-cost budget on the node for these scripts (22.2 item 4).
4. A promotion score needs the node check again: `node-check.json` names the score it checked.

## 23. Triage and the one-page guide (task 16, 2026-12-09)

**23.1 What exists** (changed in §27). `pnpm stark:triage <base-ref> [--head <ref>] [--own-entry] [--json]`
(`src/stark/triage.ts`). It compares the merge base of the two refs with the head and refuses the
change (exit 1) when

1. a changed path is not inside `stark/submission/<board>/<id>/` (added, changed, removed; a moved
   file counts as a removal and an addition),
2. more than one entry directory is touched,
3. the board directory is not an open board of `benchmark.json`, or the directory name is not an id,
4. the entry exists at the merge base or at the tip of the base, unless `--own-entry` is given,
5. `score.json`, `fail.json` or `node-check.json` of the entry is added, changed or removed (any
   letter case),
6. the entry directory at the head holds a symlink, a submodule, a name the loader refuses, a hidden
   file, more than 64 files or more than 8 MB, or no file of its own.

It reads git objects only (`rev-parse`, `merge-base`, `diff-tree`, `ls-tree`). It checks nothing out,
opens no file of the head and imports nothing from it, so no code of the entry runs. Exit 2 means it
could not run (no such ref, no common ancestor, not a repository). 17 tests in
`src/stark/triage.test.ts`, on small repositories made in a temporary directory.

**23.2 Where it differs from RULES and from the task list.**
1. *No hosted CI* (changed in §27: triage is hosted now). HARNESS-CHANGES task 16 names a CI configuration, a failure label and close, and
   the per-account PR limit. None is built. A hosted job that runs on pull requests runs the PR's own
   workflow file or the PR's own copy of the harness unless it is set up with care, and it would run
   entry code on a shared runner. The maintainer runs the flow by hand (`src/stark/README.md`,
   "A pull request with an entry"; RULES §9).
2. *Triage must come from the base.* A change can edit `triage.ts`. Triage refuses such a change only
   when the copy that runs is not the changed one. So it is run from a checkout of the base, on the
   fetched ref, and the PR branch is never checked out. No machine enforces this.
3. *Who owns an entry.* Git does not say who wrote a commit. A change to an existing entry is
   refused by default; `--own-entry` is the maintainer's statement that the author is the entrant.
4. *Hidden files* (changed in §24.7: the loader refuses them too) are refused by triage and not by the loader (`entry.ts`), which the entrant's own
   scoring run uses. An entry with a `.gitattributes` scores locally and is refused at triage. Reason:
   such files change what git and tools do with the directory, and an entry has no use for them.
5. *The limits count the entry's own files.* Before this change the loader counted `score.json`,
   `fail.json` and `node-check.json` towards the 64 files and 8 MB. An entry of exactly 64 files
   passed, was scored, and then no longer loaded (measured on a padded copy of the baseline: "more
   than 64 files"), so its row could not be exported. The loader and triage now leave the three result
   files at the top of the entry out of the count. A result file is itself limited to 8 MB. RULES §3
   says so.
6. *After triage, the scorer still runs entry code.* Triage decides only whether the scorer may be
   started. The sandbox limits of §21.3 are unchanged: strangers' entries are scored in the strict
   sandbox in a disposable VM.

**23.3 Measured (this checkout, harness `bfe744d` plus the triage note fix, 6 threads, under nice).**
Every command of `stark/AGENTS.md` was run once, in a scratch worktree that was removed afterwards:
- `pnpm install`; the three copy lines (`cp -r`, `rm`, `sed`); `pnpm stark:score --fast` on the copy:
  exit 0, 71.5 s; `pnpm stark:score`: exit 0, 307 s, 100,340 B (the copy is the baseline under another
  id); `pnpm stark:node-check`: exit 0, 109 s, "agrees", 40 of 40 runs, 91 tampers refused.
- The submit lines (`git checkout -b`, `git add` with the three excluded files, `git commit`,
  `pnpm stark:triage <base>`): exit 0, 16 changed paths, 16 files, 225,417 B. The base was the local
  branch `wip/stark-integrated`, not `origin/main`: the STARK harness is not on main yet.
- The same branch with `score.json` and `node-check.json` committed: exit 1, two `result-file`
  findings.
- The maintainer flow of `src/stark/README.md`: `pnpm stark:triage <base> --head <ref>` from another
  worktree (exit 0), `git restore --source <ref> -- <entry-dir>` (the directory appears, nothing
  else changes), `pnpm stark:score --fast` in the strict sandbox (exit 0, 71.3 s).
- Triage of this branch's own history: `51c31a7` (the commit that added the candidate entry) passes
  against its parent; `ceb7bfb..55c5cde` (harness work) is refused with 14 paths outside and two
  entry directories.

- `pnpm typecheck` passes. `pnpm test:stark` with the prover: 277 of 277, none skipped (259 before: 17
  triage tests and one loader test are new). `pnpm stark:export --check` exits 0. `pnpm test:stark:full`
  was not run.

**Not run:** `git fetch origin pull/<n>/head:pr-<n>` (no pull request exists and nothing was fetched
from a remote); building the prover from source (an existing binary with the pinned source hash was
used); `pnpm stark:triage origin/main` with that exact ref.

**23.4 Open.**
1. A hosted job, if wanted: triage from the base branch's code, entry code only after it passes and
   only in the strict sandbox, in a runner that is thrown away.
2. The PR limit per account and closing a failed PR are by hand.
3. `node-check.json` is still not in the export or on the site (§22.5 item 1).

## 24. Fix phase after the independent review: defective proofs, and what else changed (2026-12-09)

This section records what was done about the findings of §21, of the candidate's soundness review
(bch-zk-verifiers `SOUNDNESS-T8-ADDENDUM-1.md` §14), of the site review, and about the open items of
§22 and §23. Nothing was decided by the maintainer in between: three rules changes of this day wait
for his confirmation (24.9).

**24.1 The finding.** §21.1: no rejection case depended on the constraint check at ζ, on a PoW check,
or on the comparison with the final polynomial, because every case was a blind edit of a valid proof
and a blind edit changes the transcript. A script without its algebra passed every gate. §21.2 named
the remedy (vectors that one check alone rejects) and left it to the maintainer, because such a vector
is accepted by exactly the scripts that lack the check.

**24.2 What was built.** The pinned prover has a `defects` command (bch-zk-verifiers
`stark/plonky3-batch/prover/src/defect.rs`, `BENCH.md` "Defective proofs"; commits `f9eff49` and
`61ba73f` on `wip/stark-candidate`). For one statement it makes the honest proof and eight proofs with one
deviation each:

| kind | deviation of the prover | the one check that fails | Plonky3 `verify_batch` | reference verifier |
|---|---|---|---|---|
| `witness#0`, `#1`, `#2` | one trace cell + 1 after the witness is made; public values unchanged | constraint check at ζ | `OodEvaluationMismatch` | `OOD constraint mismatch` |
| `pow-batch` | a batch PoW witness that does not meet the difficulty | batch PoW | `InvalidPowWitness(Batch)` | `batch PoW` |
| `pow-commit` | the same, first commit round | commit PoW | `InvalidPowWitness(CommitPhase)` | `commit PoW` |
| `pow-query` | the same, query site | query PoW | `InvalidPowWitness(Query)` | `query PoW` |
| `fold` | folds the first commit round with β + 1 | folded value against the final polynomial | `FinalPolyMismatch` | `FRI final polynomial mismatch` |
| `deep` | batches the openings with α + 1 | reduced opening against the committed codeword | `FinalPolyMismatch` | `FRI final polynomial mismatch` |

Why this stays inside "no exploits, no forgeries":
- **Every statement is true.** The public values are ROOT of T0, the note's nullifier and the CTX of
  the outputs, as in the honest vector; the harness checks that they equal the honest vector's and
  that `honestProofSha256` is its proof. No proof of a false statement is made or attempted.
- **Every proof is invalid, and three independent checks say so before an entry sees it.** The prover
  writes nothing unless Plonky3's verifier rejects each proof with the expected error and the proof
  first differs from the honest one in the expected section. The harness uses a file only if the JS
  reference verifier rejects each proof for the reason named (`checkDefectsWithReference`); one it
  accepted would stop the run as `infrastructure`.
- **The only question asked of an entry is whether it rejects them.** That is a rejection test. An
  entry that accepts one fails G-reject; the finding names the missing check. Both entries reject all
  of them (24.5).
- For `deep`, both verifiers report the final-polynomial comparison, because they fold before they
  check the commit-phase path. A verifier that takes the reduced opening from a pushed value instead
  of computing it would accept this proof; that is the check the case is for.

How the deviation is made: the challenger of every prover config is a wrapper around Plonky3's
(`DevChallenger`). Outside the `defects` command it passes every call on, and `stmt` writes the same
proofs as before: the 100 committed vectors were regenerated with the new binary and differ only in
`prover.srcSha256` (measured). The pin in `benchmark.json` is now source hash `9e720645…`. The
vendored, reproducible build of BENCH.md was **not** repeated for these sources (the vendor folder was
gone and nothing was downloaded); `referenceBinarySha256` is a plain `cargo build`.

One mistake was made and found on the way. The first version of the command (`f9eff49`, source hash
`4682cae8…`) checked where a defective proof first differs from the honest one with the layout of a
set that has one commit round. For a set with two or three rounds it stopped with an error, so every
such declared set would have failed as `infrastructure`. Both entries had already been scored with
that prover; the fix (`61ba73f`) changed the source hash, so the package, the candidate's declared set
and both scores were made again. The proofs themselves did not change between the two versions (the
104 files of the package were compared: only `prover.srcSha256` and one sentence of text differ).

**24.3 What the cases cover, per check of the owner table** (replaces the "masked" and "none" rows of
§21.1 for these checks):

| check | before | now |
|---|---|---|
| opened values used by the constraint check at ζ; quotient recomposition | masked | `witness`: yes, three cells per statement |
| PoW witnesses checked against the bit counts | masked | `pow-*`: yes, one per site with bits |
| final polynomial evaluated and compared with the folded value; fold arithmetic | masked | `fold`: yes |
| DEEP and batching arithmetic of a query | joint with the Merkle paths | `deep`: yes (the committed codeword is authentic and is not the reduced opening) |
| the DAG in the blobs is the whole AIR of M1 (53 constraints) | none | partly: a dropped constraint is found only when one of the three cells violates it and nothing that is kept. The cells of public statement 0 (rows 760, 848, 748; columns 0, 7, 5) give 10, 9 and 9 nonzero constraint values on the two rows that read them |
| NF lane < p, challenge sample < p, inverse hint < p, ζ outside the trace domain, unreduced-lane arithmetic | none / masked | none: no case |
| the encoder decides (§21.1) | none | none: an encoder that checks the proof rejects these as well |

**24.4 In the harness.**
- `vectors/<set>/defects.json` (`stark-defects-v1`) in the statement package, for public statement 0
  of each registered set (4 files of 1.2 MB), and in the cache directory of a declared set.
- A full scoring run also makes the file for the first fresh statement (`fresh.ts` `freshDefects`),
  cached next to the fresh proofs. That statement depends on the entry's code, so an entry cannot hold
  a list of proofs to refuse. `--fast` uses the public file only.
- `tamper.ts`: the proofs are requests through the encoder, family `proof:defect-<kind>`. The encoder
  must encode them (they are shape-valid), the encoding must differ from the honest run of the same
  statement, and the reference verifier is asked again in the run.
- Fixture `reject-defective-proof-accepted`: the baked script for public statement 0 that also lists
  the hash of the `pow-query` proof. Without the defective proofs it passes every gate; with them
  G-reject fails on that one proof and on nothing else (`tamper.test.ts`).
- `score.json` `gates.reject.defectiveProofs`; the export row's `tampers.defectiveProofs`.
- `pnpm stark:node-check` sends two defective proofs per kind to the node as well.
- Rules version `draft-v2-2026-12-09`: the gates changed (§21.2 and this section), so scores under
  the two versions are not the same measurement. Every fresh statement was drawn again.

**24.5 Measured** (6 threads, under nice, strict sandbox; score files at harness commit `8f3fe5f`).

| | baseline `layout-a-1tx-cap5` | candidate `b28-p1-1tx-cap5` |
|---|--:|--:|
| score | 100,340 B | 83,932 B |
| honest runs accepted | 40 of 40 | 40 of 40 |
| G-chain cases, all rejected | 1,890 | 1,600 |
| G-reject cases, all rejected | 58,338 | 48,868 |
| of them defective proofs (public statement 0 + fresh statement 0) | 16 | 16 |
| stopped at a VM limit | 0 | 0 |
| worst input op-cost | 91.01 % | 90.56 % |
| wall time of the scoring run | 322 s | 519 s |
| the `defects` command, once per statement | about 10 s | about 66 s (9 GB) |

- The scores did not change: no verifier byte changed. `plan.json` and `code/` of both entries are the
  files of the earlier scores; `SOURCE.json` (the vk file's hash) changed in both and `ARGUMENT.md` in
  the candidate, by re-export from bch-zk-verifiers.
- Both encoders encode every defective proof. Each is rejected by a failed `OP_VERIFY`. Seen with a
  probe on one statement per entry: the first input that fails is input 0 (HEAD) for the witness and
  PoW cases and input 4 (the first query input) for `fold` and `deep`.
- `pnpm test:stark` with the prover: 286 of 286, none skipped (277 before this phase).
- `pnpm stark:node-check` after the new scores: both entries "agrees", on fresh regtest nodes of stock BCHN v29.1.0. Each: 40 of 40 runs accepted by relay policy and by block connect (30 exact, 10 token twins), sizes equal `score.json` in 40, op-cost and hash iterations equal in the 30 exact runs, 98 tampered transactions sent and refused (7 of them defective proofs, each refused by a failed script). The run was made twice per entry (once per prover version) with the same verdicts.

**24.6 Export and site.**
- `nodeCheck` per row, from `node-check.json`, only when that file was made for the entry's files
  (`score.entrySha256`), for the same score and under today's rules; otherwise null and a line on
  stderr. The site shows it as text under the row.
- `stark/declared-sets.json`: the manifest hash of a declared set that a committed row uses
  (`pnpm stark:vectors --declared <set> --record`). The export checks a row against it when the set is
  not in the cache, so a machine without a prover can export; with the set in the cache both must
  agree. Before, the export refused the candidate's row on any machine but the scoring one (§21).
- `STARK_REVIEW_STATUS` has a line for the candidate: `unreviewed`, with what its argument is, who
  read it, and how far it leans on proof of work.

**24.7 Smaller fixes.**
- The loader refuses hidden files and directories, as triage does (§23.2 item 4 no longer holds).
- The encoder sandbox runs Node with `--zero-fill-buffers`: `Buffer.allocUnsafe` cannot return memory
  that the thread holding the protocol nonce freed (the low finding of §21). Not tested beyond the 53
  sandbox tests still passing.
- bch-zk-verifiers: `SOUNDNESS-T8.md` §4 said the FRI schedule is not in the transcript. At this pin
  it is (the FRI and PCS separators hold the round count, the PoW bit counts, the final length and the
  query count). Corrected there; the argument did not use the claim.
- bch-zk-verifiers: `layout-x/export-entry-x.mjs` takes `--vk` for a declared set, and neither
  exporter removes `node-check.json` any more.

**24.8 Not done, and why.**
- *No case for a range check, ζ in the trace domain, or a single constraint.* A range case needs a
  proof whose transcript is consistent and whose lane is not canonical; the prover cannot emit one
  without leaving the wire format the encoder rule calls shape-valid. A case for one of the 53
  constraints needs a trace that violates that constraint and no other; a changed cell violates
  several at once. Not attempted. These stay *(review)*.
- *The encoder-side hole* (§21.1) has no test and cannot have one.
- *No seccomp filter, no memory limit on the scorer itself, no hosted CI* (§21.3, §23): unchanged.
  Strangers' entries are scored in a disposable VM by hand.
- *A partial last fold* passes G-security (§21.4): unchanged, by the maintainer's decision that a
  declared set is automatic at 128 calculated bits. The `defects` command handles any number of
  commit rounds (it deviates in the first). It was run on six sets with one, two and three rounds,
  with and without PoW at each site, and the reference verifier rejected every proof for the matching
  reason (`spec/BENCH.md`, "Defective proofs"). No entry exists for a shape other than one arity-8
  fold, so no script has met a defective proof of another shape.
- Nothing of `pnpm test:stark:full` was left out this time: 3 of 3 pass (a third full scoring of the
  baseline equals the committed `score.json` apart from the harness commit; the real-node test).

**24.9 For the maintainer to confirm.** Three changes of this day alter what an entry must pass and
were made without a decision: the defective proofs (this section), the foreign-coin case of G-chain
(§21.2), and the rules version `draft-v2`. RULES §11 item 5 lists them.

## 25. Re-review before the merge (2026-12-09)

A second, independent pass over the three branches after the fix phase of §24. It changed no code and
no entry. It changed text only: RULES §6 and §11, AGENTS ("Defective proofs", "A removed check") and
this section. One finding is new (25.2).

**25.1 Re-run** (6 threads, under nice, strict sandbox, harness `3f7548a`, prover source `9e720645…`
recomputed from the files of bch-zk-verifiers `541fcda`).

| what | result |
|---|---|
| `pnpm typecheck` | passes |
| `pnpm test:stark` with the prover | 286 of 286, none skipped |
| `pnpm test:scenario-contract` (Groth16) | 23 of 23 |
| full score of `b28-p1-1tx-cap5`, **empty cache** (the declared set, 16 fresh proofs and both defects files made again) | 83,932 B; `score.json` equals the committed file except `versions.harnessCommit`; 832 s |
| full score of `layout-a-1tx-cap5`, same empty cache | 100,340 B; equals the committed file except `versions.harnessCommit`; 315 s |
| the declared set made again | manifest `c5be0ffb…`, the hash in `stark/declared-sets.json` |
| `pnpm stark:export --check`, with the cache and with an empty one (`STARK_CACHE`) | exit 0 both times, the same section, equal to `results.json` apart from `generatedAt`; record none, both rows `candidate: true` |
| `pnpm stark:triage`, 12 made-up change sets in a scratch clone | 2 pass (a new entry; a new entry whose branch also made and undid a change outside), 10 refused for the right rule (outside path, result file, `Score.JSON`, existing entry, symlink and hidden file, file beside the entries, two entries, another entry's result file removed, bad id, unknown board) |
| `pnpm stark:node-check --runs public/00 --per-family 1`, both entries | agrees: accepted by relay policy and block connect on BCHN v29.1.0, 46 tampered transactions refused. A sample, not the 40 runs |
| the guide's loop: copy the baseline, `--fast`, no prover | every gate passes, 71 s |
| both exporters of bch-zk-verifiers with `--check` against the two entries | 16 files identical, each |

The baseline run saw uncommitted edits to RULES and AGENTS (this section's), so its harness commit
reads `3f7548a…+dirty`; the candidate run was clean. Not re-run: `pnpm test:stark:full`, the full node
check (40 runs per entry), `pnpm stark:vectors --check` on the registered sets.

**25.2 Finding: for the two entries the gate does not test the PoW checks or the fold comparison.**
§24.3 says the `pow-*` and `fold` cases are rejected by one check only. That is true of the proofs. It
is not true of what the gate sees, because a case reaches the script through the entry's encoder, and
this encoder judges the proof first (bch-zk-verifiers `modela.mjs` `encodeA`, copied into both
entries under `lib/`):
- when the model's transcript rejects (`Reject('PoW')`), ACC, TBL, PER, the query indices and the
  hints are written as zeroes;
- when the model rejects a query (`fold`, `deep`), the commit-phase Merkle paths are built from empty
  leaf digests.

Measured on public statement 0 with a probe that prints which inputs reject (the scripts are the
committed bytes in both columns; the right column uses a copy of the entry in which two lines of
`lib/plonky3-batch/onchain/modeln.mjs` no longer throw, so the model reads the PoW word and the
folded value and leaves the verdict to the script: the `throw new Reject('PoW')` of `transcriptN` and
the `throw new Reject('FRI final polynomial mismatch …')` of `runQueryN`. The probe encodes the honest
proof and the eight defective proofs of `vectors/<set>/defects.json` with `encodeChecked`, runs
`runPlan` on the entry's scripts and lists the inputs whose consensus verdict is false. It was a
scratch script and is not in the repository; item 2 of 25.3 replaces it):

| defective proof | inputs that reject, entry's encoder | inputs that reject, proof values passed on unjudged |
|---|---|---|
| `witness#0..2` | input 0 (HEAD) | input 0 (the two encoders write the same bytes) |
| `pow-batch`, `pow-commit`, `pow-query` | **every input** (12 of 12, 10 of 10) | inputs 0 to 3 (HEAD, CODE 1, CODE 2, FIN); no query input |
| `fold` | every query input | every query input; the two encoders write other bytes for 8 of 8 (baseline) and 5 of 6 (candidate) query inputs |
| `deep` | every query input | every query input |

What follows:
- **The checks are in both entries.** With the proof's values passed on unjudged, each case is
  rejected in the inputs that the owner tables name (SOUNDNESS-T8 §7, addendum 1 §9), and by no
  other input. This is the first measurement of the PoW owners on a rejecting run.
- **The gate would not notice if they were not.** With the entry's encoder the query inputs reject a
  PoW case although they hold no PoW check: their witness was built for query index 0 with zero
  hints. So a copy of the baseline whose script has lost a PoW check, with the encoder left alone,
  still rejects all three PoW cases and passes G-reject. The same holds for `fold` wherever the path
  bytes differ. *Reasoned from the table; no such script was built.*
- Of the eight kinds only `witness` gets the same bytes from both encoders, so only the constraint
  check is certain to be tested through the gate. The blocking finding of §21.1 ("the gates pass a
  script without its algebra") is closed for the whole constraint check and stays open for the PoW
  checks and the fold comparison, for any entry that keeps this encoder. AGENTS tells every entrant
  to start from it.
- §24.5 looked at the first input that fails (input 0 for the PoW cases) and so did not see this.
- This is the encoder hole of §21.1 in a harmless form: the baseline's own encoder checks the proof.
  Its script checks as well, which is why nothing accepts.

**25.3 To do before the board opens** (RULES §11 item 7).
1. bch-zk-verifiers: `encodeA` writes the proof's values and the hints computed from them whatever
   the model's verdict (the transcript goes on past a PoW word that is not zero; a query's digests are
   kept when its fold does not match). The model's verdict stays a separate value for the tools that
   use it. Export both entries again: their files change, so both are scored and node-checked again.
2. Harness: `score.json` names, for each defective proof, the inputs that reject it. A review then
   compares them with the entry's owner table; "every input rejects" is the mark of an encoder that
   judges. A test on the two entries can pin the table of 25.2 (right column).
3. RULES §6 and AGENTS already say that an encoder must encode a defective proof like any proof and
   that the gate cannot check it.

**25.4 Other things checked.**
- Plonky3 at the pin (`fri/src/transcript.rs`, `FriShape::pattern` and `domain_separator`): the
  commit and query PoW bit counts, the final-polynomial length, the number of queries, the index
  width, log_blowup, max_log_arity and every round's arity are in the FRI separator. The correction
  to SOUNDNESS-T8 §4 is right.
- `defect.rs` read in full: public values are never changed; a file is written only after Plonky3
  rejects each proof with the expected error; outside `begin`/`end` the challenger passes every call
  on. The 100 package vectors differ from those of the earlier pin in `prover.srcSha256` only.
- The status texts of both rows say what the reviews concluded: argument written and reviewed inside
  the project only, no independent reviewer, no promotion set, op-cost measured and not bounded. The
  PoW figures in the candidate's text (22.2 of 28, 12.4 of 13; baseline 11.7 of 20, 1.9 of 2) follow
  from the round terms of both `score.json` files.
- The verifier repo's baseline path: `grade-a.mjs` on the three committed S7 vectors gives 98,690 B
  and 12 inputs, and its six rows equal the committed `grade-a.json`.
- No core dump was added by any run of this pass (139 lines of `coredumpctl list` before and after).

**25.5 Still for the maintainer** (unchanged from §24.9): confirm the defective proofs, the
foreign-coin case and `draft-v2`. In this pass's reading the defective proofs are rejection vectors of
true statements and inside the no-forgery rule as written; the decision is his.

## 26. The encoder gives no verdict; the maintainer's decisions (2026-12-10)

The to-do list of 25.3, done. No script byte and no prover file changed.

**26.1 The encoder.** bch-zk-verifiers `f23a1cf`: `encodeA` (`onchain/modela.mjs`) writes the proof's
values and the hints computed from them whatever its model's verdict. A failed check of the model (a
PoW word that is not zero, a sample not below p, a hint, the fold against the final polynomial) is
recorded in a separate field and the replay goes on. Both entries and the two-transaction fixture
were exported again: `encode.mjs`, the two model files under `lib/` and `SOURCE.json` change;
`code/`, `plan.json`, `layout.json`, `vk.json` do not. Both exporters with `--check`: identical.

Honest encodings are the same bytes. Checked by encoding with the entry of `f0d3b5f` and with the new
one every honest proof on this machine for the entry's set (the 24 public statements and the fresh
statements in the cache): 77 proof files for the baseline and 73 for the candidate, every unlocking
identical. The defective proofs of public statement 0 get other bytes in these inputs: `witness`
none; `pow-*` every input but HEAD; `fold` 8 of 8 query inputs (candidate 5 of 6); `deep` 7 of 8
(candidate 5 of 6).

The prover's source hash (`9e720645…`) and the package vectors are the same, so nothing that depends
on them was made again.

**26.2 The harness.** `tamper.ts` `rejectingInputs`: for a defective proof that is rejected, every
input that evaluates false on the limit-free VM, not only the first. `score.json` has it as
`gates.reject.defectiveProofInputs` (statement, kind, the check named by the prover's file, the
inputs). The gate itself is unchanged: it does not compare the list with anything.
`src/stark/defect-owners.test.ts` pins the list for the two entries, from a run on public statement 0
and from the committed `score.json` files.

**26.3 Measured** (harness `7affb18`, clean checkout, strict sandbox, 6 threads, under nice).

| | baseline `layout-a-1tx-cap5` | candidate `b28-p1-1tx-cap5` |
|---|--:|--:|
| score | 100,340 B | 83,932 B |
| honest runs accepted | 40 of 40 | 40 of 40 |
| G-reject cases, G-chain cases | 58,338, 1,890 | 48,868, 1,600 |
| defective proofs rejected | 16 of 16 | 16 of 16 |
| worst input | 91.01 % | 90.56 % |
| the run | 299 s | 244 s |

Against the earlier `score.json` only `versions.harnessCommit`, `entrySha256` and the new field
differ, in both files. The fresh statements are the same: their seed binds `plan.json` and the code
hashes, not the encoder.

The inputs that reject, the same for public statement 0 and for the first fresh statement:

| defective proof | baseline (12 inputs) | candidate (10 inputs) | the owner |
|---|---|---|---|
| `witness#0`, `#1`, `#2` | 0 | 0 | HEAD compares the constraint sum |
| `pow-batch`, `pow-commit`, `pow-query` | 0, 1, 2, 3 | 0, 1, 2, 3 | HEAD, CODE 1, CODE 2 and FIN each replay the transcript |
| `fold` | 4 to 11 | 4 to 9 | every query input |
| `deep` | 4 to 11 | 4 to 9 | every query input |

No input that holds no such check rejects. This is the right column of 25.2, now through the entry's
own encoder. So for the two entries the `pow-*` and `fold` cases reach the checks they are named for.
*Reasoned, not built:* a script with a PoW check in none of the four inputs would accept that case
and fail G-reject; one without it in some of the four would pass the gate and show a shorter list.

- `pnpm stark:node-check`, both entries, fresh regtest nodes of stock BCHN v29.1.0: agrees. Each: 40
  of 40 runs accepted by relay policy and by block connect (30 exact, 10 token twins), sizes equal in
  40, op-cost and hash iterations equal in the 30 exact runs, 98 tampered transactions sent and
  refused (7 of them defective proofs, refused by a failed script in input 0 or input 4).
  `research/node-check/raw/stark-*.jsonl` are of these runs.
- `pnpm typecheck` passes. `pnpm test:stark` with the prover: 290 of 290, none skipped (286 before).
- `pnpm stark:export`: the same rows; record none, both rows candidates.

**26.4 Texts.** RULES §6 (the coverage table and the paragraph on the encoder), RULES §11, AGENTS
("Defective proofs", "A removed check"), `benchmark.json` (the prover note names the commit and no
branch), bch-zk-verifiers addendum 1 §15.6.

**26.5 Decided by the maintainer** (closes 24.9 and 25.5; RULES §11 has them as decided):
the `defects` command and defective proofs of true statements are accepted as rejection vectors; the
foreign-coin case of G-chain stands; the rules version `draft-v2` stands; unreviewed rows are listed
as candidates ordered by size and only a reviewed row holds the record.

**26.6 Still open.** What 25.2 said of any other entry holds: the gate cannot see whether an encoder
judges. The list in `score.json` helps a review and decides nothing. No case exists for a range
check, ζ in the trace domain or one constraint among many. Not re-run in this pass:
`pnpm test:stark:full`, `pnpm stark:vectors --check`, `pnpm test:scenario-contract`.

## 27. Authoring models, a next step, and a guide that follows the results (2026-12-25)

- **`models` and `nextStep` in `claims.json`** (RULES §3). RULES §8 item 6 says that an AI review does not
  count when the authoring models are not known, and no entry named them. The loader treats both fields as
  optional, because the entries scored earlier are pinned without them; triage refuses a new or changed
  entry that lacks them. Nothing checks that the list is complete: that is *(review)*.
- **`stark/authorship.json`** records the models of the ten earlier entries, with where each record comes
  from. The export writes `models` into every row, and a warning when they are not known.
- **Triage reads `claims.json`** of the head as data (`git cat-file`), for the two fields. A change to an
  entry may not drop a model that is recorded for it at the base.
- **Triage is hosted**: `.github/workflows/stark-entry-triage.yml`, with the code of the main branch and git
  objects only. The earlier workflow ran triage and a fast score from the pull request's own checkout,
  after a job that could not pass without bubblewrap; it had never run. Its entry steps are removed:
  no hosted job scores a pull request's entry. `stark-pr-gate.yml` keeps the harness tests, also
  on pushes to main, and a quick Lean check (`verify-lean-gate.sh --quick`: banned tokens, shipped bytes,
  soundness build). The full Lean gate was stopped on the hosted runner during the `formal/cashvm` build (28 of 105
  steps, 2026-12-25), so it is run locally.
- **`stark/AGENTS.md`**: `pnpm stark:export` writes the table of today's smallest entries. It had been
  edited by hand and was ten days behind. A test compares it with the results.
- **`research/TRIED.md`** is now the only list of parked ideas. The seven `GRV-` items of `AGENTS.md` moved
  there. Several were labelled as measured but are sizes calculated from measured operation costs.
