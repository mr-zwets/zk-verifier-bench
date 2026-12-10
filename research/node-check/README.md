# Node check: research verifiers on stock BCHN 29.1.0 (Track 8a, draft)

Branch `wip/node-check`. Date 2026-10-30. Research, not a leaderboard change.

This closes the "no BCHN node run" caveat of the PLONK/KZG report (research/plonk-kzg/REPORT.md, "No BCHN node run")
and the STARK report (research/pq-stark/REPORT.md §8, "No BCHN timing was measured"), for today's consensus rules only:
every input ≤ 10,000 B unlocking, every tx ≤ 100,000 B.

## Method

- **Engine.** Stock BCHN v29.1.0 (`~/BCH-infra/bitcoin-cash-node-29.1.0/bin`), regtest, a fresh datadir per run under
  `work/node-check/bchn-<NAME>`, localhost only (`rpcbind`/`rpcallowip` 127.0.0.1, `listen=0`, `connect=0`). Node
  pinned to CPU 9, driver to CPU 7, `nice`, `GOMAXPROCS=4`, one job at a time. Every node was stopped afterwards.
- **Rig.** Track 1's BCHN rig (`research/opcost-timing/bchn/rig.ts`, imported unchanged): the rig builds every block,
  K copies of a workload tx go into one block, `validateblocktemplate` runs 11 times and the "Verify N txins" bench
  line is parsed, then `submitblock`. `node.sh` here is a copy of Track 1's with one addition, `POLICY=1`, which sets
  `acceptnonstdtxn=0`. Track 1's files are not modified.
- **Extensions (`nc.ts`).**
  - Workloads may carry CashTokens. An NFT faucet is a minting baton created by a genesis that spends
    coinbase(height 1):0, so the category is known before the node starts. The STARK redeems are rebuilt with that
    category. It has the same length, so the plans, sizes and pads are identical to REPORT §6.
  - Op-cost per input is recorded in both libauth modes (consensus: hash iteration cost 64; standard: 192), plus the
    exporter's OP_DEFINE body bytes.
  - **Policy mode:** a separate fresh node with `acceptnonstdtxn=0` and the default relay policy. The source outputs
    are funded in a mined block, then `testmempoolaccept` runs on each workload tx. Multi-tx STARK plans are replayed
    as the real chain: tx k ≥ 1 spends the thread NFT that the mined tx0 created. Each tx is mined after the test, so
    every parent was confirmed. Acceptance with unconfirmed parents (a mempool chain) is tested separately, see
    "Unconfirmed chains" below.
- **Workloads.**
  - `export-plonk.mjs` (bch-zk-verifiers main 3af2ad8, `research/plonk-kzg/verifier`, chain.mjs/chaintest.mjs
    logic): per circuit, the 5 valid proofs, 8 tampered proofs spread over the list, 12 chain manipulations, and 4
    OP_DEFINE probes.
  - `export-stark.mjs` (`stark/plonky3-uni/verifier`, gradeA logic): every tx of the plan, plus 12–15 rejection
    cases: prover tamper cases, witness manipulations and thread cases.
  - Reference: `builtin:sound-native` from bench main, i.e. the BN254 leader for today's rules and the BLS12-381
    sound-native chain.
- Runs:
  - `raw/nc1-*`: full timing run (195 workloads) and policy run (57).
  - `raw/nc3-m2-*`: unconfirmed-chain run (mempool mode), see "Unconfirmed chains".
  - `raw/nc2-*`: a second fresh timing node, the valid workloads (41 txs) plus 4 `manip:extra foreign input` rejects, 45 in all. **Run 2 is the timing reference**, because
    run 1's merkle16 reps were noisy (spread up to 52%). Run 2 / run 1 per-tx medians: 0.87–1.01. The verdicts are
    identical. Run 2 was started by hand on node `nc2-t` with the same workload files as run 1 (not via `run.sh`), so
    `raw/nc2-env.txt` holds only the node line and load averages.

Reproduce: run `export-*.mjs` into `work/node-check/data` (category: `npx tsx nc.ts category`), then
`run.sh NAME 9 7 11`, then `node summarize.mjs raw/NAME-timing.jsonl raw/NAME-policy.jsonl`.

## Results

| workload | valid accepted BCHN / libauth | rejections BCHN / libauth | tx B | BCHN Verify ms per tx (run 2) | ns / op-cost | worst input op/budget: libauth cons / + DEFINE / libauth std + DEFINE | testmempoolaccept (acceptnonstdtxn=0) |
|---|---|---|--:|--:|--:|---|---|
| PLONK mul2 (10 in, 1 tx) | 5/5 / 5/5 | 20/20 / 20/20 | 82,888–83,171 | 10.65–10.72 | 0.169 | 98.05 / 98.58 / 99.20% | 5/5 allowed |
| PLONK merkle16 | 5/5 / 5/5 | 20/20 / 20/20 | 85,019–85,187 | 10.88–10.96 | 0.168 | 98.91 / 99.41 / **100.00%** | 5/5 allowed |
| PLONK range64 (BSB22) | 5/5 / 5/5 | 20/20 / 20/20 | 88,909–89,150 | 11.59–11.68 | 0.168 | 98.59 / 99.09 / 99.59% | 5/5 allowed |
| PLONK merkle16rc (BSB22) | 5/5 / 5/5 | 20/20 / 20/20 | 89,181–89,514 | 11.61–11.70 | 0.168 | 98.28 / 98.79 / 99.31% | 5/5 allowed |
| STARK mimc-S128-0 (2 tx, 9+8 in) | 2/2 / 2/2 | 14/14 / 14/14 | 65,350 + 58,102 | 8.21 + 7.10 = 15.3 | 0.238 | 84.79 / 85.10 / 86.53% | 2/2 allowed (tx1 chained) |
| STARK mimc-S100b-0 (1 tx, 12 in) | 1/1 / 1/1 | 12/12 / 12/12 | 83,515 | 11.40 | 0.241 | 92.04 / 92.48 / 94.00% | 1/1 allowed |
| STARK fib-S100z-zkmin-0 (2 tx, 13+12 in) | 2/2 / 2/2 | 15/15 / 15/15 | 71,142 + 65,414 | 12.61 + 11.42 = 24.0 | 0.300 | 91.90 / 92.44 / 94.00% | 2/2 allowed (tx1 chained) |
| STARK fib-S128z-zkmin-0 (3 tx, 12+12+11 in) | 3/3 / 3/3 | 15/15 / 15/15 | 80,591 + 80,331 + 73,631 | 12.05 + 11.99 + 10.66 = 34.7 | 0.263 | 92.05 / 92.50 / 94.00% | 3/3 allowed (tx1, tx2 chained) |
| Reference: BN254 sound-native (3 in) | 5/5 / 5/5 | 1/1 / 1/1 | 27,026–28,082 | 3.42–3.51 | 0.169–0.173 | 93.54 / 93.54 / 94.00% | min relay fee not met as built (1,000-sat inputs); 5/5 allowed at 2 sat/B |
| Reference: BLS12-381 sound-native (4 in) | 8/8 / 8/8 | 1/1 / 1/1 | 34,041–37,497 | 2.98–3.14 | 0.121–0.125 | ≤ 93.58 / same / ≤ 93.82% | same: fee only; 8/8 allowed at 2 sat/B |

Notes:
- Ranges are over the valid proofs; "worst input" is the maximum over all inputs of all valid txs.
- Rejections: the BCHN column is the block verdict (`blk-bad-inputs`); `testmempoolaccept` on the timing node gave
  the script error (OP_VERIFY, OP_NUMEQUALVERIFY, ...). The reference rejections show only the fee error, because the
  fee check runs first.
- PLONK verification costs about 3.0–3.4× the BN254 leader on BCHN: 10.7–11.7 ms against 3.5 ms. It sits at the same
  0.17 ns per op-cost unit. STARK runs at 0.24–0.30 ns per op-cost unit, and its whole proof costs 11.4 ms (S100b) to
  34.7 ms (fib-S128z, 3 txs).

### OP_DEFINE accounting (the PLONK report's open question)

- BCHN charges the OP_DEFINE body bytes: block validation counts them on top of consensus op-cost, and mempool
  validation counts them on top of standard op-cost.
- Every PLONK input fits under that accounting:
  - every valid chain is accepted by BCHN block validation;
  - every valid chain is allowed by the policy node, which charges standard op-cost (hash iterations at 192) plus the
    DEFINE bytes.
- merkle16 valid4 has 0.00% margin on that basis, but it fits.
- The four probes per circuit use valid proof 0 with input 9's FILL shrunk, so that the input's budget sits one byte
  (800 op-cost) under, or at, op-cost + DEFINE bytes:

| probe (budget vs libauth op + DEFINE) | libauth consensus | BCHN block | BCHN policy mempool |
|---|---|---|---|
| consensus basis, 1 B under | accept (all 4 circuits) | **reject** (all 4) | reject: VM cost limit exceeded |
| consensus basis, at/over | accept | accept | reject: VM cost limit (standard basis is higher) |
| standard basis, 1 B under | accept | accept | **reject**: VM cost limit exceeded |
| standard basis, at/over | accept | accept | **allowed** |

So BCHN's op-cost equals libauth's plus the executed OP_DEFINE body bytes. It is exact to within one unlocking byte
(800 op-cost) on both bases, in all four circuits. libauth 3.1.0-next.8 alone would accept txs that BCHN rejects. The
reports' "BCHN-adjusted" model is right and necessary.

## Unconfirmed chains (mempool mode, 2026-11-01)

Branch `wip/node-check-mempool`. Question: can a user broadcast a multi-transaction STARK chain at once, with
each parent still unconfirmed?

Method: `nc.ts mempool` on a fresh `POLICY=1` node, `nc3-m2` (acceptnonstdtxn=0, default relay policy, listen=0,
connect=0, rpcbind 127.0.0.1). The workload files are the same as run 1 (sha256 prefixes in `raw/nc3-m2-env.txt`).
For each group, the non-chained inputs are funded in one mined block. Then `testmempoolaccept` and
`sendrawtransaction` run on tx0, tx1 (and tx2) in order, with no block in between. Then `generatetoaddress 1` is
called (BCHN's own block assembler), and the block's tx list and the empty mempool are checked. `getblocktemplate`
cannot be used: it refuses with "Bitcoin is not connected!" on a node with connect=0. A first attempt (`nc3-m`) hit
that refusal and was discarded; its sends had also all succeeded. The chain shape is a fan-out: every tx k ≥ 1
spends one thread NFT output of tx0. So fib-S128z has 1 parent and 2 children, and the depth is 2.

| vector | send tx0 | send tx1 (parent unconfirmed) | send tx2 (parent unconfirmed) | mined in 1 block | chain bytes | chain fee (rate) |
|---|---|---|---|---|--:|--:|
| mimc-S128-0 | accepted | accepted | – | yes (block 223: coinbase + 2) | 123,452 | 158,000 sat (1.280 sat/B) |
| fib-S100z-zkmin-0 | accepted | accepted | – | yes (block 225: coinbase + 2) | 136,556 | 238,000 sat (1.743 sat/B) |
| fib-S128z-zkmin-0 | accepted | accepted | accepted | yes (block 227: coinbase + 3) | 234,553 | 327,000 sat (1.394 sat/B) |

- Every per-tx `testmempoolaccept` was `allowed` before its send. Per-tx rates were 1.20–1.80 sat/B. The mempool was
  empty after each block.
- A child submitted before its parent is rejected with `missing-inputs`. Broadcasting means sending in order:
  tx0 first, then its children. Batch `testmempoolaccept` of the whole chain is not available: BCHN answers
  "Array must contain exactly one raw transaction for now".
- **Chain limits did not constrain anything.** BCHN 29.1.0 has no `-limitancestor*`/`-limitdescendant*` options
  (`bitcoind -help -help-debug`). Its `getmempoolentry` has no ancestor or descendant fields, only
  `depends`/`spentby`. No too-long-mempool-chain or ancestor-limit reason appeared. The chains here are at most
  depth 2 with 3 txs, about 235 kB, far below `maxmempool` (320 MB).
- PLONK was not re-run: each chain is a single tx with confirmed inputs, which the policy run above already covers.

Reproduce: `POLICY=1 node.sh start NAME 9`, then
`npx tsx nc.ts mempool --node NAME --src json:<data>/stark-<vector>.json ... --out raw/NAME-mempool.jsonl`, then
`node.sh stop NAME`.

## Discrepancies and findings

1. **libauth vs BCHN, OP_DEFINE.** This is the only discrepancy between the two engines. It is real and is quantified
   above: it is the DEFINE body bytes, 34.7k–38.6k per input for PLONK and 16.2k–24.2k for STARK. Every published
   chain was sized with the adjustment and passes. All 195/195 rows are as expected; the only libauth/BCHN differences are the 4 consensus-basis DEFINE probes,
   which differ by design.
2. **Policy: every valid workload passes `testmempoolaccept` under the default policy.** That covers 20 PLONK txs,
   8 STARK txs including the chained NFT-thread txs, and the reference once fees are paid. No unmodelled rule (P2SH32
   locking, dust on the 1,000-sat token outputs, OP_RETURN, tx size, sigchecks, input standardness) rejected
   anything. "Fits in one standard transaction today" holds on BCHN for the four PLONK circuits and for STARK
   mimc-S100b-0.
3. **Harness fee, not a protocol issue.** The bench's sound-native vectors (and Track 1's `builtin:sound-native`)
   spend 1,000-sat inputs into a 1,000-sat OP_RETURN, which is 0.07–0.09 sat/B. The default relay rejects this with
   `66: min relay fee not met`. With the source values raised to pay 2 sat/B, all 13 are allowed, so the scripts do
   not read input values. The PLONK (12 sat/B) and STARK (1.2–1.8 sat/B) exports already pay the fee.
4. **Rig caveat for the record.** On a node with `acceptnonstdtxn=1`, BCHN does not set `SCRIPT_VM_LIMITS_STANDARD`
   for the mempool (validation.cpp around line 1590 in BCHN master abd433a, checked in a local clone with no v29.1.0 tag; the flag
   needs `fRequireStandard`; the run data agrees). The standard op-cost and hash limits are then
   only checked on a `POLICY=1` node. Track 1's mempool reasons are therefore relaxed-standard. This does not affect
   its block timings.
5. BCHN labels standard-only VM-cost failures `mandatory-script-verify-flag-failed (VM cost limit exceeded)` even when
   the tx is consensus-valid (the consensus-over probes were mined). This is only a label.

## Not covered

- Only today's rules. One-100 KB-input layouts and bch-spec cannot run on BCHN today. The other STARK rows in REPORT §6 (P100, P128,
  S128b, mimc-P128-zkmin) were not asked for and were not run.
- Rejections are a sample of the existing tamper and manipulation vectors: 8 + 12 per PLONK circuit, 12–15 per STARK
  vector. The full libauth suites are not re-run on BCHN. No new attacks were constructed.
- The funding transactions themselves (the creation of the P2SH32 and token source outputs) were mined directly and
  not policy-tested.
- The workload JSON files (about 30 MB) are not committed. The first 16 hex characters of their sha256 are in `raw/nc1-env.txt`, and the
  exporters regenerate them deterministically.

## Track 8 (STARK M1)

Branch `wip/node-check-t8`. Date 2026-11-01. Question: does the Track 8 a′ verifier (Plonky3 batch-STARK proof of
post-quantum ZK Merkle membership plus a nullifier, 128 bits; REPORT §T8.4) run on stock BCHN 29.1.0 as graded?
The two plans are 1 tx / 12 inputs / 98,690 B, and 2 txs of 91,059 + 40,497 B linked by an NFT thread.

**Workloads.** `export-stark-t8.mjs` (bch-zk-verifiers main 2d96adc) imports Track 8's own `onchain/` code: the
`layouta.mjs` spend and the `grade-a.mjs` plans. It also uses Track 8's libauth, unpatched 3.1.0-next.8. It covers
all **24** M1 statements, using the cached cap-5 proofs in `work/stark-usable/cache/s7/vec`. Proofs 0–2 are
byte-identical to the committed `prover/vectors/S7`. Nothing was re-proved.
- **Assertions.** For every statement and plan, the exporter checks the graded build against
  `results/grade-a.json`. Each transaction's size must be 98,690, or 91,059 and 40,497. Each input's unlocking
  length and libauth standard op-cost must be equal, and every input must be accepted.
- **1tx.** This plan has no token, so it is exported exactly as graded. The node uses only real outpoints.
- **2tx.** The thread NFT's category must be a real genesis outpoint. The plan is therefore rebuilt with the node
  faucet's category, which is 32 bytes inside the code. This changes no size and no per-input op-cost (0
  differences). `programA`'s cache does not key on the category, so the exporter passes a distinct `gen` option.
- **Reject sample** (statements 0 and 23, both plans; 106 cases, test-a.mjs families):
  - 9 prover tampers (S3 families cap, ood, random, pow, final, row, salt, sibling, fri_value) and NF + 1;
  - tx output − 1 sat (CTX differs);
  - script ROOT + 1;
  - constants: FIN TBL, ACC₁ + 1 with ACC₂ compensated, NF lane;
  - inputs: OOD, QRY hint, path, missing query;
  - graph: code blob byte, QRY input order, foreign locking;
  - mix: a QRY input from another statement, tx1 replayed from another statement;
  - 2tx thread cases: foreign-G NFT, mutable NFT, no NFT, a tx0 QRY in tx1, baton not returned, NFT minted mutable.

  Each case is the first transaction that Track 8's libauth consensus VM rejects.

**Runs** (`run-t8.sh nc4 9 7 11`; node on CPU 9, driver on CPU 7, nice, GOMAXPROCS=4). There were three fresh nodes,
each stopped afterwards: `nc4-t` (timing), `nc4-p` (POLICY=1, testmempoolaccept; tx1 spends the mined tx0's NFT) and
`nc4-m` (POLICY=1, mempool mode). Raw data: `raw/nc4-*`; the full table is in `raw/nc4-summary.md`, from
`summarize-t8.mjs`.
- **DEFINE accounting.** Bench's libauth is now patched to charge OP_DEFINE bodies. `nc.ts` detects this with a
  probe and no longer adds the DEFINE bytes again in that case. Track 8 itself still uses unpatched libauth plus
  `defineBytes`: 36,844 B in 1tx, 37,622 B in 2tx.

| plan | valid: BCHN / libauth (bench) / libauth (T8) | rejections: BCHN / libauth (bench) / libauth (T8) | Verify ms per tx (median, K copies) | ns / op-cost | worst input op/budget: bench libauth cons / std (incl. DEFINE) ; T8 std alone / + DEFINE | testmempoolaccept (acceptnonstdtxn=0) |
|---|---|---|--:|--:|---|---|
| a′ 1 tx (12 in, 98,690 B) | 24/24 / 24/24 / 24/24 | 46/46 / 46/46 / 46/46 | 16.64–17.00 | 0.264–0.269 | 89.69 / **91.01%** ; 90.45 / 91.01% | **24/24 allowed** (1.24 sat/B as exported) |
| a′ 2 txs (11 + 5 in, 91,059 + 40,497 B) | 48/48 / 48/48 / 48/48 | 60/60 / 60/60 / 60/60 | 15.32–15.57 + 2.85–2.93 = 18.20–18.47 | 0.268–0.278 | 89.77 / **91.10%** ; 90.54 / 91.10% | 48/48 allowed (2.31 / 2.74 sat/B), tx1 chained on mined tx0 |

- **Op-cost.** On all 672 valid inputs, bench's patched libauth op-cost equals Track 8's libauth op-cost plus
  `defineBytes`, exactly, on both bases. The patch and Track 8's "BCHN-adjusted" figure agree.
- **Binding input.** The worst input is QRY in both plans, at 90.67–91.10% of its budget on the standard basis. Other
  roles: HEAD 25%, CODE1/2 73/67%, FIN 72%. In 2tx, tx1 re-runs HEAD/CODE at 10% and 3%.
- **Rejections.**
  - All 106 got BCHN block verdict `blk-bad-inputs`.
  - On the timing node, `testmempoolaccept` gave script errors: `mandatory-script-verify-flag-failed` with
    OP_NUMEQUALVERIFY, OP_EQUALVERIFY, or Invalid OP_SPLIT range (tx1 without the NFT).
  - No rejection came from size, token or fee rules.
- **Mempool mode (2tx).** For all 24 statements, tx0 and then tx1 were sent with tx0 unconfirmed:
  - `testmempoolaccept` allowed both, and both were accepted into the mempool;
  - BCHN's own assembler mined both in one block, and the mempool was empty afterwards;
  - tx1 sent first is rejected with `missing-inputs`;
  - the chain is 131,556 B at 2.44 sat/B.
- **Policy.** No unmodelled relay rule rejected anything. The 118 B P2S locking on every input, 12 non-P2SH inputs of
  6.4–9.5 KB, the 5,000-sat token outputs and the 98,690 B transaction all pass. **"M1 in one standard transaction
  today" holds on BCHN 29.1.0**, for all 24 statements.

Not covered:
- Only cached proofs were used; the prover was not re-run.
- Rejections are a sample of 2 statements, not the 3,765 / 4,181-case sweeps.
- Encoder-only (malformed) tamper cases are skipped, as in test-a.mjs.
- The "NFT of another category", "extra input" (the transaction would exceed 100,000 B) and VK-variant families
  were not run.
- 2tx ran with the node's category, not Track 8's test constant.
- The funding transactions were mined directly and were not policy-tested.
- The workload JSON (30 MB, `work/node-check3/data/t8`) is not committed. The first 16 hex characters of each file's
  sha256 are in `raw/nc4-env.txt`.

Reproduce: `npx tsx nc.ts category` gives CAT. Then
`G16=<g16 checkout> node export-stark-t8.mjs --cat CAT --out <data>/t8 --rej 0,23 <s7 vec>/*.json`, then
`DATA=<data>/t8 run-t8.sh NAME 9 7 11`, then `node summarize-t8.mjs <data>/t8 raw/NAME > raw/NAME-summary.md`.

## Track 11: real SP1 v5 and RISC Zero keys on the BN254 sound-native verifier (2026-11-03)

Branch `wip/real-keys`. Research, not a leaderboard change. The verifier, sources, tests and covenant binding are
documented in bch-zk-verifiers `chunked/bn254/real-keys/README.md` (branch `wip/real-keys`, 8095777 at the time of
the runs).

- `export-realkeys.mjs` (`G16=<checkout> node export-realkeys.mjs <dir> sp1-v5|risc0`) writes per key: every
  published fixture (plain verifier), every red-team run of the public-input, proof-point and staple kinds (patches of
  fixture 0's transaction), and the covenant build's control and rejections (output 0 = `OP_RETURN <PV>`).
  libauth (patched, BCHN DEFINE accounting) must agree with each `expect`, both modes, or the export aborts.
- `run-t11.sh NAME 9 7 11`: run.sh with these sources plus `builtin:sound-native` as the reference.
- Runs: `raw/t11a-*` (timing node + POLICY=1 node, 148 workloads + the reference), `raw/t11b-*` (a second fresh
  timing node, the valid workloads only, because run 1's RISC Zero median was noisy; load average 5–11 from other
  processes during both runs). `raw/t11c-*` (fix round, bch-zk-verifiers 8a9fa1c, quiet machine, load average
  about 2.3): timing node + POLICY=1 node, fresh, 152 workloads (6 valid, 146 rejections). These add each key's
  false-statement run with GT-GLS digits and walk recomputed (fails at the final identity) and each key's covenant
  pinned to another program. Both nodes were stopped.

| workload | tx B | BCHN block | testmempoolaccept (acceptnonstdtxn=0) | Verify ms/tx (run 2) | worst input std + DEFINE |
|---|--:|---|---|--:|--:|
| SP1 v5, 3 published proofs | 27,518–27,553 | 3/3 accept | 3/3 allowed (POLICY=1 node) | 3.48–3.69 (t11c: 3.49–3.50) | 94.00% |
| SP1 v5 covenant control | 27,608 | accept | allowed | 3.50 | 93.99% |
| RISC Zero V5_0 test receipt | 27,551 | accept | allowed | 3.50 | 93.99% |
| RISC Zero covenant control | 27,631 | accept | allowed | 3.48 | 94.00% |
| rejections (SP1 v5 / RISC Zero) | – | t11a: 70/70, 72/72; t11c: 72/72, 74/74 rejected (`blk-bad-inputs`) | not sent to the POLICY=1 node, which runs only consensus-valid workloads. The **timing node's** (acceptnonstdtxn=1) testmempoolaccept gives `mandatory-script-verify-flag-failed` for each. These are consensus script failures, so policy does not change the verdict. | – | – |

Verdicts: BCHN = libauth on every workload (t11a and t11c: none not as expected, no errors).
t11c's new runs on BCHN: each false-statement run fails with `finished with a false/empty top stack element` (role
2's cleanup), and each wrong-program covenant fails with `OP_NUMEQUALVERIFY` (role 2's covenant). Both agree with
libauth. Verify time and op-cost margins
equal the reference build (3.44–3.53 ms, 94.2%), as expected: the code is the same up to VK constants.

## Track 12: program-pinned covenant template (SP1 v5 / RISC Zero) on the BN254 sound-native verifier (2026-11-03)

Branch `wip/pinned-template`. Research, not a leaderboard change. The template, its tests and the honest scope are in
bch-zk-verifiers `chunked/bn254/pinned/README.md` (branch `wip/pinned-template`). **No real SP1 / RISC Zero proof
of the template statement exists.** The accept path uses test-key proofs of the exact statement, minted with the
published trapdoor of the densless fixture VK. Real keys give rejection runs, plus re-randomized real proofs on the
plain core as positive controls.

- `export-pinned.mjs` (`G16=<checkout> node export-pinned.mjs <dir> test|sp1-v5|risc0|risc0-v3`) reads
  `<key>.pinned.report.json`, re-checks every run with libauth (patched, both modes) against its expectation, and
  writes `pinned-<key>.json`. Inputs are funded at 200,000 sat each, so that every rejection run balances and reaches
  the script. The 2 token-output runs are libauth-only and not exported.
- `run-t12.sh NAME 9 7 11`: run.sh with these sources plus `builtin:sound-native` as the reference.
- Runs: `raw/t12a-*` (bch-zk-verifiers c2894d3, inputs funded at 100,000 sat: 88 pinned workloads, all as expected;
  the 2 duplicated-payout runs failed `bad-txns-in-belowout` before the script) and `raw/t12b-*` (043d1b7, 200,000 sat,
  adds `risc0-v3`). Both use a fresh timing node and a fresh POLICY=1 node, both stopped; load average 0.5–1.3.
- **Current run: `raw/t12c-*`** (bch-zk-verifiers a7edd02, the review fix round: role 2 rejects outputs paying the
  covenant's own locking, plus self-payment and input-mixing rejection runs). Fresh timing and POLICY=1 nodes, both
  stopped; load average 0.6–2.0. **108 pinned workloads, all as expected, BCHN = libauth on every one.**

| workload (`t12c`) | n | BCHN block | testmempoolaccept (POLICY=1) | Verify ms/tx | worst input std + DEFINE |
|---|--:|---|---|--:|--:|
| SP1 template controls (test key): exact statement (27,604 B), 1 output (27,634 B), re-randomized proof (27,609 B) | 3 | accept | 3/3 allowed | 3.487–3.503 | 93.99–94.00% |
| RISC Zero template controls (test key) (27,692–27,738 B) | 3 | accept | 3/3 allowed | 3.471–3.479 | 93.97–94.00% |
| real proofs re-randomized, plain core (sp1-v5 silvana-add, risc0 V5_0, risc0-v3 V3_0) | 3 | accept | 3/3 allowed | 3.470–3.475 | 94.00% |
| test-key rejections | 84 | 84/84 rejected (`blk-bad-inputs`) | timing node: `mandatory-script-verify-flag-failed` (57 NUMEQUALVERIFY: covenant + GRAPH input count; 7 OP_VERIFY statement range; 4 OP_VERIFY self-payment guard; 12 EQUALVERIFY mixed spends; 2 OP_SPLIT + 2 EQUALVERIFY permuted inputs) | – | – |
| real-key rejections (real proofs under the template) | 15 | 15/15 rejected (`blk-bad-inputs`, NUMEQUALVERIFY at the covenant) | – | – | – |
| reference: bn-native-sound | 1 | accept | fee only; allowed at 2 sat/B | 3.481 | 94.20% |

Earlier run on the pre-fix build:

`t12b` (pre-fix build, superseded by `t12c`): **92 pinned workloads, all as expected, BCHN = libauth on every one.**

| workload | n | BCHN block | testmempoolaccept (POLICY=1) | Verify ms/tx | worst input std + DEFINE |
|---|--:|---|---|--:|--:|
| SP1 template controls (test key): exact statement (27,595 B), 1 output (27,622 B), re-randomized proof (27,598 B) | 3 | accept | 3/3 allowed | 3.475–3.486 | 94.00% |
| RISC Zero template controls (test key) (27,678–27,722 B) | 3 | accept | 3/3 allowed | 3.472–3.480 | 93.95–93.99% |
| real proofs re-randomized, plain core (sp1-v5 silvana-add, risc0 V5_0, risc0-v3 V3_0) | 3 | accept | 3/3 allowed | 3.459–3.475 | 94.00% |
| test-key rejections | 68 | 68/68 rejected (`blk-bad-inputs`) | timing node: `mandatory-script-verify-flag-failed` (53 NUMEQUALVERIFY at the covenant, 4 NUMEQUALVERIFY input count, 7 OP_VERIFY statement range, 2 OP_SPLIT + 2 EQUALVERIFY permuted inputs) | – | – |
| real-key rejections (real proofs under the template) | 15 | 15/15 rejected (`blk-bad-inputs`, NUMEQUALVERIFY at the covenant) | – | – | – |
| reference: bn-native-sound | 1 | accept | fee only; allowed at 2 sat/B | 3.476 | 94.20% |

## Track 10 optimized: 4-tx and 1-tx (2026-11-04)

Branch `wip/nc-t10opt`. Research, not a leaderboard change. This puts the Track 10 G2 bridge stand-in (a ZisK-sized
STARK, 43 queries, proof 224,814 B; not reviewed for soundness, see research/pq-wrap/REPORT.md) on a stock BCHN
node. It uses the optimized layout a′ (`--nc 3 --opt sib,lad,state,cap=3`). The libauth figures in
research/limits-table become node measurements here.

**Setup.** BCHN v29.1.0-b31ed10b4 (stock binaries), local regtest, started only by `node.sh`. The machine is an
AMD Ryzen 9 7900, Linux 7.2.15, governor `performance`. Node pinned to CPU 9 with `par=1`, script and signature
caches 0. Driver on CPU 7, nice 5. Load average 0.8–1.4. **One machine, one run (`nto1`).** Every number below is
MEASURED (BCHN) unless labelled otherwise.

**Workloads.** `export-t10opt.mjs` imports bch-zk-verifiers `main` b8075c8 `research/pq-wrap/onchain`, from a
detached worktree; main itself was not edited. It runs on the two cached G2 vectors
(`work/t10-gates/cache/g2/vec0`, proofs 0 and 1; nothing re-proved).
- **o4, the standard plan.** `grade-a2.mjs` `planFor`. It is rebuilt with the node faucet's NFT category, as in
  export-g2.mjs. The exporter asserts the same tx sizes, the same OP_DEFINE bytes (R0 49,996, R1 18,317) and the
  same per-input op-cost as the graded build. Result: 4 txs, 57 inputs, 99,491 + 3 × 85,442 = **355,817 B**, as in
  libauth. tx k ≥ 1 spends output k of tx0 (the thread NFT that carries the state).
- **o1, the one-tx plan.** The limits-table scratch generator: `research/limits-table/scratch-gen/grade-lim.mjs`,
  plus its diff against bch-zk-verifiers db1860d (the `vm.mjs` and `gena.mjs` hunks, applied with `patch` to the
  worktree), at U = 10,000 and X = 1,000,000 (consensus only). Result: 1 tx, 48 inputs, **293,514 B**, no thread.
  libauth: every input standard on its own; the whole tx is consensus-valid and fails standard only on size.
- **Reject sample.** On proof 0, as in g2n2:
  - for o4, 32 cases:
    - 9 prover tampers;
    - outputs − 1 sat;
    - ROOT + 1;
    - FIN TBL;
    - NF lane;
    - HEAD OOD;
    - QRY hint;
    - QRY path;
    - 2 pads;
    - CODE blob;
    - QRY order;
    - foreign locking;
    - 2 mix cases;
    - 4 thread cases;
    - plus the opt cases: 3 state (tx1 STATE TBL, library blob, STATE locked to R0) and 2 cap layer (HEAD LAYER,
      tx1 TOP).
  - for o1, 3 cases: fri_value tamper, outputs − 1 sat, QRY hint.

  Each case is the first tx that libauth consensus rejects.
- **Runs.** The command is `run-t10opt.sh nto1 9 7 11`, a copy of run-g2.sh. It starts three fresh nodes and stops
  each one:
  - `nto1-t`: timing node, `acceptnonstdtxn=1`;
  - `nto1-p`: POLICY=1. Each valid tx gets `testmempoolaccept`, then is mined by `submitblock` (rig `Chain.submit`);
  - `nto1-m`: POLICY=1, mempool mode.

  Raw data: `raw/nto1-*`. The workload JSON (11 MB, `work/nc-t10opt/data`) is not committed; sha256 prefixes are in
  `raw/nto1-env.txt`.

**Timing method.** As Track 8a: K copies of one tx go in one block. `validateblocktemplate` runs 11 times, and each
run's BCHN `- Verify N txins` bench line is parsed; ms per tx = median ÷ K. `submitblock` of the same block agrees
within 2%.

| plan, tx | inputs | bytes | BCHN verdict (block) | testmempoolaccept, POLICY=1 | Verify ms per tx (median; K) | ms per input | ns per byte | ns per op-cost | worst input, BCHN-adj. std |
|---|--:|--:|---|---|--:|--:|--:|--:|--:|
| o4 tx0 (HEAD, 3 CODE, FIN, 10 QRY) | 15 | 99,491 | accepted | allowed (2.19 sat/B) | 16.15 / 16.08 (K 4) | 1.08 | 162 | 0.250 | 91.62% |
| o4 tx1–tx3 (STATE, LIB, TOP, 11 QRY), each | 14 | 85,442 | accepted | allowed, chained on tx0 (1.47–1.51 sat/B) | 10.51–10.60 (K 5) | 0.75 | 123–124 | 0.233 | 87.29% |
| **o4 per proof (4 txs)** | 57 | 355,817 | 8/8 accepted | 8/8 allowed | **47.83 / 47.69** | 0.84 | **134** | 0.240 | 91.62% |
| **o1 (1 tx)** | 48 | 293,514 | **accepted (mined by `submitblock`, consensus-valid)** | **rejected: `64: tx-size`** | **48.74 / 48.88 (K 1)** | 1.02 | **166** | 0.236 | 92.78% |
| o4 rejections | – | 85,442–99,491 | 32/32 rejected, `blk-bad-inputs` | timing node: `mandatory-script-verify-flag-failed` (25 EQUALVERIFY, 6 NUMEQUALVERIFY, 1 OP_SPLIT range: tx1 without the NFT) | – | – | – | – | – |
| o1 rejections | – | 293,514 | 3/3 rejected, `blk-bad-inputs` | timing node: `66: min relay fee not met` (the fee check runs before the script) | – | – | – | – | – |

Pairs of numbers are proofs 0 / 1. Other columns are equal for both proofs to the digits shown.

- **Mempool mode (o4), both proofs.**
  - tx0, then tx1–tx3, were sent with tx0 unconfirmed. `testmempoolaccept` allowed each one, and each entered the
    mempool (4 txs, 355,817 B).
  - BCHN's own assembler (`generatetoaddress`) mined all 4 in one block of 355,995 B, and the mempool was empty
    afterwards.
  - tx1 sent alone first is rejected with `missing-inputs`.
  - The chain pays 1.68 sat/B.
- **o1 is non-standard on size alone.** On the POLICY=1 node, `testmempoolaccept` gives
  `"reject-reason": "64: tx-size"`. The same tx in a block (`submitblock`) is accepted on that node and on the
  timing node. Every input passes on its own (≤ 10,000 B, op-cost ≤ 92.78%). It needs a cooperating miner and no
  rule change. As exported it pays only 0.66 sat/B: under a raised standard size it would also fail the 1 sat/B
  relay fee unless funded higher. This is why the three o1 rejections show the fee error, not a script error, on
  `testmempoolaccept`.
- **All 45 workloads behaved as expected; BCHN = libauth on every verdict.** Sizes match libauth to the byte. The
  worst-input op-cost (bench libauth, OP_DEFINE charged) equals the generator's BCHN-adjusted figure: 91.62% (o4)
  and 92.78% (o1).

**Comparison** (all BCHN 29.1.0 on this machine, ms per tx = Verify median ÷ K):

| workload | txs / inputs / bytes | ms per proof | ns per byte | source |
|---|---|--:|--:|---|
| Groth16 BN254 sound-native | 1 / 3 / ~27.6 KB | 3.5 | ~125 | Results table above, t12c |
| Track 8 M1 a′ | 1 / 12 / 98,690 | 16.6–17.0 | ~170 | Track 8 section |
| Track 10 G2 baseline a′ (g2n2) | 7 / 78 / 639,351 | **88.4–89.2** (corrected, see below) | 138–140 | `raw/g2n2-timing.jsonl` |
| **Track 10 G2 opt, 4 txs (o4)** | 4 / 57 / 355,817 | **47.7–47.8** | 134 | this run |
| **Track 10 G2 opt, 1 tx (o1)** | 1 / 48 / 293,514 | **48.7–48.9** | 166 | this run |
| worst 100 KB standard tx today (l0fhm3) | 1 / – / ~100 KB | 97.2 per tx | 972 | research/worst-case-timing |

- **Opt versus baseline.** The optimized layout halves the node time per proof (89 → 48 ms) and the bytes
  (639 → 356 KB).
- **One tx versus four.** The one-tx plan costs the same as the four-tx chain: 48.8 ms against 47.8 ms, +2%. It has
  fewer bytes but more QRY work per input.
- **Against the worst case.** The single 293,514 B tx validates in about half the time of today's worst 100 KB
  standard tx (48.7 against 97.2 ms), at about 1/6 of its cost per byte (166 against 972 ns/B). Per proof, G2 costs
  about 14× Groth16 and about 2.9× Track 8.

**Correction to the earlier G2 timing (g2n2).** research/pq-wrap/REPORT.md says "about 59 ms per transaction, about
414 ms per proof". Those are the Verify medians of the whole K-copy block (K = 4–5), not per transaction. Divided by
K, as `nsPerTx` in `raw/g2n2-timing.jsonl` already records, g2n2 is 11.7–16.4 ms per tx and **88.4 / 89.2 ms per
proof**, at 0.266 ns per op-cost. That is in line with Track 8 (0.264–0.269). The undivided figure would be
1.33 ns per op-cost, which does not fit. The REPORT is not edited on this branch.

Not covered:
- Two proofs of one shape twin; no real ZisK proof.
- The reject sample is not the 286-case libauth sweep.
- The o1 plan was only mined by `submitblock`. No miner policy or block template with `acceptnonstdtxn=1` was tried.
- Funding txs were mined directly.
- One machine; no cross-machine spread.

Leftover datadirs (nodes stopped): `work/nc-t10opt/node/bchn-nto1-{t,p,m}`, about 18 MB each.

Reproduce: `npx tsx nc.ts category` gives CAT. Make a bch-zk-verifiers worktree at main, apply the scratch-gen
diff and add grade-lim.mjs (G16). Then run
`G16=<it> node export-t10opt.mjs --cat CAT --out <data> --cases <g2>/cases0 --rej 0 <g2>/vec0/*.json`, then
`DATA=<data> run-t10opt.sh NAME 9 7 11`.

## STARK board entries: `pnpm stark:node-check` (2026-12-09)

Branch `wip/stark-integrated`. HARNESS-CHANGES task 15: the node check as a command of the STARK harness, for a
scored entry of the board. Code: `src/stark/node-check.ts` and `src/stark/bchn.ts`. Full account, with what differs
from the task text: `stark/DEVIATIONS.md` §22. The files of this directory (`nc.ts`, `node.sh`, the exporters) are
not used by it and are unchanged.

What is the same as above: stock BCHN v29.1.0 from `~/BCH-infra/bitcoin-cash-node-29.1.0/bin` (or `BCHN_BIN`), local
regtest, this machine only, one policy node (`acceptnonstdtxn=0`), blocks built by the driver, script and signature
caches off, `validateblocktemplate` for the timing line.

What is new:
- **One command, one node.** `pnpm stark:node-check <entry-dir>` starts a fresh node in a directory of its own under
  `.cache/stark/node-check/nodes/`, runs, stops the node and removes the directory. No exporter and no workload file:
  the transactions come from the scorer's own code (`run.ts`, `tamper.ts`).
- **The rig's coins are P2PKH** of one fixed key, so the transaction that creates an entry's coins is standard and
  goes through `testmempoolaccept` and `sendrawtransaction` too. The earlier runs mined their funding directly.
- **The node mines.** After `sendrawtransaction`, `generatetoaddress` builds the block from the node's mempool. Block
  connect is tested apart, on a second set of coins, in a block that never saw the mempool.
- **Token statements run as twins**: a statement that pays a token gets the rig's category and a proof of its own.
- **A probe of the policy mode**: a bare locking of 201 B is allowed by `testmempoolaccept`, one of 202 B is refused
  (`scriptpubkey`).

Runs (harness `1c2ca66`, 6 prover threads, under `nice`, load average 2 to 3). Raw data, one JSON line per
transaction sent: `raw/stark-layout-a-1tx-cap5.jsonl`, `raw/stark-b28-p1-1tx-cap5.jsonl`. Result files:
`node-check.json` in each entry directory.

| | baseline `layout-a-1tx-cap5` | candidate `b28-p1-1tx-cap5` |
|---|--:|--:|
| runs of `score.json` replayed | 40 of 40 | 40 of 40 |
| with the scored proof / as token twins | 30 / 10 | 30 / 10 |
| funding transaction allowed and sent | 40 | 40 |
| `testmempoolaccept` allowed, `sendrawtransaction` accepted | 40 | 40 |
| in the block the node assembled | 40 | 40 |
| `validateblocktemplate` and `submitblock` on other coins | 40 | 40 |
| transaction bytes, profiles 0 to 3 | 98,690 / 98,724 / 98,734 / 98,770 | 82,536 / 82,570 / 82,580 / 82,616 |
| sizes equal `score.json` | 40 of 40 | 40 of 40 |
| op-cost and hash iterations equal `score.json` (scored proofs) | 30 of 30 | 30 of 30 |
| worst input, libauth | 91.02 % | 90.58 % |
| fee rate as built | 8.7 to 10.3 sat/B | 10.4 to 12.2 sat/B |
| tampered transactions sent | 91 | 91 |
| refused by relay policy / of them by a failed script | 91 / 89 | 91 / 90 |
| refused as a block / of them by a failed script | 91 / 90 | 91 / 90 |
| libauth against BCHN, verdicts | no difference | no difference |
| BCHN Verify per transaction, median of 5 (range over 40 runs) | 15.88 ms (15.62 to 16.65) | 14.39 ms (14.11 to 14.98) |
| ns per op-cost unit | 0.248 | 0.269 |
| whole command, twins in the cache | 98 s | 85 s |
| the 10 twin proofs, once | 10 s | 110 s |

- The baseline's Verify time is that of Track 8 above (16.64 to 17.00 ms on a pinned core, K copies per block). Here
  it is one transaction per block, one script thread, no core pinned, a machine that was not quiet: read it as about
  16 ms and about 14 ms, not as a benchmark.
- The tampered transactions not refused by a script: an input dropped that carries nearly all the value
  (`bad-txns-in-belowout`, both modes, both entries), and for the baseline an added input that makes the transaction
  107,135 B (`tx-size` in relay policy; the block is refused by the script).
- Each entry was run three times on fresh nodes (harness `acae7cf`, `b02c2b4`, `1c2ca66`): the `node-check.json`
  files differ in the harness commit only. The times above are those of the last run.
- Run again on 2026-12-10 for the entry files whose encoder gives no verdict (`stark/DEVIATIONS.md` §26; scores of
  harness `7affb18`): 40 of 40 runs both ways for both entries, no difference between libauth and BCHN. 98 tampered
  transactions were sent per entry (the sample has had the defective proofs since 2026-12-09) and all were refused;
  by a failed script 96 (relay) and 97 (block) for the baseline, 97 and 97 for the candidate. Worst input 91.01 % and
  90.56 %. Verify median 16.07 ms and 14.30 ms. The raw files and the `node-check.json` files are of this run; the
  table above is the earlier one.

Not covered: plans of more than one transaction; plans with a baked token category; relay between nodes (the node
has no peers); a boundary test of the op-cost budget (the node reports no op-cost: the DEFINE probes above are the
only boundary measurement, on other verifiers); the full tamper sweeps (91 cases
of the 50,000 to 60,000 the scorer runs per entry).
