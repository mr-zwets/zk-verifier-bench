# Argument for the candidate entry (set B28, layout options P1)

Layout a′ in one transaction, statement M1 "private spend", ROOT of the benchmark tree T0. Board
`private-spend.fixed-proof.bch-2026.128`. Parameter set
`Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` ("B28"). Layout options
`ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50` ("P1").

**Status: unreviewed** in the sense of `stark/RULES.md` §8, like the baseline. The argument exists, has an
owner table and was reviewed inside the project only. This entry is the baseline `layout-a-1tx-cap5` with
the differences listed in `stark/plonky3-batch/CANDIDATE.md` of bch-zk-verifiers (branch
`wip/stark-candidate`). For the parts that did not change, the baseline's argument (`SOUNDNESS-T8.md`,
internal review only) applies. Every changed part is argued in `stark/plonky3-batch/SOUNDNESS-T8-ADDENDUM-1.md`,
which one reader who did not write it checked against the generated code (its §13, 2026-12-09) and a second
reader checked again on the deployed bytes with independent tools (its §14, 2026-12-09). Nobody
independent of the project has read it. Do not read a passing score as soundness. This file is
written by `layout-x/export-entry-x.mjs` from `onchain/layout-x/entry/ARGUMENT.md`.

## 1. Claim

The baseline's claim: if the verdict transaction is accepted, M1 holds for (ROOT of T0, NF, CTX of the
transaction's outputs), except with error 2^-λ. For B28 the calculator gives λ_IOP 128.52 (query round
binding; ali 171.94, deep 149.17, batch 133.83, fold1 128.56, query 128.52), λ 128, strict digest
127.21. **Calculated, not proved**, and resting on the powers-batching proof (internally reviewed only).

## 2. The entry in short

One transaction with 10 inputs, every one locked by the same bare script R.

| input | role | difference from the baseline |
|---|---|---|
| 0 | HEAD | also evaluates constraints [23, 53) itself (`hpart`); reads PER from input 1 instead of computing the periodic columns (`pub`) |
| 1 | CODE 1 | evaluates constraints [0, 16); computes the periodic columns in the Lagrange basis (`per`) and requires its PER push to equal them byte for byte (`pub`) |
| 2 | CODE 2 | evaluates constraints [16, 23); reads PER from input 1 (`pub`) |
| 3 | FIN | 18 queries instead of 24 (table of 294 B) |
| 4 to 9 | QRY | three queries each (6 inputs instead of 8); the path item is cut into one piece per tree (`ptree`); rate 2^-12, so paths are 3 levels longer |

The function table is compacted (`compact=prof`: outlining and renumbering, machine-checked to expand
back to the uncompacted table byte for byte on every build). The constraint program is pushed in
75-byte chunks (`dagChunk`).

## 3. Where each part of the argument is

| change | argument | state |
|---|---|---|
| parameters (rate, queries, PoW bits) | addendum §2 (T8 §5 lemmas at B28's shape, numbers recomputed) | internal review |
| proof of work, non-amortization (RULES §7) | addendum §3 (Lemma P, random-oracle model; T8 §3's grinding rule) | internal review; the per-round rule is ethSTARK documentation 1.2 (ePrint 2021/582), Theorems 6 and 8, read in full; counted in oracle queries |
| `dagChunk`, `ptree` | SOUNDNESS-T8 §7 rows V and Q7 (same bytes, same order); addendum §7 | internal review |
| `hpart` (three ranges) | addendum §7, Lemma 9′ (replaces T8 Lemma 9 for this entry) | internal review |
| `compact=prof` | addendum §4, Lemma C (OP_INVOKE of straight-line helpers; byte-exact inverse on every build; `inline-check.mjs`: every computed-call target inlines to the same bytes with and without it) | internal review; libauth semantics. The bench's node check runs the scored transactions on stock BCHN (`node-check.json` next to this file, when it was run for this version) |
| `per` | addendum §5, Lemma L (Lagrange identity, exact for every ζ; slot bound) | internal review |
| `pub` (new cross-input value PER, owner CODE 1) | addendum §6, Lemma PER | internal review |
| owner table | SOUNDNESS-T8 §7 column a′ with addendum §9 | internal review |

RULES §8: item 1 (`export-entry-x.mjs --check`) done; items 2 and 3 written, internal review (above);
item 4 not needed (one transaction); item 5 below (size closed, op-cost measured only); item 6 (an
independent reviewer) missing; item 7: the promotion set is missing, the stock-BCHN run of the scored
runs is the bench's `pnpm stark:node-check`.

What the bench's gates add, and what they do not. Besides blind edits, the scorer gives the entry
defective proofs of true statements that the pinned prover makes with one deviation each (bench RULES
§6): a changed trace cell (three cells), a PoW witness that is not ground at each of the three sites,
a wrong folding challenge and a wrong batching challenge on the prover's side. Each has a consistent
transcript, so only one check rejects it. This entry rejects all of them. That is evidence that the
constraint check at ζ, the three PoW checks, the comparison with the final polynomial and the binding
of the reduced opening are in the deployed bytes. It is not an argument: range checks and single
constraints are not covered by these vectors, and the argument above is what review reads.

## 4. Bounds

- **Size: fixed.** Every push has a fixed length. The transaction is 82,502 B plus the serialized
  outputs (82,536 B for one P2PKH output, 82,616 B for output profile 3).
- **Op-cost: measured, not bounded.** Worst input over the 40 scored runs: CODE 2 at 90.58 %.
  QRY inputs 80.5 to 80.9 %. No argument shows that no honest proof passes 100 %. HEAD serializes the
  outputs for CTX and fits about 105 P2PKH outputs (estimate, addendum §8.3; the baseline about 207).
- **Hash iterations:** at most 656 per input (a QRY input), of 4,757 allowed.

## 5. Assumptions and not covered

As in the baseline entry's ARGUMENT.md §4 and §8 (random oracle, collision resistance, powers
batching, DEEP-ALI front end, simulation extractability, replay not prevented, proof lanes not
range-checked). In addition: OP_INVOKE semantics were argued on libauth's implementation. The bench's
node check replays the scored runs on stock BCHN; it shows agreement on those transactions, not on
every script, and op-cost only by acceptance.
