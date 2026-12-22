# Circle STARK shielded-pool verifier: chained standard transactions

Status: research submission, unranked. This is not a fixed-proof M1 Plonky3 entry. It verifies a Circle FRI v12 shielded-pool statement with a SHA-256 note-auth AIR in the Script lock.

## Result

19 standard-sized Chipnet transactions, all confirmed from height 385754 through 385763. Total serialized size: **1,318,453 bytes** (~1.32 MB). Largest transaction: **87,158 bytes** (the pay hop); every tape hop is at most 74,670 bytes and every hop is below the 100,000-byte standard relay limit.

- genesis: `d06e65057d95bdaeb6d753642c5c9178752e1fca7e988ba19d669cc682ebda46`
- prep: `888fcdff4027064f347303c93f322a3b57cf08078b826cf061d2f53424e0415c`
- tape funder: `53b49664470bf862c302c3779abf9f9773c4e52e547ff34090ce704519a24d6c`
- tape kernels: `72e582ee96801ac9da1f35150fdbde17afd541bc73b1bf64fb41bcb8c5fafad7`
- kernels: `97732bc50dc9c744ea8837ecb1dd62914c511121e9812d45a2966b100389c70a`
- pay hop: `104e7814deab16445757c817847a43da8edd805af5f77a4b0be1a68f12d44f40`

| Hop | Role | Bytes | Confirmed height | Txid |
|---:|---|---:|---:|---|
| 0 | tape | 74,670 | 385754 | `716587a34654105eacc7b445e3e60b5929411f7c4c7b59dff6dba53fe25a622a` |
| 1 | tape | 74,645 | 385754 | `2bc50a98e33445fb3b167fe29a36aa27eb1dd411f9e9a68e7e7af2a5d24472c6` |
| 2 | tape | 74,664 | 385755 | `9844be5085978b1dbed905fd5d54aedf4ad66483aa8f0bd84c49239c08df553a` |
| 3 | tape | 67,154 | 385755 | `d2fbb8f839d1b6dc292b5fbb4dc693f97e8098c54aab15bedf9562406d48f771` |
| 4 | tape | 67,153 | 385756 | `b4f9618623e7a8b48fc9f58d8f2f1d616bff3e02900ff171b20485005fadff49` |
| 5 | tape | 67,153 | 385756 | `aee88da30166dc31068f24f0bc9e166eeeab25f18fc665b8bafa123e1f9376ee` |
| 6 | tape | 67,153 | 385757 | `23aabab0579de95a80a3fd19258d9f1af7890b3fd7a82b0bc97fbd6cd0ccc92f` |
| 7 | tape | 67,153 | 385757 | `daa5db2ce377e256f242248501d4c156d8acc84ac9ecc03bee6aebb30a9a1050` |
| 8 | tape | 67,155 | 385758 | `432f57324ab6a7adac2413f47c3480a2dfcfc9b309ff1c29962ed73e05bc834c` |
| 9 | tape | 67,155 | 385758 | `218341d8d18b2af27961a194d7f10bc3b1bc1200b2dd99636855d02824ba7bc1` |
| 10 | tape | 67,155 | 385759 | `e3e9e458fc378a2191c12e691dd60896dc35bfcc843d4226e138367e927d93e1` |
| 11 | tape | 67,155 | 385759 | `2dd12bbb97ded3c6278104b18ce5a451a58b3947f9fda8ca99c776d6ce26cdba` |
| 12 | tape | 67,155 | 385760 | `73fa321534520fda78f371f6976ae76d85e190729a9dee63833bba1765571228` |
| 13 | tape | 67,155 | 385760 | `612243a71c8c0ce2de5649e256343922aa2a3136e23f7da84168bcec2e485720` |
| 14 | tape | 67,155 | 385761 | `b60bc8943edf158d3fcd09260a069a80f0b4d8017154841475521d68ff7e19ae` |
| 15 | tape | 67,155 | 385761 | `337f0ce4da973b45784339b3dfda7acc17cebb52614f64f02ce14541833ab4f0` |
| 16 | tape | 67,155 | 385762 | `1a3d252b63c34982c991c3d9558fca99c0f6e886969ed84284f8d12ba311a6cf` |
| 17 | tape | 67,155 | 385762 | `7e4bf3d95ed509551b758da6398a26d41071212b37fe440699f8006307928a59` |
| 18 | pay | 87,158 | 385763 | `104e7814deab16445757c817847a43da8edd805af5f77a4b0be1a68f12d44f40` |

## Verifier

The chained form runs the same full-soundness checks as the single-tx form, with the 36 FRI query orbits split across 18 tape hops (2 queries per hop) and a standard pay hop carrying the remaining completeness kernels. Full-soundness repair and review are at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1.

Parameters: base field M31, challenge and post-fold field QM31 (~124 bits), trace 64, blowup 16, 36 unique first-fold queries, 20-bit grind, QA/rate 2/16. The common STARK worksheet gives `36 * (log2(16) - 1) + 20 = 128` query/grind bits and a ~124-bit field cap, so the conservative classical figure is **124 bits**. The internal hash is SHA-256 (`OP_SHA256`) throughout the lock.

## Single transaction vs chained form

| Form | Transactions | Serialized bytes | Largest tx | Relay path | Confirmation |
|---|---:|---:|---:|---|---|
| Single-tx B | 1 | 133,481 | 133,481 | Knuth JSON-RPC (non-standard for BCHN) | height 385751 |
| Chained C | 19 | 1,318,453 | 87,158 (pay hop) | public Electrum, every hop <= 100,000 B | heights 385754-385763 |

Both forms run the full-soundness checks. The chained form spreads the same 36 FRI query orbits across 18 tape hops (2 queries per hop), with the remaining completeness kernels on the standard pay hop. The single-tx form puts all 36 orbits in one consensus transaction. The trade is 19 relay-safe standard transactions totaling 1.32 MB versus one 133 KB non-standard transaction.

## Relation to Stwo and StarkWare

This uses the same SecureField as Stwo: base field M31 on the circle and challenge/post-fold field QM31 (~124 bits). It uses the same security-accounting shape as Stwo `FriConfig` (`pow_bits + log_blowup * n_queries`): effective rate 1/8, so 36 * 3 + 20 = 128 query/grind bits, capped by the ~124-bit QM31 field. It is not a Starknet/Cairo proof and does not claim smaller proof bytes than StarkWare systems. Stwo targets a general Rust prover/verifier stack on Starknet; this is a BCH Script verifier with SHA-256 (`OP_SHA256`) as the internal hash, chosen because BCH exposes it as a native opcode. The comparison is the security worksheet and field, not marketing byte counts across different chains.

## Prior work

This builds on the earlier ShieldKit Circle STARK work by CyberAshven and toorik2 (the @toorik2 branch of ShieldKit-Circle-STARK: Rust circle-fri-worker split and prover-side Poseidon2-M31/Grain notes), continued and finished at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1. Poseidon2-M31 remains optional prover-side only; SHA-256 is the lock hash.

## Relay and out of band

Single-tx B was accepted by a Knuth 1.10 node under its default policy (Knuth uses consensus-equivalent limits up to 1,000,000 bytes, with the 1 sat/B fee floor and known parent transactions) and confirmed at height 385751. A default BCHN node does not relay a transaction above 100,000 bytes.

For miners that do not run Knuth, the out-of-band route discussed for P2Poolv2 (proposal https://github.com/CyberAshven/BitcoinCash-p2poolv2/issues/194) is a small announcement carrying the txid, claimed fee and size, and expiry. A pool node that finds the fee worthwhile fetches the full transaction, checks it, and may include it in its block template. It changes neither relay policy nor consensus. It is still a draft proposal, not a deployed release. The chained form avoids this route: all 19 hops are below 100,000 bytes and were relayed on public Electrum.

## Limits

- Every hop relays on public Electrum, but the statement and proof format are not the board M1 fixed-proof format, so this is submitted as a research report rather than a ranked row.
- The on-chain Script is the authority; JS `verifyFri` is a lab oracle.
- Not independently audited. Chipnet only.
