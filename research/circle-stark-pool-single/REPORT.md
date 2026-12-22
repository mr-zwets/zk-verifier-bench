# Circle STARK shielded-pool verifier: single consensus transaction

Status: research submission, unranked. This is not a fixed-proof M1 Plonky3 entry. It verifies a different statement and proof format: Circle FRI v12 over M31/QM31 with a SHA-256 note-auth AIR in the Script lock.

## Result

One Chipnet transaction, confirmed at height 385751:

- successor txid: `42526d1e389cc0df27306896e2c378e3a9ebdacaeddda0bc07e8b491e158b5d7`
- size: **133,481 bytes** (~133.5 KB)
- compiled measurement for a fresh mix: 134,145 bytes (proof 90,394 bytes)
- broadcast path: Knuth 1.10 node JSON-RPC, default policy (1 MB consensus limit). Public BCHN nodes treat it as non-standard because it exceeds 100,000 bytes.
- supporting txs: prep `bb41151aee5b3a6bab80641e1b69dd4764c408c1e06ed2f77f76383bf53a1cde`, genesis `db31c2f5669ce142ef515842e23e6751d4a2c55e05b500c01166449f818f0d6b`, kernels `3d795d3576d9352b871ddde727d6d353504df810b9a0ea2a0a2790c4b0bd53db`

This form does **not** pass the 100,000-byte standard gate, so I am not asking for a ranked row. I am submitting it as the single-tx form and asking how you want to list it, for example as a research report or in a separate above-size section. The chained form is submitted separately.

## Single transaction vs chained form

| Form | Transactions | Serialized bytes | Largest tx | Relay path | Confirmation |
|---|---:|---:|---:|---|---|
| Single-tx B | 1 | 133,481 | 133,481 | Knuth JSON-RPC (non-standard for BCHN) | height 385751 |
| Chained C | 19 | 1,318,453 | 87,158 (pay hop) | public Electrum, every hop <= 100,000 B | heights 385754-385763 |

Both forms run the full-soundness checks. The chained form is not a weaker substitute: it spreads the same 36 FRI query orbits across 18 tape hops (2 queries per hop) and puts the remaining completeness kernels on the standard pay hop. The single-tx form puts all 36 orbits in one consensus transaction. The trade is atomicity and 133 KB non-standard delivery versus 19 relay-safe standard transactions totaling 1.32 MB.

## Relation to Stwo and StarkWare

This uses the same SecureField as Stwo: base field M31 on the circle and challenge/post-fold field QM31 (~124 bits). It uses the same security-accounting shape as Stwo `FriConfig` (`pow_bits + log_blowup * n_queries`): effective rate 1/8, so 36 * 3 + 20 = 128 query/grind bits, capped by the ~124-bit QM31 field. It is not a Starknet/Cairo proof and does not claim smaller proof bytes than StarkWare systems. Stwo targets a general Rust prover/verifier stack on Starknet; this is a BCH Script verifier with SHA-256 (`OP_SHA256`) as the internal hash, chosen because BCH exposes it as a native opcode. The comparison is the security worksheet and field, not marketing byte counts across different chains.

## Prior work

This builds on the earlier ShieldKit Circle STARK work by CyberAshven and toorik2 (the @toorik2 branch of ShieldKit-Circle-STARK: Rust circle-fri-worker split and prover-side Poseidon2-M31/Grain notes), continued and finished at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1. Poseidon2-M31 remains optional prover-side only; SHA-256 is the lock hash.

## Relay and out of band

Single-tx B was accepted by a Knuth 1.10 node under its default policy (Knuth uses consensus-equivalent limits up to 1,000,000 bytes, with the 1 sat/B fee floor and known parent transactions) and confirmed at height 385751. A default BCHN node does not relay a transaction above 100,000 bytes.

For miners that do not run Knuth, the out-of-band route discussed for P2Poolv2 (proposal https://github.com/CyberAshven/BitcoinCash-p2poolv2/issues/194) is a small announcement carrying the txid, claimed fee and size, and expiry. A pool node that finds the fee worthwhile fetches the full transaction, checks it, and may include it in its block template. It changes neither relay policy nor consensus. It is still a draft proposal, not a deployed release. The chained form avoids this route: all 19 hops are below 100,000 bytes and were relayed on public Electrum.

## Verifier

The lock verifies the same full-soundness object as the chained form: Circle FRI v12 standard fold on the shifted Laurent code, constant final-layer checks in JS and Script, degree-30 x-coordinate witness mask, exact booleanity quotient, note Merkle/nullifier/amount-auth AIR, commitment and payout binding, and SHA-256 for the internal hash (CashVM `OP_SHA256`).

Parameters: base field M31, challenge and post-fold field QM31 (~124 bits), trace 64, blowup 16, 36 unique first-fold queries, 20-bit grind, QA/rate 2/16. The common STARK worksheet gives `36 * (log2(16) - 1) + 20 = 128` query/grind bits and a ~124-bit field cap, so the conservative classical figure is **124 bits**, above the 100-bit floor and consistent with the Stwo/Starknet `pow_bits + log_blowup * n_queries` convention using effective rate 1/8.

Measured bounds: every unlocking and redeem is <= 10,000 bytes; the transaction is 133,481 bytes. The occupancy A standard form compiles at 94,874 bytes; the single-tx B form is the consensus-size one above.

## Limits

- The on-chain Script is the authority. JS `verifyFri` is a lab oracle.
- The proof is carried in the unlocking, not a fixed baked proof.
- This is a different statement from M1, and the code is under active review at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1.
- Not audited independently. Not mainnet. Chipnet only.
