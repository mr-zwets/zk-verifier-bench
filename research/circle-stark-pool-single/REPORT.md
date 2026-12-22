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

## Verifier

The lock verifies the same full-soundness object as the chained form: Circle FRI v12 standard fold on the shifted Laurent code, constant final-layer checks in JS and Script, degree-30 x-coordinate witness mask, exact booleanity quotient, note Merkle/nullifier/amount-auth AIR, commitment and payout binding, and SHA-256 for the internal hash (CashVM `OP_SHA256`).

Parameters: base field M31, challenge and post-fold field QM31 (~124 bits), trace 64, blowup 16, 36 unique first-fold queries, 20-bit grind, QA/rate 2/16. The common STARK worksheet gives `36 * (log2(16) - 1) + 20 = 128` query/grind bits and a ~124-bit field cap, so the conservative classical figure is **124 bits**, above the 100-bit floor and consistent with the Stwo/Starknet `pow_bits + log_blowup * n_queries` convention using effective rate 1/8.

Measured bounds: every unlocking and redeem is <= 10,000 bytes; the transaction is 133,481 bytes. The occupancy A standard form compiles at 94,874 bytes; the single-tx B form is the consensus-size one above.

## Limits

- The on-chain Script is the authority. JS `verifyFri` is a lab oracle.
- The proof is carried in the unlocking, not a fixed baked proof.
- This is a different statement from M1, and the code is under active review at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1.
- Not audited independently. Not mainnet. Chipnet only.
