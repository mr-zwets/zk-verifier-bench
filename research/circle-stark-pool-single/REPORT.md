# Circle STARK pool verifier: single consensus transaction

Status: research submission, unranked. This is not a fixed-proof M1 Plonky3 entry. It verifies a different statement and proof format: Circle FRI v12 over M31/QM31 with a SHA-256 note-auth AIR in the Script lock.

## Result

One Chipnet transaction, confirmed at height 385941:

- successor txid: `816eeffc37aa9c7c990bf5c992d15c7c87d3dda87059366f4b9dc0b1a607e26b`
- size: **131,901 bytes** (~131.9 KB)
- unlocking: 9,378 bytes
- compiled measurement for a fresh mix: 132,000 bytes (proof 90,394 bytes)
- broadcast path: Knuth 1.11.0 node JSON-RPC, default policy (1 MB consensus limit). Public BCHN nodes treat it as non-standard because it exceeds 100,000 bytes.
- supporting txs: prep `c9a3d35ffbecf1f9ace036d19f8e141c3da8a17395530c5284a4d37d520745d1`, genesis `c649fb604ceec54ef4563fd1639c0a9b22e8eb1c624131559ec847356c082fa4`, kernels `cec706fc17b5baeb5b1cc7d6f7932dec734f06a6c009ee18057501169e6ed39c`

This form does **not** pass the 100,000-byte standard gate, so I am not asking for a ranked row. I am submitting it as the single-tx form and asking how you want to list it, for example as a research report or in a separate above-size section. The chained form is submitted separately.

## Privacy

Spends in this version are public. The unlocking shows the spent note amount, its rho and the owner public key, and for a partial withdrawal also the change amount and change rho. Anyone can link a spend to its deposit, so a spent note has an anonymity set of 1. Only the owner secret stays off chain. This is a pool with on-chain note checks, not a private shielded pool.

## Single transaction vs chained form

| Form | Transactions | Serialized bytes | Largest tx | Relay path | Confirmation |
|---|---:|---:|---:|---|---|
| Single-tx B | 1 | 131,901 | 131,901 | Knuth JSON-RPC (non-standard for BCHN) | height 385941 |
| Chained C | 19 | 1,298,277 | 82,647 (pay hop) | public Electrum, every hop <= 100,000 B | heights 385943-385952 |

Both forms run the same checks. The lock opens the note on chain: it recomputes the amount commitment, leaf and nullifier with `OP_SHA256`, checks the leaf against the pool root, clears it, and requires a Schnorr signature from the note owner over the whole transaction; deposit and withdraw amounts are tied to the change in pool value. The amount, rho and owner public key are public in that opening (see Privacy). The chained form is not a weaker substitute: it spreads the same 36 FRI query orbits across 18 tape hops (2 queries per hop) and puts the remaining completeness kernels on the standard pay hop. The single-tx form puts all 36 orbits in one consensus transaction. The trade is atomicity and 131.9 KB non-standard delivery versus 19 relay-safe standard transactions totaling 1.30 MB.

## Relation to Stwo and StarkWare

This uses the same SecureField as Stwo: base field M31 on the circle and challenge/post-fold field QM31 (~124 bits). It uses the same security-accounting formula as Stwo `FriConfig` (`pow_bits + log_blowup * n_queries`): effective rate 1/8, so 36 * 3 + 20 = 128 query/grind bits, capped by the ~124-bit QM31 field. That is a conjectured figure, not a proven or conservative one. The Johnson-bound figure for the same parameters is about 74 bits (see Verifier). It is not a Starknet/Cairo proof and does not claim smaller proof bytes than StarkWare systems. Stwo targets a general Rust prover/verifier stack on Starknet; this is a BCH Script verifier with SHA-256 (`OP_SHA256`) as the internal hash, chosen because BCH exposes it as a native opcode. The comparison is the security worksheet and field, not marketing byte counts across different chains.

## Prior work

This builds on the earlier ShieldKit Circle STARK work by CyberAshven and toorik2 (the @toorik2 branch of ShieldKit-Circle-STARK: Rust circle-fri-worker split and prover-side Poseidon2-M31/Grain notes), continued and finished at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/1. The on-chain note/owner/nullifier check is in merged PR #3 (merge `8f79cf71`). Poseidon2-M31 remains optional prover-side only; SHA-256 is the lock hash.

## Relay and out of band

Single-tx B was accepted by a Knuth 1.11.0 node under its default policy (Knuth uses consensus-equivalent limits up to 1,000,000 bytes, with the 1 sat/B fee floor and known parent transactions) and confirmed at height 385941. A default BCHN node does not relay a transaction above 100,000 bytes.

For miners that do not run Knuth, the out-of-band route discussed for P2Poolv2 (proposal https://github.com/CyberAshven/BitcoinCash-p2poolv2/issues/194) is a small announcement carrying the txid, claimed fee and size, and expiry. A pool node that finds the fee worthwhile fetches the full transaction, checks it, and may include it in its block template. It changes neither relay policy nor consensus. It is still a draft proposal, not a deployed release. The chained form avoids this route: all 19 hops are below 100,000 bytes and were relayed on public Electrum.

## Verifier

The lock verifies the same statement as the chained form: Circle FRI v12 standard fold on the shifted Laurent code, constant final-layer checks in JS and Script, degree-30 x-coordinate witness mask, exact booleanity quotient, note Merkle/nullifier/amount-auth AIR, commitment and payout binding, owner Schnorr signature, and SHA-256 for the internal hash (CashVM `OP_SHA256`).

Parameters: base field M31, challenge and post-fold field QM31 (~124 bits), trace 64, blowup 16, 36 unique first-fold queries, 20-bit grind, QA/rate 2/16.

Soundness estimate, from the parameters only:

| Accounting | Per query | Query + grind | Status |
|---|---:|---:|---|
| Stwo formula, effective rate 1/8 | 3 bits | 36 * 3 + 20 = 128, capped at ~124 by the field | conjectured, not proven |
| Johnson bound | 1.5 bits | 36 * 1.5 + 20 = **74** | more cautious, before commit-phase terms |

An earlier version of this report called 124 bits the conservative figure. That was wrong: it is the conjectured figure. Under Johnson-bound accounting these parameters are below 100 bits.

Measured bounds: every unlocking and redeem is <= 10,000 bytes (this transaction's unlocking is 9,378 bytes); the transaction is 131,901 bytes.

## Limits

- Spends are public: amount, rho and owner public key are on chain (see Privacy).
- The soundness figures are parameter estimates, not a proof: about 124 bits conjectured, about 74 bits under the Johnson bound.
- The on-chain Script is the authority. JS `verifyFri` is a lab oracle.
- SHA-256 round-gate constraints (`assertHashTraceConstraints`) remain JS-side; the note opening itself is checked on chain with `OP_SHA256`.
- The proof is carried in the unlocking, not a fixed baked proof.
- This is a different statement from M1, and the latest code is merged at https://github.com/CyberAshven/ShieldKit-Circle-STARK (PR #3, merge `8f79cf71`).
- Not audited independently. Not mainnet. Chipnet only.
