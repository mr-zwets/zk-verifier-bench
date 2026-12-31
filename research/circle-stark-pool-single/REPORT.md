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

For miners that do not run Knuth, the out-of-band P2Poolv2 route (https://github.com/CyberAshven/BitcoinCash-p2poolv2/issues/194) is a small announcement carrying the txid, claimed fee and size, and expiry. A pool node that finds the fee worthwhile fetches the full transaction, checks it, and may include it in its block template. It changes neither relay policy nor consensus. The service is merged into `alpha` (PR #297, merge `7d78a582`, 25 December 2026) and ran on chipnet with one ASIC: ten transactions that BCHN refuses to relay were mined in blocks 388927, 388940, 389638 and 389642, the largest 120,000 bytes; on regtest a 900,106-byte transaction went into a 32 MB block and BCHN accepted it. It is not in a release and no public pool node runs it yet, so nobody can send a transaction this way on mainnet today. The chained form avoids this route: all 19 hops are below 100,000 bytes and were relayed on public Electrum.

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
- In FRI v12, `booleanity-kernel.ts` checks `sum alpha^c T_c(T_c - 1) == nTable[q]` against its own unlocking `T` shards without Merkle-binding those shards to `hashBitRoot` inside the booleanity kernel; full in-Script SHA-256 AIR lives in `SLNT0001`.
- The proof is carried in the unlocking, not a fixed baked proof.
- This is a different statement from M1, and the latest code is merged at https://github.com/CyberAshven/ShieldKit-Circle-STARK (PR #3, merge `8f79cf71`).
- Not audited independently. Not mainnet. Chipnet only.

## Silent-spend follow-up (2026-12-23)

A second verifier was built and verified in the same ShieldKit lane (PR #13, merge `f7f2b792822889035eac5270586d73f9f69d8482`). It removes the public note preimages: the unlocking carries only the public statement (seed, noteRoot, nf, cm1, cm2, withdraw), the two new leaves and the Circle STARK proof (116,932 bytes, wire format `SLNT0001`); sk, rho, amounts, owner key, spent leaf and its position never appear on chain.

- One consensus transaction, **829,559 bytes**, 331 inputs, 2 outputs; max unlocking 9,725 bytes (limit 10,000); fee 839,559 sats. Pool covenant input 0 plus 330 pinned kernel/carrier inputs; total Script operation cost 404,971,526 in the BCH 2026 VM, max density ratio 0.9950.
- Spend txid `097fc353eb29f79b1bf9bfbda9c3cf89145349850d30119d0d8d65df8cfe0a53`; prep `7648e2c31463bcb5945490f376bef3f687991b42a4cc74f331abb9d1855c2a2b`; pool genesis `7ff4e30c403d0dcca832d2f19f7b531c22381c866101f2d6f51d2bd6991a1113`. Pool value 4,000 sats, public withdrawal 1,000 sats to the lab P2PKH; the successor pool commitment appends cm1 and cm2 to the note tree and inserts nf into a depth-128 sparse nullifier tree. The Chipnet prep and genesis were broadcast and the genesis is confirmed, but the spend is in the Knuth Chipnet JSON-RPC mempool and cannot be mined in a valid block: Chipnet's 1-minute block interval scales the block template limit to 200,002 bytes (`getblocktemplate` `sizelimit`), below the 829,559-byte transaction. An oversized block would only be a private fork and is rejected by public nodes.
- Confirmed on a BCHN 29.2.0 regtest node with May 2026 rules active (`-upgrade12activationheight=1`, 32 MB block limit): prep `7292d2dc64aa551c96b06bd591c9266fbacfcc1164ef173926cfc66105b75e99` (block 107), genesis `dba93c388569ead9b22159d466afc19ac638dc8141c1c0b797f5b6621ace2f0d` (block 108), spend `4944e080e576c15c8a48b81593cc73ba6bdf34b96a44cf9d65915a7899e93231` in block **110** `637079b0bff79d0dba6375c3d0f786b310c3878a7511d54a50bb7947e88f447d` (829,734-byte block, 2 txs; seed `452c40f84f1aa8ff9ca59059d6384d58c41d776b8652bbc268e8b7f1a6685333`). `submitblock` accepted it, BCHN validated all 331 inputs under the May 2026 Script rules, and the libauth VM accepted all 331 inputs.
- Every check is in Script: static fixed-table Merkle root, trace/fixed/quotient row openings, Q1/QG0/QDA-QDE/QDC/Q2 DEEP/FRI kernels, transcript/grind/query-index kernels, 17 AIR shards plus the final `C(z)=Z_T(z)Q(z)` kernel, delta-powers/z_j/descriptor-hash binding, gamma weights and V_j, note-tree append, sparse nullifier insert, pub-carrier/seed binding, and chunked lock pinning for all 330 kernel/carrier inputs. JS `verifySilentProof` remains a lab oracle only.
- Soundness accounting for the 27-query `SLNT0001` FRI instance (QM31 field, blowup 64, rate `1/64`, 3 arity-8 folds to an 8-coeff Laurent poly on 512 points, 20-bit grind) is a parameter estimate, not a proof: `27 * 6 + 20 = 182` capped at about 124 bits conjectured by the QM31 field, and `27 * 3 + 20 = 101` bits under the Johnson bound before commit-phase terms; see `research-lanes/nonstandard-ideal-circle-stark/SILENT-SPEND.md`. Not independently audited; Chipnet only.

## Script audit hardening (2026-12-25)

A follow-up Script soundness audit is merged into `main` at https://github.com/CyberAshven/ShieldKit-Circle-STARK/pull/16 (merge `e6c57bf7a8738e42b6e2f7ffd6ce0667a15f2ad9`, commit `826ea9fdf8a2ccf420afc20fc12430bb3367b139`). It fixes four Script defects in `research-lanes/nonstandard-ideal-circle-stark` and adds explicit positive and negative BCH 2026 VM tests:

1. `SLNT0001` query counter binding (`src/silent/transcript-kernel.ts`): QKA, QKB, and QKC now `OP_NUMEQUALVERIFY` `QUERY_COUNTER_INPUT` at slots 8, 15, and 21 against the last accepted counter before QKB/QKC/QKD resume from it.
2. `SLNT0001` canonical limb check (`src/silent/script.ts`, `src/silent/weight-kernel.ts`): `PACK16_BODY` rejects non-canonical uint32 limbs `>= p` (`2147483647`), and the weight-kernel loop is tightened so Group 0 stays within 10 KB and density limits.
3. FRI v12 fold checks (`src/chain/fold-asm.ts`, `src/backends/circle/fri.ts`): layer shift parity flags are hardcoded (`0` for layer 0, `1` for layers 1..5, `0` for layer 6) rather than read from unverified witness bytes, and `nextPairCheckAsm` / `verifyFri` require the exact `idx`-selected half instead of OR.
4. FRI v12 Envelope B fused R (`src/chain/r-kernel.ts`, `src/chain/air-cqz.ts`, `src/chain/fold-kernel.ts`): restored `(q - R) * Z == nTable` (and `n == 0` when `Z == 0`) inside `slotRCqzBodyBlobAsm`, lazy-reduced `vanishingUnrolledAsm` and `evalMaskPolyWholeBlobAsm`, and raised the six-query `padTarget` for Envelope A from `7,000` to `7,550`.

Post-hardening local BCH 2026 VM verification (`npx tsc --noEmit`: 0 errors; `npm test`: 330 tests, 67 suites, 329 pass, 0 fail, 1 skipped):

- `SLNT0001`: **854,788 bytes**, max unlocking **9,798 bytes**, total op-cost **403,284,152**, max density **0.9583** (inputs 0..330 verified against the saved regtest proof fixture with seed slot patched on input 0).
- FRI v12 Envelope A (10 trials, `padTarget = 7,550`): **97,970–99,356 bytes** (withdraw max 99,256 bytes), fold max op-cost **6,024,207**, max density **0.9917**, 0 failures.
- FRI v12 Envelope B: **139,409 bytes**, max unlocking **9,378 bytes**, max op-cost **6,021,023**, max density **0.8851**, 0 failures.
- FRI v12 Envelope C: single 19 hops total **1,288,215 bytes** (max tape 73,445 bytes, pay 78,993 bytes); batch-3 19 hops total **1,273,470 bytes** (max tape 66,263 bytes, pay 80,828 bytes).

The confirmed 2026-12-22/23 Chipnet and regtest transactions listed above predate these Script fixes and have not yet been re-broadcast or re-mined.
