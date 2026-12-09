# Layout a′ in two transactions (test fixture)

`layout-a-2tx-cap5/` is the baseline's layout with its 24 queries split over two transactions (11 + 5
inputs), linked by an NFT thread. It tests chained transactions: real transaction ids, an output of
transaction 0 spent by transaction 1, mixing of transactions between runs, partial-check transactions.

It is written by bch-zk-verifiers:

```sh
node stark/plonky3-batch/onchain/export-entry.mjs <this checkout> --plan 2tx --out <this checkout>/src/stark/fixtures/layout-a-2tx
```

It is not a submission:
- the thread's token category is a test constant, not the genesis outpoint of a deployment;
- its verdict transaction allows no token output, so it rejects the statements of output profile 3
  (`run.test.ts`). It would fail G-accept on the public set.

Measured on public statement 0: 91,059 + 40,497 B of transaction, the figures the verifier repo recorded.
