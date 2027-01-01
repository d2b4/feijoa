# Programs that use finite maps

[`Ledger.fj`](Ledger.fj) and [`Distinct.fj`](Distinct.fj) take a [finite map](../../lib/Programs/FiniteMap.fj) as an argument. Their proofs use the laws of the interface. The entry point selects the implementation to run.

| File | What to look for |
| --- | --- |
| [Ledger.fj](Ledger.fj) | `ledger_sum` proves conservation of the total. `ledger_balance` shows that each account agrees with the specification. |
| [Distinct.fj](Distinct.fj) | `elem_distinct` and `no_repeat_distinct` establish that the output contains each input element exactly once. |
| [WrongMaps.fj](WrongMaps.fj) | Deliberately faulty maps illustrate which laws exclude each error. |
| [Runs.fj](Runs.fj) | Workloads for testing and timing insertion, deletion, lookup, and enumeration. |

## Check and run the ledger

Run these commands from the repository root after [building Feijoa](../../README.md#building). The `check` command checks the program and its proofs. The `extract` command runs `ledger_nat`, which uses natural-number account IDs and a hash map.

```sh
roots="--root lib --root examples/finite_maps"
.bazel/bin/bin/feijoa check $roots examples/finite_maps/Ledger.fj
.bazel/bin/bin/feijoa extract $roots examples/finite_maps/Ledger.fj --entry MapExamples.Ledger.ledger_nat \
  --run '[[[1,100],[2,50]],[[1,[2,30]],[2,[3,500]]]]'
```

The opening deposits are 100 for account 1 and 50 for account 2. Each transfer has the form `[payer,[payee,amount]]`. The first transfers 30 from account 1 to account 2. The second requests 500 from account 2, which has only 80. The ledger remains `[[1,70],[2,80]]`.

The [finite map report](../../docs/experiments/m12-10-finite-maps.md) describes the proofs, tests, and benchmarks.
