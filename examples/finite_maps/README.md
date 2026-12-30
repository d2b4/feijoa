# Programs that use finite maps

These programs use the finite maps of [`lib/Programs/`](../../lib/Programs/FiniteMap.fj). Each takes the map as an argument, so its theorem holds for every implementation, and one line chooses the implementation that runs.

| File | What it has |
| --- | --- |
| [Ledger.fj](Ledger.fj) | Accounts and transfers. A transfer that the payer cannot fund is refused. The balances are those of a specification on plain functions, and their sum never changes |
| [Distinct.fj](Distinct.fj) | Removes repeats from a list. The result has the same elements, each once |
| [WrongMaps.fj](WrongMaps.fj) | Maps that are wrong on purpose, and the law that rejects each |
| [Runs.fj](Runs.fj) | Programs that write, delete, look up and list entries, for tests and timing |

Start with `Distinct.fj`, which is the shortest. Check a file, and run a program:

```sh
roots="--root lib --root examples/finite_maps"
.bazel/bin/bin/feijoa check $roots examples/finite_maps/Ledger.fj
.bazel/bin/bin/feijoa extract $roots examples/finite_maps/Ledger.fj --entry MapExamples.Ledger.ledger_nat \
  --run '[[[1,100],[2,50]],[[1,[2,30]],[2,[3,500]]]]'
```

Two accounts open with 100 and 50. Account 1 pays 30 to account 2, and account 2 cannot pay 500 to account 3.

The [report](../../docs/experiments/m12-10-finite-maps.md) says what is proved, what is only tested, and how fast the maps are.
