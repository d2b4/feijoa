# Checking certificates from other programs

An external program proposes an answer and supplies evidence, called a certificate. A Feijoa checker tests that certificate against the original problem. Its soundness theorem guarantees that every accepted answer is correct, even if the external program is faulty. Rejection means the certificate failed to establish the answer.

| File | What to look for |
| --- | --- |
| [Colouring.fj](Colouring.fj) | `decide_colours` checks both positive and negative answers to a graph colouring problem. The checker constructs the SAT formula from the original graph and colour count. |
| [ShortestPaths.fj](ShortestPaths.fj) | A walk establishes an upper bound on distance. A table of distances establishes a lower bound. For an unreachable destination, only the table is needed. |
| [FourColours.fj](FourColours.fj) | A checked proof that the Grötzsch graph has no three-colouring. |
| [Wrong.fj](Wrong.fj) | Deliberately faulty checkers and the [interface laws](../../lib/Programs/Checker.fj) they violate. |
| [Runs.fj](Runs.fj) | Entry points for tests, benchmarks, and the step bound. |
| [RefutationSteps.fj](RefutationSteps.fj) | Generated counting function for `refute_list`. |
| [RefutationBound.fj](RefutationBound.fj) | `refute_list_cost` bounds the steps of the list-based SAT proof checker. |
| [sat.py](sat.py) | Runs CaDiCaL and converts the assignment or refutation into the checker's input format. |

## Can a five-cycle be coloured with two colours?

After [building Feijoa](../../README.md#building), run these commands from the repository root. The example uses CaDiCaL from the pinned Lean toolchain. The `--solver` option supplies its path explicitly so that `sat.py` does not need a separate `lean` on `PATH`.

```sh
toolchain=$(bash scripts/bazel.sh run //:lean_env -- lean --print-prefix)
scratch=$(mktemp -d)
check_example() {
  .bazel/bin/bin/feijoa extract --root lib --root examples/checkers examples/checkers/Runs.fj \
    --entry "CheckerExamples.Runs.$1" --run "$2"
}
ring='[2,[[0,1],[1,2],[2,3],[3,4],[4,0]]]'
check_example formula "[$ring]" > "$scratch/formula.json"
python3 examples/checkers/sat.py "$scratch/formula.json" --solver "$toolchain/bin/cadical" > "$scratch/answer.json"
check_example colours "[$ring,$(cat "$scratch/answer.json")]"
```

The expected result is `{"inr":false}`. The checker accepted a proof that no such colouring exists. The other possible outcomes distinguish a valid colouring from an invalid certificate.

| Result | Meaning |
| --- | --- |
| `{"inr":true}` | A valid colouring exists. |
| `{"inl":{"inr":3}}` | The fourth proof step failed. |
| `{"inl":{"inl":3}}` | The fourth clause failed the assignment check. |

The checker accepts a subset of LRAT and rejects RAT steps. A solver may therefore supply a proof the checker cannot process. If the solver returns no certificate, the checker cannot decide the question. To embed an answer as a Feijoa term, pass `--feijoa` to `sat.py` as in the construction of `FourColours.fj`.

## Proofs, tests, and cost

`//:checkers_test` runs [Python comparisons](../../tests/checkers.py) on valid, corrupted, and false answers. The [report](../../docs/experiments/m12-16-checkers.md) describes the proofs and benchmarks.

For the list-based SAT proof checker, `refute_list_cost` proves a bound of `(1 + clauses + work) * (116 + 34 * N)` steps. Here `clauses` counts the input clauses, `work` accounts for additions, deletions, and hints, and `N` is the upper bound on map entries defined by `most_entries` in [`Programs.RefutationCost`](../../lib/Programs/RefutationCost.fj). The tree-based entry points have separate [step measurements](../../tests/steps.py).

If a change to the extractor or `refute` invalidates the correspondence check, regenerate the module, update `RefutationBound.fj`, and rerun `//:refutation_counted_test`.

```sh
.bazel/bin/bin/feijoa extract --root lib --root examples/checkers examples/checkers/Runs.fj \
  --entry CheckerExamples.Runs.refute_list --steps-module CheckerExamples.RefutationSteps \
  --output examples/checkers/RefutationSteps.fj
```
