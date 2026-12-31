# 2026-12-31 — Stuck Compositions Are Evaluated Once (#700)

- **Question:** Why does checking a composition or coercion inside another take exponential time in the depth, when the inner one is stuck? The [review of what is proved](../design/proof-coverage.md) lists repeated work in the evaluator as a gap that no theorem closes, so nested programs of several kinds were tried.
- **Cause:** A composition at `Sum A B` or `List A` evaluates its cap, and its side if the cap is a constructor. If they show no common constructor, and the type doesn't mention the dimension, `whnfTm` turned the composition into an `fhcom` and evaluated that. The `fhcom` has the same cap and side, so it evaluated both once more, found the same, and returned itself. Each level of nesting did this, so each doubled the time.
- **Change:** The `fhcom` is returned without evaluating it. The answer is the same term as before.
- **Does it still accept what it accepted?** Yes, and this is proved for the evaluator. `FeijoaTests/StuckCompositions.lean` keeps the old rule as `oldTm`, and `oldTm_le` says that whatever `oldTm` answers, `whnfTm` answers with the same fuel. Only running out of fuel can turn into an answer. The program runs the evaluator that shares ([ADR-36](../decisions/adr-36-shared-evaluation.md)). It finds each answer of `whnfTm` with the same fuel, and each of its answers is one of `whnfTm` with enough fuel. So what the program answered before, it answers now with enough fuel. It rests on `propext` and `Quot.sound`. The comparison and the checker are unchanged and see the same terms. `whnfTm_sound` and `whnfTm_mono` keep their statements.
- **Not proved:** a bound on the work. That a stuck composition is evaluated once is tested.
- **Measured:** allocations that `check --json --stats` counts, before (`7471b1f`) and after, one run each. All these programs are refused, as they should be.

  | Program | Levels | Before | After |
  | --- | ---: | ---: | ---: |
  | Coercion of an identity function on `Sum A A` | 5 | 482,472 | 22,168 |
  | | 10 | 442,009,429 | 43,677 |
  | | 20 | no answer in 15 s | 102,287 |
  | Compositions in each other's sides | 5 | 171,093 | 119,269 |
  | | 10 | 4,388,136 | 559,056 |
  | | 20 | no answer in 8 s | 4,197,426 |
  | The program of [#517](https://github.com/d2b4/feijoa/issues/517) | 1 loop | 47,559,984 | 2,825,059 |
  | | 2 loops | no answer in 40 s | 7,455,561 |
  | | 3 loops | not run | 34,741,803 |
  | | 4 loops | not run | 390,128,845 |

  The source of the second program grows faster than its number of levels, because its type repeats the term.
- **What was tried first, and why it was wrong:** the first version returned a stuck composition with its evaluated cap and side, at all four types. That is as fast, and it lost answers. The review found two programs that were accepted before and refused after. In both, a composition stands in the side of another, and its own side is `split [i = 0 \/ j = 0 -> split [...] | i = 1 -> 1]` on `j = 0`. Evaluated on `j = 0` alone, that side is only the inner `split`. Then `faceUnsticks`, which decides whether the outer composition tries its side on `i = 0`, no longer sees that this face decides anything. As written, it sees that.
- **Why the test had missed it:** [compare.py](../experiments/stuck-compositions/compare.py) wrote no disjunction of faces and no `split`. Now it writes both, with compositions in the sides of others and two dimensions. Against the version before, it finds 92 programs in 3,000 (seed 3) that the first version refuses and that were accepted, and 28 the other way round. For the version here it finds no difference in 15,000 (seed 3): 9,541 are accepted and 5,459 refused by both.
- **Other readers of the parts as written:** `sameFastHead`, `stripLazyHead` and `stripLazyApp` read the cap and side of a composition without evaluating them. They see the same terms as before, so there is nothing to show for them.
- **What is left:** #517 still grows quickly: four loops use 1.5 GB. The `Glue` rule copies a side that a face can reach.
- **Regression tests:** `tests/boundaries.sh` `[#125]`: the two ladders for `#700`, which fail on the version before, and the two programs from the review, which the first version refused.
