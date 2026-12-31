# 2026-12-31 — Stuck Compositions Keep What Was Evaluated (#700)

- **Question:** Why does checking a composition or coercion inside another take exponential time in the depth, when the inner one is stuck? The [review of what is proved](../design/proof-coverage.md) lists repeated work in the evaluator as a gap that no theorem closes, so nested programs of several kinds were tried.
- **Cause:** A composition at `Bool`, `Nat`, `Sum` or `List` evaluates its cap, and its side if the cap is a constructor. If they show no common constructor, `whnfTm` returned the composition as it was written. The one around it then evaluated the result, and the comparison evaluated it once more, so each level repeated the work of the one below it.
- **Change:** The stuck composition is returned with the evaluated cap, and with the evaluated side if it was needed. A coercion at these types is a composition whose side is never reached, so the same change repairs both. `Kernel.whnfTm` has the rule, and the evaluator that shares ([ADR-36](../decisions/adr-36-shared-evaluation.md)) takes it from there.
- **Proofs:** `whnfTm_sound` and `whnfTm_mono` keep their statements. Soundness needs one more step at each stuck case: the composition of the evaluated parts equals the composition of the parts as written, by congruence. Both rest on `propext` and `Quot.sound` only. No theorem says that the work is not repeated. That is tested.
- **Measured:** allocations that `check --json --stats` counts, before (`7471b1f`) and after, one run each. All programs are refused, as they should be.

  | Program | Levels | Before | After |
  | --- | ---: | ---: | ---: |
  | Coercion of an identity function on `Sum A A` | 5 | 482,472 | 23,708 |
  | | 9 | 110,886,588 | not run |
  | | 10 | no answer in 8 s | 51,837 |
  | | 20 | no answer in 8 s | 139,887 |
  | Compositions in each other's sides | 5 | 171,093 | 130,533 |
  | | 10 | 4,388,136 | 639,720 |
  | | 20 | no answer in 8 s | 4,795,490 |
  | The program of [#517](https://github.com/d2b4/feijoa/issues/517) | 1 loop | 47,559,984 | 3,476,394 |
  | | 2 loops | no answer in 40 s | 9,656,971 |
  | | 3 loops | not run | 30,576,166 |
  | | 4 loops | not run | 221,527,427 |

  The source of the second program grows faster than its number of levels, because its type repeats the term.
- **The library** checks with the same report byte for byte, in 112 s against 114 s with both running at once. This was measured on the commit before the matcher's change (#689).
- **Does it still accept what it accepted?** That is not proved. The comparison of two stuck compositions now sees their evaluated parts, and before it could sometimes see that two parts are written alike without evaluating them. Every other stuck term, such as a match on a variable, already holds its evaluated part. [compare.py](../experiments/stuck-compositions/compare.py) writes two forms of one random term with nested compositions, coercions, matches and calls, and asks both programs whether they are equal. For 15,000 programs (seed 3) the answers were the same: 12,061 accepted, 2,939 refused.
- **What is left:** #517 still grows quickly, and with eight loops it used 11 GB before it was stopped. The `Glue` rule copies a side that a face can reach.
- **Regression test:** `tests/boundaries.sh` `[#125]`, the two `#700` programs. Both fail on the version before.
