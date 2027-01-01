# 2026-12-31 — A Composition That Computes on Every Face Was Stuck (#517)

- **Finding:** the composition of the issue has the head normal form `inl …` on every face, and the evaluator stopped before it for two reasons. `faceUnsticks` said that a face can't help when it met a term that is not in normal form. And a face `∀ j. (i = 0 ∨ i = 1)`, which the rule for `Glue` makes, was not split.
- **Change:** a fourth way in `checkDecl`, `everyFace`, tried after the other three ([design](../design/kernel.md#the-faces-of-a-side-517)).
- **How we found it:** a program evaluated the left side of `live`, then the cap and the side of each stuck composition on each of its faces, down to a face where all parts but one were `inl …`. That part had the face with the `∀`.
- **Run time** of `feijoa check` on the program of the issue, one run each on a 4-core cloud container, on top of [#722](https://github.com/d2b4/feijoa/pull/722):

  | Loops | Before | Only the first repair | Both |
  | --- | --- | --- | --- |
  | 1 | refused, 2.8 million allocations | accepted, 7.7 million, 0.2 s | accepted, 7.7 million, 0.2 s |
  | 2 | refused, 7.5 million | refused, 167 million, 4.1 s | accepted, 51 million, 1.5 s |
  | 3 | refused, 35 million | refused, 304 million, 8.5 s | accepted, 412 million, 15 s, 473 MB |

  Before [#722](https://github.com/d2b4/feijoa/pull/722), two loops did not end within 250 s with the first repair.
- **Against `main` on generated programs:** [`compare.py`](../experiments/stuck-compositions/compare.py) with 1,500 programs and seed 517. All 948 that `main` at `4cf8559` accepts are still accepted, and so are 18 more. The other 534 are refused with the same error.
- **Tried and dropped:** trying every face without asking `faceUnsticks`. It gives the same answers on these programs in the same time, but nested compositions that are stuck on a variable would try their faces again at each level.
- **Not done:** bringing the cost down. Each loop multiplies it, by 6, then 11, then 19: four loops take 309 s and 5.8 GB. `main` at `bd744b2` refuses them after 14 s with 1.5 GB (measured in the review of [#761](https://github.com/d2b4/feijoa/pull/761)).
