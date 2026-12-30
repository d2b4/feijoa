# 2026-12-30 — An evaluator that computes each value once, tried (#623)

- **Question:** Does running the kernel's evaluator in an environment of delayed values remove the doubling in [issue 623](https://github.com/d2b4/feijoa/issues/623), and can the kernel's proofs follow? The [proposal](../design/shared-evaluation.md) draws the conclusions.
- **Change:** none to the product. The trial is [`trial.patch`](../experiments/shared-evaluation/trial.patch), for `f560fda`. It attaches the new evaluator to the old one with `implemented_by`, so the proofs still speak of the old one and say nothing about the trial.
- **Cause:** `natRec` on `succ k` puts the term `natRec C z s k`, not yet computed, in each place where the step uses the recursive result. Function application copies its argument in the same way, so a function that uses its argument twice doubles the time too.
- **Run time:** [`measure.py`](../experiments/shared-evaluation/measure.py) times the programs. "Now" is `3aa786a`, and the trial was on the same commit. The evaluator is the same in `f560fda`. Processor time and peak memory of one run each, 4-core cloud worker, `--fuel 200000`:

  | Program | Size | Now | Trial |
  | --- | ---: | ---: | ---: |
  | Recursive result used twice | 20 | 0.85 s | 0.00 s |
  | | 4,000 | over 6 s | 0.01 s, 28 MB |
  | Through a function that uses its argument twice | 20 | 1.13 s | 0.00 s |
  | | 4,000 | over 6 s | 0.01 s, 30 MB |
  | A pair | 200 | over 6 s | 0.00 s |
  | | 4,000 | over 6 s | 0.03 s, 29 MB |
  | An accumulator used twice | 20 | 0.56 s | 0.00 s |
  | | 4,000 | over 6 s | 0.02 s, 27 MB |
  | Appending at the end of a list | 1,000 | 0.04 s, 16 MB | 0.80 s, 22 MB |
  | | 4,000 | 0.83 s | over 6 s |

  The search for a repeated value, imports included, with the library of [pull request 621](https://github.com/d2b4/feijoa/pull/621):

  | Values | Now | Trial |
  | ---: | ---: | ---: |
  | imports alone | 2.01 s, 37 MB | 1.94 s, 36 MB |
  | 11 | 3.10 s, 109 MB | 2.15 s, 38 MB |
  | 15 | 4.09 s, 1,347 MB | 1.96 s, 48 MB |
  | 17 | 7.70 s, 5,431 MB | 1.95 s, 55 MB |
  | 20 | not run | 2.08 s, 72 MB |
  | 40 | not run | 3.17 s, 428 MB |
  | 60 | not run | 7.77 s, 1,698 MB |

  `lib/Lib.fj` from source: 103.7 s now and 101.2 s with the trial, run side by side, with the same output. Earlier runs gave 97 to 99 s now and 88 to 98 s for earlier versions of the trial.
- **What went wrong on the way:**
  - Computing the folded and the unfolded value separately made two linear programs quadratic. The unfolded one now starts from the folded one.
  - A pair whose parts were not delayed values still doubled.
  - With the eliminator of truncations left to the old rules, the search still grew by a factor of 1.7 for each two values. A count of the calls to the old rules showed that this eliminator was the only one whose number grew with the size.
  - A separate function for the old rules spent fuel twice. `eightyCarried` in `examples/surface/ClosedNumbers.fj` then needed 2,048 or less but more than 1,400, and was refused at the default of 1,024. It needs 889 now, and 971 in the final trial.
- **Tests:** `unit_tests`, `boundaries_test`, `boundaries_library_test`, `extraction_test`, `extraction_library_test` and `goal_parity_whole_test` pass with the trial, after these changes, which are in the patch:
  - Two checks in `FeijoaTests/F3.lean` with a limit of 32 get 48 and 64.
  - The example that is meant to be exponential, `blow`, is no longer. It now calls itself on two different arguments, and one use of it has a larger size.
  - The planted quadratic example is measured at 16, 32 and 64 in place of 32, 64 and 128.

  We did not run the other gates, because the trial is not for merging.
- **Proofs:** [`Model.lean`](../experiments/shared-evaluation/Model.lean), for a language with functions, pairs, numbers with recursion and definitions:

  ```text
  'machine_iff' depends on axioms: [propext, Quot.sound]
  'machine_mono' depends on axioms: [propext, Quot.sound]
  ```

  `omega` uses `Classical.choice` when the goal is not about numbers. `False.elim (by omega)` avoids it.
- **Measuring:** stopping `/usr/bin/time` after a time limit leaves the checker running. Sixty-three such leftovers slowed the first measurements and builds, which were thrown away. The script puts `timeout` inside `time`.
