# 2026-12-30 — An evaluator that computes each value once, tried (#623)

- **Question:** Does running the kernel's evaluator in an environment of delayed values remove the doubling in [issue 623](https://github.com/d2b4/feijoa/issues/623), and can the kernel's proofs follow? The [proposal](../design/shared-evaluation.md) draws the conclusions.
- **Change:** none to the product. The trial is [`trial.patch`](../experiments/shared-evaluation/trial.patch), for `f560fda`. It attaches the new evaluator to the old one with `implemented_by`, so the proofs still speak of the old one and say nothing about the trial.
- **Cause:** `natRec` on `succ k` puts the term `natRec C z s k`, not yet computed, in each place where the step uses the recursive result. Function application copies its argument in the same way, so a function that uses its argument twice doubles the time too.
- **Run time:** [`measure.py`](../experiments/shared-evaluation/measure.py) times the programs. "Now" is `3aa786a`, whose evaluator is the same as in `f560fda`. "First trial" is the version that this pull request had at `5ea8b83`, and "trial" is the patch as it is now. Processor time and peak memory of one run each, 4-core cloud worker, `--fuel 200000`:

  | Program | Size | Now | Trial |
  | --- | ---: | ---: | ---: |
  | Recursive result used twice | 20 | 0.88 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 21 MB |
  | Through a function that uses its argument twice | 20 | 1.11 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 21 MB |
  | A pair | 1,000 | over 30 s | 0.00 s |
  | | 4,000 | over 30 s | 0.02 s, 24 MB |
  | An accumulator used twice | 20 | 0.85 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 21 MB |

  Programs that use nothing twice, the best of three runs, `--fuel 2000000` for 100,000 steps:

  | Program | Size | Now | First trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `append` | 1,000 | 0.05 s | 0.83 s | 0.32 s |
  | | 4,000 | 0.95 s | 16.3 s | 5.8 s |
  | `carry` | 100,000 | 0.09 s | 0.45 s | 0.31 s |
  | `parity` | 100,000 | 0.07 s | 0.25 s | 0.17 s |
  | `branch` | 17 | 0.28 s | 0.18 s | 0.11 s |

  The search for a repeated value, imports included, with the library of [pull request 621](https://github.com/d2b4/feijoa/pull/621):

  | Values | Now | Trial |
  | ---: | ---: | ---: |
  | imports alone | 2.01 s, 37 MB | 2.01 s, 38 MB |
  | 11 | 3.10 s, 109 MB | 2.19 s, 39 MB |
  | 15 | 4.09 s, 1,347 MB | 2.01 s, 46 MB |
  | 17 | 7.70 s, 5,431 MB | 2.24 s, 53 MB |
  | 20 | not run | 2.65 s, 65 MB |
  | 40 | not run | 2.95 s, 329 MB |
  | 60 | not run | 7.22 s, 1,243 MB |

  `lib/Lib.fj` from source, side by side: 114 s now and 106 s with the trial, then 100 s and 105 s, with the same output. The reviewer measured 88 s and 95 s with the first trial.
- **Cost of a step without sharing:** from `append` at 200 and 400, `--stats` gives 4 allocations a step now, 29 in the first trial and 13 in the trial. `callgrind` put 20% of the first trial's instructions in `lean_mark_mt`, which `lean_thunk_get_core` calls on each result. With that call overwritten by a no-op in the program file, `append` takes 0.19 s at 1,000 and 3.3 s at 4,000. That is a measurement only: it is wrong for programs with several threads.
- **Single modules:** each of the 169 modules was elaborated and checked alone, over the checked interfaces of its imports. Those that looked slowest or fastest were checked again five times, and the best is given: `Numbers.CutsAdd` 0.80 s now and 0.98 s with the trial, `Numbers.CutsMinMax` 1.37 and 1.52, `SyntheticHomotopy.Syllepsis` 0.17 and 0.23, `Numbers.ConstructiveReals` 0.35 and 0.33, `Numbers.RationalsTactic` 0.30 and 0.44, `Foundations.Circle` 1.00 and 0.47.
- **Still exponential, with both:** a pair carried along a path between types at each step. 1.6 s now and 1.1 s with the trial at 18 steps, 4.4 s and 4.2 s at 24, both over 20 s at 30, imports included:

  ```text
  def step (p : Sigma (_ : Bool) * Bool) : Sigma (_ : Bool) * Bool := (snd p, nxor (fst p) (snd p))
  def f (n : Nat) : Sigma (_ : Bool) * Bool :=
    match n with
    | zero => (true, false)
    | succ k => coe (i. Sigma (_ : (ua.{0} (idEquiv.{0} Bool)) @ i) * Bool) 0 1 (step (f k))
    end
  theorem t : Path Bool (fst (f 24)) true := <_> true
  ```
- **Lean's kernel:** [`LeanKernel.lean`](../experiments/shared-evaluation/LeanKernel.lean) takes 0.33 s, and 2.6 s with 4,000 in place of 1,000. A file with a trivial theorem takes 0.15 s. Medians of five runs.
- **What went wrong on the way:**
  - Computing the folded and the unfolded value separately made two linear programs quadratic. The unfolded one now starts from the folded one.
  - A pair whose parts were not delayed values still doubled.
  - With the eliminator of truncations left to the old rules, the search still grew by a factor of 1.7 for each two values. A count of the calls to the old rules showed that this eliminator was the only one whose number grew with the size.
  - A separate function for the old rules spent fuel twice. `eightyCarried` in `examples/surface/ClosedNumbers.fj` then needed 2,048 or less but more than 1,400, and was refused at the default of 1,024. It needs 889 now, and 969 in the trial.
  - A faster version did not recognize a constructor that one of the old rules had returned, and `uaBeta` in `lib/Foundations/Prelude.fj` was refused. Checking the library found it. Delaying the parts of such a constructor where it was made, and not where it is used, cost one unit of fuel more a step, and `eightyCarried` needed 1,049.
- **Tests:** `unit_tests`, `boundaries_test`, `boundaries_library_test`, `extraction_test`, `extraction_library_test` and `goal_parity_whole_test` pass with the trial, after these changes, which are in the patch:
  - Two checks in `FeijoaTests/F3.lean` with a limit of 32 get 48 and 64.
  - The example that is meant to be exponential, `blow`, is no longer. It now calls itself on two different arguments, and one use of it has a larger size.

  We did not run the other gates, because the trial is not for merging.
- **Proofs:** [`Model.lean`](../experiments/shared-evaluation/Model.lean), for a language with functions, pairs, numbers with recursion and definitions:

  ```text
  'machine_iff' depends on axioms: [propext, Quot.sound]
  'machine_mono' depends on axioms: [propext, Quot.sound]
  ```

  `omega` uses `Classical.choice` when the goal is not about numbers. `False.elim (by omega)` avoids it.
- **Measuring:** stopping `/usr/bin/time` after a time limit leaves the checker running. Sixty-three such leftovers slowed the first measurements and builds, which were thrown away. The script puts `timeout` inside `time`.
