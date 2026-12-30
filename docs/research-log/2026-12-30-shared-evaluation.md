# 2026-12-30 — An evaluator that computes each value once, tried (#623)

- **Question:** Does running the kernel's evaluator in an environment of delayed values remove the doubling in [issue 623](https://github.com/d2b4/feijoa/issues/623), and can the kernel's proofs follow? The [proposal](../design/shared-evaluation.md) draws the conclusions.
- **Change:** none to the product. The trial is [`trial.patch`](../experiments/shared-evaluation/trial.patch), for `f560fda`. It attaches the new evaluator to the old one with `implemented_by`, so the proofs still speak of the old one and say nothing about the trial.
- **Cause:** `natRec` on `succ k` puts the term `natRec C z s k`, not yet computed, in each place where the step uses the recursive result. Function application copies its argument in the same way, so a function that uses its argument twice doubles the time too.
- **Run time:** [`measure.py`](../experiments/shared-evaluation/measure.py) times the programs. "Now" is `f560fda`. "First trial" is the version that this pull request had at `5ea8b83`, "second trial" is the one at `ea582a6`, and "trial" is the patch as it is now. Processor time and peak memory, 4-core cloud worker. One run each, `--fuel 200000`:

  | Program | Size | Now | Trial |
  | --- | ---: | ---: | ---: |
  | Recursive result used twice | 20 | 0.88 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 23 MB |
  | Through a function that uses its argument twice | 20 | 1.11 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 23 MB |
  | A pair | 1,000 | over 30 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 25 MB |
  | An accumulator used twice | 20 | 0.85 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 23 MB |
  | `definitions`, each used twice | 20 | 0.66 s | 0.00 s |
  | | 22 | 2.85 s | 0.00 s |
  | | 200 | over 30 s | 0.01 s, 18 MB |
  | `lets`, each used twice | 20 | 1.42 s | 0.00 s |
  | | 200 | over 30 s | 0.03 s, 18 MB |
  | `number lets` | 20 | 4.32 s, 184 MB | 4.22 s, 183 MB |
  | | 22 | 16.9 s, 687 MB | 22.3 s, 688 MB |

  The second trial took 1.46 s for `definitions` at 20 and 5.52 s at 22. With a universe parameter on each definition, 20 of them take 0.54 s now and 1.37 s with the trial, the best of three runs ([issue 636](https://github.com/d2b4/feijoa/issues/636)).

  Programs that use nothing twice, the best of three runs, `--fuel 2000000` for 100,000 steps. The first trial was measured on an earlier occasion:

  | Program | Size | Now | First trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `append` | 1,000 | 0.04 s | 0.83 s | 0.34 s |
  | | 4,000 | 0.86 s | 16.3 s | 6.5 s |
  | `carry` | 100,000 | 0.11 s | 0.45 s | 0.38 s |
  | `parity` | 100,000 | 0.06 s | 0.25 s | 0.16 s |
  | `branch` | 17 | 0.33 s | 0.18 s | 0.09 s |

  The search for a repeated value, imports included, with the library of [pull request 621](https://github.com/d2b4/feijoa/pull/621):

  | Values | Now | Trial |
  | ---: | ---: | ---: |
  | imports alone | 2.01 s, 37 MB | 1.80 s, 40 MB |
  | 11 | 3.10 s, 109 MB | 1.71 s, 40 MB |
  | 15 | 4.09 s, 1,347 MB | 2.05 s, 48 MB |
  | 17 | 7.70 s, 5,431 MB | 1.70 s, 54 MB |
  | 20 | not run | 2.45 s, 66 MB |
  | 40 | not run | 2.75 s, 330 MB |
  | 60 | not run | 5.76 s, 1,244 MB |

  `lib/Lib.fj` from source, side by side: 85.1 s now and 86.4 s with the trial, then 84.3 s and 84.5 s, with the same output. The review measured 88 s and 95 s with the first trial, and 114.7 s and 116.8 s with the second.
- **Cost of a step without sharing:** from `append` at 200 and 400, `--stats` gives 4 allocations a step now, 29 in the first trial and 13 in the second and in the trial. `callgrind` put 20% of the first trial's instructions in `lean_mark_mt`, which `lean_thunk_get_core` calls on each result. With that call overwritten by a no-op in the program file, `append` with the second trial takes 0.19 s in place of 0.32 s at 1,000, and 3.3 s in place of 5.8 s at 4,000. That is a measurement only: it is wrong for programs with several threads.
- **Single modules:** each of the 169 modules was elaborated and checked alone, over the checked interfaces of its imports. The sums are 66.1 s now and 63.2 s with the trial for elaborating, and 18.2 s and 19.8 s for checking. The best of five runs for checking those that looked slowest or fastest: `Numbers.CutsAdd` 0.63 s now and 1.07 s with the trial, `Numbers.CutsMinMax` 1.27 and 1.59, `Numbers.CutsConstructiveField` 0.76 and 1.20, `Numbers.RationalsTactic` 0.28 and 0.36, `Numbers.ConstructiveReals` 0.32 and 0.36, `SyntheticHomotopy.Syllepsis` 0.18 and 0.15, `Foundations.Circle` 0.97 and 0.48. They vary: an earlier five runs gave 0.79 and 0.85 for `Numbers.CutsAdd`.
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
- **Definitions, found in review:** the version at `ea582a6` evaluated a definition again at each use. The review of that commit measured it. The trial now keeps one value for each definition without universe parameters that is not a function. The first version of this made checking `Numbers.CutsMinMax` take 2.2 s in place of 1.3 s. It computed powers of two with big numbers, and it built a path into the tree for a single lookup in nearly every evaluation (27,803 lookups in 27,749 evaluations for `Numbers.CutsAdd`). Not keeping the value of a definition at the head of the evaluated term removed most of the cost.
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
