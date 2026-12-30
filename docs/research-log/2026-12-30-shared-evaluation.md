# 2026-12-30 — An evaluator that computes each value once, tried (#623)

- **Question:** Does running the kernel's evaluator in an environment with shared values remove the doubling in [issue 623](https://github.com/d2b4/feijoa/issues/623), and can the kernel's proofs follow? The [proposal](../design/shared-evaluation.md) draws the conclusions.
- **Change:** none to the product. The trial is [`trial.patch`](../experiments/shared-evaluation/trial.patch), for `f560fda`. It attaches the new evaluator to the old one with `implemented_by`, so the proofs still speak of the old one and say nothing about the trial.
- **Cause:** `natRec` on `succ k` puts the term `natRec C z s k`, not yet computed, in each place where the step uses the recursive result. Function application copies its argument in the same way, so a function that uses its argument twice doubles the time too.
- **Versions:** "first trial" is the version that this pull request had at `5ea8b83`, "second trial" the one at `ea582a6`, "third trial" the one at `9fb7f0f`. They delay values with Lean's `Thunk`. "Fourth trial" is the one at `3ad9322`, with a table that keeps every cell. "Trial" is the patch as it is now, which drops cells. "Now" is `f560fda`.
- **Run time:** [`measure.py`](../experiments/shared-evaluation/measure.py) times the programs. Processor time and peak memory, 4-core cloud worker. One run each, `--fuel 200000`:

  | Program | Size | Now | Trial |
  | --- | ---: | ---: | ---: |
  | `twice`: recursive result used twice | 20 | 0.84 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 24 MB |
  | `function`: through a function that uses its argument twice | 20 | 1.10 s | 0.00 s |
  | | 4,000 | over 30 s | 0.00 s, 25 MB |
  | `pair` | 1,000 | over 30 s | 0.00 s |
  | | 4,000 | over 30 s | 0.00 s, 25 MB |
  | `accumulator`, used twice | 20 | 0.74 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 26 MB |
  | `definitions`, each used twice | 22 | 3.38 s | 0.00 s |
  | | 200 | over 30 s | 0.00 s, 18 MB |
  | The same with a universe parameter on each | 20 | 0.60 s | 0.00 s |
  | | 200 | over 30 s | 0.00 s, 18 MB |
  | `lets`, each used twice | 20 | 1.54 s | 0.00 s |
  | | 200 | over 30 s | 0.04 s, 18 MB |
  | `number lets` | 20 | 3.47 s, 182 MB | 4.67 s, 184 MB |
  | | 22 | 16.9 s, 686 MB | 19.6 s, 688 MB |

  Programs that use nothing twice, the best of three runs, `--fuel 2000000`. The third trial was measured on an earlier occasion:

  | Program | Size | Now | Third trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `append` | 1,000 | 0.04 s | 0.34 s | 0.16 s |
  | | 4,000 | 0.80 s | 6.5 s | 3.78 s |
  | `carry` | 100,000 | 0.10 s, 83 MB | 0.38 s | 0.12 s, 178 MB |
  | `parity` | 100,000 | 0.06 s, 124 MB | 0.16 s | 0.12 s, 197 MB |
  | `branch` | 17 | 0.28 s, 14 MB | 0.09 s | 0.09 s, 17 MB |

  The first trial took 0.83 s and 16.3 s for `append`, and the fourth 0.11 s and 2.53 s.

  The search for a repeated value, imports included, at the default `--fuel`, with the library of [pull request 621](https://github.com/d2b4/feijoa/pull/621):

  | Values | Now | Trial |
  | ---: | ---: | ---: |
  | imports alone | 1.67 s, 41 MB | 1.81 s, 40 MB |
  | 11 | 2.15 s, 111 MB | 1.80 s, 40 MB |
  | 15 | 3.72 s, 1,349 MB | 1.85 s, 46 MB |
  | 17 | 7.58 s, 5,435 MB | 1.83 s, 46 MB |
  | 40 | not run | 2.26 s, 214 MB |
  | 60 | not run | 4.68 s, 844 MB |
  | 100 | not run | 25.3 s, 5,715 MB |

  `lib/Lib.fj` from source, side by side: 85.1 s now and 90.4 s with the trial, then 86.1 s and 82.4 s, with the same output of 3,619 lines.
- **Memory, found in review:** the fourth trial kept every cell until the evaluation ended, so its memory grew with the number of steps. The review found it with `loop`. `sum loop` has sums in place of truth values:

  | Program | Size | Now | Fourth trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `loop` | 2,000 | 1.98 s, 17 MB | 3.16 s, 968 MB | 3.16 s, 18 MB |
  | | 4,000 | 7.60 s, 19 MB | 17.1 s, 3,815 MB | 15.4 s, 22 MB |
  | | 8,000 | 36.0 s, 23 MB | not run | 61.4 s, 30 MB |
  | `sum loop` | 2,000 | 2.81 s, 17 MB | 3.40 s, 906 MB | 3.70 s, 27 MB |
  | | 4,000 | 12.7 s, 19 MB | 14.9 s, 3,573 MB | 16.0 s, 36 MB |
  | `branch` | 24 | 39.7 s, 14 MB | not run | 11.8 s, 18 MB |

  Dropping cells only after results without arguments was enough for `loop`, and changed nothing for `sum loop`. Collecting by the number of cells made since the last collection left 2 to 3.5 GB there. A cell now counts how many before it a collection has kept, which says how much of a part is new.

  The search among 60 values ends with 2.6 million cells in its largest evaluation. A collection had found 2.2 million of them in use.
- **Depth, found in review:** at the default `--fuel`, the third trial followed programs so deep that the stack overflowed. The review found it with `deep definitions`. `nested` shows that definitions are not needed for it:

  | Program | Size | Now | Third trial | Trial |
  | --- | ---: | --- | --- | --- |
  | `nested` | 7 | accepted | accepted | accepted |
  | | 20 | `OUT_OF_FUEL` | accepted, 3.05 s, 1,342 MB | `OUT_OF_FUEL` |
  | | 24 | `OUT_OF_FUEL` | stack overflow | `OUT_OF_FUEL` |
  | `deep definitions` | 7 | `OUT_OF_FUEL` | accepted | `OUT_OF_FUEL` |
  | | 5,000 | `OUT_OF_FUEL`, 1.51 s | stack overflow, 1,683 MB | `OUT_OF_FUEL`, 1.56 s |

  The least `--fuel` for `examples/surface/ClosedNumbers.fj` is 888 now and 888 with the trial. With `--fuel 100000000` and a stack of 8 MB (`ulimit -s`), `f n` with `f (succ k) = neg (f k)` checks at 1,000,000 now and overflows the stack at 1,400,000. With the trial it checks at 600,000, with 1,129 MB in place of 691 MB, and overflows at 700,000.
- **Cost of a step without sharing:** from `append` at 200 and 400, `--stats` gives 4 allocations a step now, 29 in the first trial, 13 in the third, 16 in the fourth and 26 in the trial. `callgrind` puts about half of the fourth trial's instructions in making and freeing objects. In the first trial, 20% were in `lean_mark_mt`, which `lean_thunk_get_core` calls on each result to mark it for several threads. With that call overwritten by a no-op in the program file, `append` with the second trial took 0.19 s in place of 0.32 s at 1,000. The table has no such marking.
- **Single modules:** each of the 169 modules was elaborated and checked alone, over the checked interfaces of its imports. The sums are 69.8 s now and 70.1 s with the trial for elaborating, and 22.0 s and 21.1 s for checking. The best of five runs for checking those that looked slowest or fastest, now and with the trial: `Numbers.CutsMinMax` 1.28 s and 1.51 s, `Numbers.CutsAdd` 0.79 and 0.93, `Numbers.CutsConstructiveField` 0.86 and 1.02, `Reals.AbsTriangle` 0.23 and 0.22, `Numbers.CutsField` 0.13 and 0.12, `Reals.Dedekind` 0.15 and 0.15, `SyntheticHomotopy.Syllepsis` 0.17 and 0.18, `Foundations.Circle` 0.93 and 0.36.
- **Still exponential, with both:** a pair carried along a path between types at each step. 3.5 s now and 3.0 s with the trial at 24 steps, 59 s and 60 s at 30, imports included:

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
  - A separate function for the old rules spent fuel twice. `eightyCarried` in `examples/surface/ClosedNumbers.fj` then needed 2,048 or less but more than 1,400, and was refused at the default of 1,024.
  - A faster version did not recognize a constructor that one of the old rules had returned, and `uaBeta` in `lib/Foundations/Prelude.fj` was refused. Checking the library found it.
  - The second trial evaluated a definition again at each use, which the review found. The third kept one value for each definition, but not for those with universe parameters.
  - With `Thunk`, a term could need more fuel than now: `ClosedNumbers.fj` needed 969, and two checks in `FeijoaTests/F3.lean` with a limit of 32 needed 48 and 64. In the trial a variable costs no fuel of its own, and they pass as they are.
- **Tests:** `unit_tests`, `boundaries_test`, `boundaries_library_test`, `extraction_test`, `extraction_library_test` and `goal_parity_whole_test` pass with the trial, after these changes to `tests/boundaries.sh`, which are in the patch:
  - The example that is meant to be exponential, `blow`, is no longer. It now calls itself on two different arguments, and one use of it has a larger size.
  - The planted quadratic, which the allocation check has to catch, runs at 16, 32 and 64 in place of 32, 64 and 128. Its first doubling has to look linear, and the trial's start costs less, so the quadratic part shows earlier.

  We did not run the other gates, because the trial is not for merging.
- **Proofs:** [`Model.lean`](../experiments/shared-evaluation/Model.lean), for a language with functions, pairs, numbers with recursion and definitions, and an evaluator with a table that may drop cells:

  ```text
  'machine_sound' depends on axioms: [propext, Quot.sound]
  'machine_complete' depends on axioms: [propext, Quot.sound]
  'machine_mono' depends on axioms: [propext, Quot.sound]
  'fair_of_moved' depends on axioms: [propext, Quot.sound]
  ```

  `machine_complete` has the same fuel on both sides. For the version with `Thunk`, whose model is in this pull request at `9fb7f0f`, the proof had to count the steps of the old evaluation, and gave some amount of fuel.
- **Measuring:** stopping `/usr/bin/time` after a time limit leaves the checker running. Sixty-three such leftovers slowed the first measurements and builds, which were thrown away. The script puts `timeout` inside `time`.
