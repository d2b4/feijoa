# 2026-12-30 — An evaluator that computes each value once, tried (#623)

- **Question:** Does running the kernel's evaluator in an environment with shared values remove the doubling in [issue 623](https://github.com/d2b4/feijoa/issues/623), and can the kernel's proofs follow? The [proposal](../design/shared-evaluation.md) draws the conclusions.
- **Change:** none to the product. The trial is [`trial.patch`](../experiments/shared-evaluation/trial.patch), for `f560fda`. It attaches the new evaluator to the old one with `implemented_by`, so the proofs still speak of the old one and say nothing about the trial.
- **Cause:** `natRec` on `succ k` puts the term `natRec C z s k`, not yet computed, in each place where the step uses the recursive result. Function application copies its argument in the same way, so a function that uses its argument twice doubles the time too.
- **Versions:** "first trial" is the version that this pull request had at `5ea8b83`, "second trial" the one at `ea582a6`, "third trial" the one at `9fb7f0f`. They delay values with Lean's `Thunk`. "Fourth trial" is the one at `3ad9322`, with a table that keeps every cell. "Fifth trial" is the one at `5e522ca`, which drops cells after each evaluated part. "Trial" is the patch as it is now, which drops them whenever the table is full. "Now" is `f560fda`.
- **Run time:** [`measure.py`](../experiments/shared-evaluation/measure.py) times the programs. Processor time and peak memory, 4-core cloud worker. One run each, `--fuel 200000`:

  | Program | Size | Now | Trial |
  | --- | ---: | ---: | ---: |
  | `twice`: recursive result used twice | 20 | 0.84 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 24 MB |
  | `function`: through a function that uses its argument twice | 20 | 1.10 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 26 MB |
  | `pair` | 1,000 | over 30 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 26 MB |
  | `accumulator`, used twice | 20 | 0.74 s | 0.00 s |
  | | 4,000 | over 30 s | 0.01 s, 26 MB |
  | `definitions`, each used twice | 22 | 3.38 s | 0.00 s |
  | | 200 | over 30 s | 0.01 s, 18 MB |
  | The same with a universe parameter on each | 20 | 0.60 s | 0.00 s |
  | | 200 | over 30 s | 0.00 s, 18 MB |
  | `lets`, each used twice | 20 | 1.54 s | 0.00 s |
  | | 200 | over 30 s | 0.03 s, 18 MB |
  | `number lets` | 20 | 3.63 s, 182 MB | 5.74 s, 184 MB |
  | | 22 | 15.4 s, 686 MB | 23.3 s, 687 MB |

  Programs that use nothing twice, the best of three runs, `--fuel 2000000`. The third trial was measured on an earlier occasion:

  | Program | Size | Now | Third trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `append` | 1,000 | 0.04 s | 0.34 s | 0.20 s |
  | | 4,000 | 0.80 s | 6.5 s | 3.45 s |
  | `carry` | 100,000 | 0.11 s, 83 MB | 0.38 s | 0.20 s, 212 MB |
  | `parity` | 100,000 | 0.07 s, 124 MB | 0.16 s | 0.16 s, 238 MB |
  | `branch` | 17 | 0.28 s, 14 MB | 0.09 s | 0.10 s, 18 MB |

  The first trial took 0.83 s and 16.3 s for `append`, the fourth 0.11 s and 2.53 s, and the fifth 0.16 s and 3.78 s.

  The search for a repeated value, imports included, at the default `--fuel`, with the library of [pull request 621](https://github.com/d2b4/feijoa/pull/621):

  | Values | Now | Trial |
  | ---: | ---: | ---: |
  | imports alone | 1.91 s, 41 MB | 1.82 s, 58 MB |
  | 11 | 2.03 s, 111 MB | 1.80 s, 58 MB |
  | 15 | 4.24 s, 1,349 MB | 1.88 s, 60 MB |
  | 17 | 8.38 s, 5,436 MB | 1.93 s, 60 MB |
  | 40 | not run | 2.57 s, 84 MB |
  | 60 | not run | 5.92 s, 166 MB |
  | 100 | not run | 31.4 s, 628 MB |

  Imports alone took 1.65 s to 1.97 s in three runs of the trial.

  `lib/Lib.fj` from source, side by side, four times: 89.0, 86.6, 96.1 and 97.5 s now, and 92.3, 95.9, 91.2 and 99.5 s with the trial, with the same output of 3,725 lines. Peak memory 284 MB and 294 MB.
- **Memory, found in the fourth review:** the fourth trial kept every cell until the evaluation ended, so its memory grew with the number of steps. The review found it with `loop`. `sum loop` has sums in place of truth values:

  | Program | Size | Now | Fourth trial | Fifth trial | Trial |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | `loop` | 2,000 | 1.67 s, 17 MB | 3.16 s, 968 MB | 3.16 s, 18 MB | 4.70 s, 23 MB |
  | | 4,000 | 8.07 s, 19 MB | 17.1 s, 3,815 MB | 15.4 s, 22 MB | 18.9 s, 30 MB |
  | | 8,000 | 38.7 s, 23 MB | not run | 61.4 s, 30 MB | 94.9 s, 41 MB (before the last repair) |
  | `sum loop` | 2,000 | 3.11 s, 17 MB | 3.40 s, 906 MB | 3.70 s, 27 MB | 4.77 s, 23 MB |
  | | 4,000 | 11.0 s, 19 MB | 14.9 s, 3,573 MB | 16.0 s, 36 MB | 20.1 s, 30 MB |
  | `branch` | 24 | 37.2 s, 14 MB | not run | 11.8 s, 18 MB | 15.3 s, 18 MB |

- **Memory, found in the fifth review:** the fifth trial dropped cells only when it had evaluated a part, and only those made since the part began. The review found a program where that is not enough, `nth (rev (rev (upto n))) (n - 1)`, here `reverse`. `sort` is insertion sort. `read twice` reads the reversed list to its end and then its sixth element. It comes from our own search for programs that would defeat the repair:

  | Program | Size | Now | Fifth trial | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `reverse` | 1,000 | 0.36 s, 17 MB | not run | 0.73 s, 44 MB |
  | | 2,000 | 1.75 s, 17 MB | 6.8 s, 1,103 MB | 3.90 s, 45 MB |
  | | 4,000 | 6.36 s, 21 MB | 31.6 s, 4,203 MB (in the review) | 15.0 s, 51 MB |
  | `sort` | 1,000 | 0.37 s, 18 MB | not run | 1.09 s, 55 MB |
  | | 2,000 | 1.49 s, 19 MB | not run | 4.88 s, 57 MB |
  | | 4,000 | 5.94 s, 25 MB | not run | 21.1 s, 83 MB |
  | `read twice` | 2,000 | 1.34 s, 18 MB | not run | 6.57 s, 45 MB |
  | | 3,000 | 3.4 s, 22 MB | 16.5 s, 2,992 MB | not run |
  | | 4,000 | 5.86 s, 22 MB | not run | 26.9 s, 51 MB |

  What kept the memory, in the order in which we found it:
  1. A cell with a value kept the term that it came from, and with it the list before the step.
  2. Cells from before the part under way were never dropped. The review suggested keeping a list of the older cells that a part had written to. That alone saved a fifth (906 MB in place of 1,103 MB at 2,000), because of the first and the third cause.
  3. Environments kept variables that the term does not read, such as the list that a `match` takes apart.
  4. In `read twice`, the result mentions a list in the form from before its evaluation. Starting again and keeping every term took 1,606 MB at 3,000, keeping only the missing ones 714 MB, and dropping also the values of cells of which only the term is needed 51 MB.

  Fourteen more programs over lists, pairs and functions stay within a few times of today's memory. To test the collection itself, we built a version that collects from 32 cells on and drops terms from 40 on. It checks the library and 104 small programs with the same output. Five times in the library, an evaluation there starts again, once until it keeps every term.

  An evaluation can run inside another one. At first each could start again three times, so the runs would have multiplied with the nesting. Now only the outermost can, and one inside another starts again once. This changed no time in the tables by more than they vary.
- **Time of a collection, found in the sixth review:** each collection read the terms of all waiting steps, to find the variables that they need. A loop below 2,000 waiting steps with large terms then paid for all of them again and again. The review found it with `large waiting`. The size is the number of parts of the term, and 1,024 parts are 25 KB of source:

  | Program | Size | Now | Before the repair | Trial |
  | --- | ---: | ---: | ---: | ---: |
  | `large waiting` | 1 | 0.38 s, 157 MB | 0.22 s, 208 MB | 0.19 s, 205 MB |
  | | 64 | 0.40 s, 203 MB | not run | 0.26 s, 205 MB |
  | | 256 | 0.39 s, 349 MB | not run | 0.38 s, 207 MB |
  | | 1,024 | 0.84 s, 925 MB | 29.0 s, 210 MB | 0.84 s, 209 MB |
  | `large loop` | 64 | 8.93 s, 156 MB | not run | 0.22 s, 202 MB |
  | | 1,024 | over 60 s | 0.24 s, 208 MB | 0.26 s, 207 MB |

  A waiting step, a cell and the value of a definition now each remember which variables they need. A waiting step keeps the answer in a `Thunk`, which is harmless here because it uses no fuel. This makes two more objects for each waiting step, and `append` at 4,000 took 3.83 s in place of 3.32 s, the best of three runs of each, one after the other. With 20,000 waiting steps the program takes 6.1 s and 277 MB, and 5.9 s and 8,034 MB now. Large terms in list cells or in the value of a definition were not slow before the repair either.
- **Depth, found in review:** at the default `--fuel`, the third trial followed programs so deep that the stack overflowed. The review found it with `deep definitions`. `nested` shows that definitions are not needed for it:

  | Program | Size | Now | Third trial | Trial |
  | --- | ---: | --- | --- | --- |
  | `nested` | 7 | accepted | accepted | accepted |
  | | 20 | `OUT_OF_FUEL` | accepted, 3.05 s, 1,342 MB | `OUT_OF_FUEL` |
  | | 24 | `OUT_OF_FUEL` | stack overflow | `OUT_OF_FUEL` |
  | `deep definitions` | 7 | `OUT_OF_FUEL` | accepted | `OUT_OF_FUEL` |
  | | 5,000 | `OUT_OF_FUEL`, 1.47 s | stack overflow, 1,683 MB | `OUT_OF_FUEL`, 1.37 s |

  The least `--fuel` for `examples/surface/ClosedNumbers.fj` is 888 now and 888 with the trial. With `--fuel 100000000` and a stack of 8 MB (`ulimit -s`), `f n` with `f (succ k) = neg (f k)` checks at 1,000,000 now and overflows the stack at 1,400,000. With the trial it checks at 550,000, with 1,223 MB, and overflows at 600,000.
- **Cost of a step without sharing:** from `append` at 200 and 400, `--stats` gives 4 allocations a step now, 29 in the first trial, 13 in the third, 16 in the fourth, 26 in the fifth and 21 in the trial. `callgrind` puts about half of the fourth trial's instructions in making and freeing objects. In the first trial, 20% were in `lean_mark_mt`, which `lean_thunk_get_core` calls on each result to mark it for several threads. With that call overwritten by a no-op in the program file, `append` with the second trial took 0.19 s in place of 0.32 s at 1,000. The table has no such marking.
- **Single modules:** each of the 176 modules was elaborated and checked alone, over the checked interfaces of its imports. The sums are 76.2 s now and 73.5 s with the trial for elaborating, and 22.2 s and 23.1 s for checking. The largest differences in checking, one run each: `Numbers.CutsMinMax` 1.28 s now and 1.71 s with the trial, `Foundations.Circle` 1.04 s and 0.47 s.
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
  'fair_of_kept' depends on axioms: [propext, Quot.sound]
  ```

  `machine_complete` has the same fuel on both sides. For the version with `Thunk`, whose model is in this pull request at `9fb7f0f`, the proof had to count the steps of the old evaluation, and gave some amount of fuel.
- **Measuring:** stopping `/usr/bin/time` after a time limit leaves the checker running. Sixty-three such leftovers slowed the first measurements and builds, which were thrown away. The script puts `timeout` inside `time`.
