# 2026-12-30 — Counting the Steps of Extracted Programs, and Proving Bounds on Them

- **Question:** Does a count of steps on the extracted program follow its real running time, and can an author prove a bound on it in Feijoa? The conclusions are in the [proposal](../design/program-cost.md) and [ADR-33](../decisions/adr-33-program-cost.md).
- **Base:** `1322fb8`. Nothing in Feijoa was changed.
- **Files:** [`docs/experiments/program-cost/`](../experiments/program-cost/run.py). `CountSteps.lean` evaluates a `CoreIR` program and counts its steps. `Quote.lean` writes the same count as a Feijoa function. `Queue`, `Robin` and `Merge` are the programs, and `AnswersBound`, `RobinBound` and `MergeBound` the proofs about them. `Steps` and `QueueSteps` are what a library could hold.
- **Proofs:** `answers_bound`, `robin_bound` and `merge_bound` check with no assumptions, in 1.1, 5.0 and 1.4 s with their imports.
- **The two counts agree** on six inputs. `Quote.lean`, which writes the Feijoa function, is not proved.
- **Proved in Lean,** in `Tie.lean`: the count is itself a `CoreIR` program (`eval_count`, with `propext` and `Quot.sound`), and it returns the program's own result (`steps_same`, with `propext`). The first review of the proposal asked what ties the generated function to the count. These are two of the [three statements](../design/program-cost.md#what-ties-a-bound-to-the-program) that do.
- **The kernel does not see that two orders of adding are equal.** We printed that `CoreIR` program form by form as Feijoa text and asked for the equation with the function of `Quote.lean`, for all inputs. Feijoa accepted the text and refused the equation for all three programs, with `PATH_BOUNDARY_MISMATCH`. The printer is not kept.

Steps, and native instructions counted by callgrind (`leanc -O3`, with about 2.9 million for start-up). The steps repeat exactly between runs, and the instructions to within about 0.1%.

| Program | Input | Steps | Instructions |
| --- | --- | ---: | ---: |
| `Sort.mergeNat`, the textbook merge | two lists of 4, 6, 8, 10 | 2,326; 25,016; 292,730; 3,620,286 | 2.9; 3.4; 8.7; 74.7 million |
| `Sort.mergeDNat`, the same with a delayed recursion | two lists of 50, 100, 200, 400 | 6,043; 17,093; 54,193; 188,393 | 4.0; 6.7; 16.9; 55.9 million |
| `Merge.mergeF`, one recursion on a number | two lists of 50, 100, 200, 400 | 4,473; 8,923; 17,823; 35,623 | 3.3; 3.7; 4.6; 6.5 million |
| `Queue.answers` | 100, 200, 400, 800 commands | 4,936; 9,836; 19,636; 39,236 | does not compile (#591) |
| `Robin.robin` | 50, 100, 200, 400 turns | 2,459; 4,759; 9,359; 18,559 | 2.9; 3.0; 3.1; 3.3 million |
| `Adv.digitsOf`, repeated squaring | 4, 8, 12, 16, 20 squarings | 49; 73; 97; 121; 145 | 2.9; 2.9; 2.9; 4.3; 52.2 million |
| `Adv.one` | 20, 40, 80 | 155; 295; 575 | 2.9 million each |
| `Adv.lets`, four of those, each using both parts of the pair before | 20, 40, 80 | 4,663; 9,143; 18,103 | 3.0; 3.2; 3.6 million |
| `Adv.passed`, the same with each pair passed to a function | 20, 40, 80 | 2,191; 4,291; 8,491 | 3.0; 3.2; 3.6 million |
| `Share.shared` | a slow value of size 50, 100, 200, used 20 times | 7,626; 14,626; 28,626 | 3.5; 4.0; 5.2 million |
| `Share.unshared` | the same, computed at each use | 7,743; 14,743; 28,743 | 3.5; 4.0; 5.2 million |

- **Found:** [#591](https://github.com/d2b4/feijoa/issues/591), [#592](https://github.com/d2b4/feijoa/issues/592) and [#593](https://github.com/d2b4/feijoa/issues/593). `mergeDNat` is the merge that Danblick's [first drafts](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/programs/first-drafts.md) prove to make at most `2n - 1` comparisons. Its times there, 0.07 s for 500 items and 0.59 s for 2,000, already grew faster than the size, and nobody remarked on it.
- **Passing a shared pair to a function** removes the copies: `Adv.passed` has 4 where `Adv.lets` has 15. The native programs of the two take the same number of instructions, to within about 0.1%, so Lean's compiler seems to merge copies of this shape. `Share.shared` and `Share.unshared` also take the same, and there it means that nothing was shared.
- **A wrong count is refused.** Our first equation for the queue was off by one step, and one for the merge added up the same total in another order. Feijoa refused both with `PATH_BOUNDARY_MISMATCH`. The second shows that `parts` has to follow the shape of the generated function and not only its value.
- **Running a generated function is slow.** `extract --run` on it took 5 to 16 s for small inputs. For the scheduler with two jobs the reviewer measured 4.7 s for 4 turns, 12.4 s for 10 and more than 120 s for 12. Writing `bnd` with a `let` changed nothing there or in our repetition with 4 and 10 turns, so the cause is #593. Writing the second part of `bnd` as a separate function, `sel (fst m) (k (snd m))` with `def sel {Y : U 0} (a : Nat) (r : Nat * Y) : Nat * Y := (add a (fst r), snd r)`, did not help either: 10 turns did not finish in 60 s. Why is not traced. The count in Lean has no such trouble.
- **What this does not show:** that the generated function always agrees with the count, or that the count's result is always the program's. No larger program was tried, no other author has tried it, and no change to the extractor has been made while proofs like these existed.
- **Replay** on commit `540fbf4`, the last one whose `CoreIR` these files know, in about a minute with a warm build, and valgrind installed for the last column:

  ```sh
  bash scripts/bazel.sh build //:feijoa
  bash scripts/bazel.sh run //:lean_env -- python3 $PWD/docs/experiments/program-cost/run.py $PWD /tmp/program-cost
  ```
