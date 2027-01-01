# `M12.16`: checkers of answers that other programs compute

- **Date:** 2027-01-01. **Commits:** the pull request that adds this report, and the one after it, with the bound on the steps.
- **Replay:** `bash scripts/verify-lib.sh` checks the library, `python3 tests/checkers.py .bazel/bin/bin/feijoa` compares the checkers with others in Python, `python3 tests/steps.py .bazel/bin/bin/feijoa` counts the steps, and [run.py](m12-16-checkers/run.py) prints the times below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 17, and issue #767. **Design:** [how the library of programming constructs should be built](../design/program-library.md). **Earlier stage for programs:** [M12.14](m12-14-small-service.md).

## Result

A program in any language can search for an answer, and a small program in Feijoa says whether the answer is right, with a proof that it never says so wrongly. The worked case is a SAT solver. No stop condition was met.

- **What was added:** `Checker Right` in [`lib/Programs/Checker.fj`](../../lib/Programs/Checker.fj), which is a test with two proofs, and a checker for both answers of a SAT solver in [`SatChecker.fj`](../../lib/Programs/SatChecker.fj). Two example programs are in [`examples/checkers/`](../../examples/checkers/README.md): graph colouring, which asks the SAT solver, and shortest paths.
- **What it makes possible:** an author turns a question into a formula, and proves that the formula says the same as the question. `through` then gives a checker for the question. The checker also works inside a proof: [`FourColours.fj`](../../examples/checkers/FourColours.fj) proves that a graph cannot be coloured with three colours from what the solver CaDiCaL said, in 4 s.
- **How fast it is:** a proof with 4.3 million hints takes 6.3 s over the tree and 4.3 s over the hash map. The checker that comes with Lean, which is proved right too, takes 0.9 s, so the factor is 4 to 7.
- **Size:** 874 lines and 145 declarations in five modules, without blank and comment lines. The bound on the steps has 839 more in three modules, and it is proved about 79 lines of program. The two examples are 588 lines with their proofs.
- **What it assumes:** nothing. No declaration has an axiom.
- **What it costs:** at most a constant number of steps, and as many as one operation of the map, for each thing that has to be read: a clause of the formula, a literal, a hint, and a literal of a clause that a hint names. This is [proved](#the-bound) for the checker of SAT proofs over any finite map, and for the extracted program over a map that is a list.
- **What is not proved:** the cost of the tree (#734), on which the programs in `Runs.fj` work, and how many steps the other checkers take.
- **Defects:** nothing false was accepted. Two issues are new: the memory that reading JSON takes (#769), and two error messages (#770).

## What the proofs cover

| Property | How it is known |
| --- | --- |
| **Right answers** | |
| A formula whose proof is accepted is false for every assignment of its variables | Proved for every map: `refute_right` |
| A formula whose assignment is accepted is true for that assignment | Proved for every map: `check_model_right` |
| Every formula that is false for all assignments has a proof that is accepted | Proved for every map: `exhaustive_right`. That proof tries all assignments, so the theorem does not say that a short one is accepted |
| Every formula that can be satisfied has an assignment that is accepted | Proved for every map: `check_model_complete` |
| The checker for colours says yes only if the graph has a colouring, and no only if it has none | Proved: `decide_colours_right`. That each answer has a reason that is accepted: `decide_colours_complete` |
| The checker for shortest paths accepts only the length of a shortest walk, or "no way" if there is none, and each right answer has a reason that it accepts | Proved: `shortest_paths` |
| The laws rule out a test that accepts everything, one that refuses everything, one that ignores the hints, and a formula that forgets that each vertex has a colour | Proved: the theorems of `Wrong.fj` |
| The proofs that a real solver writes are accepted | **Not proved.** `tests/checkers.py` has CaDiCaL answer 75 formulas, and all its answers are accepted. Proofs with [RAT steps](#steps-that-are-refused) are refused |
| A refusal names the step or the clause that is wrong | **Not proved.** `tests/checkers.py` compares 289 refusals with a checker in Python that was written from the description of the format |
| The native programs do what the proofs say | Proved up to `CoreIR`, and [trusted from there](../design/extraction.md) |
| **Time** | |
| The steps of the checker for SAT proofs are at most `(1 + clauses + work) * (59 + cost N)`, where `cost N` bounds an operation of the map | Proved for every map: `refute_bound`. For a list `cost N` is `14 + 21 * N`, and `refute_list_cost` is about the extracted program. For the tree, `cost` is **not proved** (#734) |
| Over the tree, the time of `sat` grows with the literals of the clauses that the hints name, each clause counted once for each hint that names it | **Not proved.** `tests/steps.py` counts the steps for proofs with some 150, 300 and 600 hints to clauses of at most two literals |
| The time of `shortest` grows with the number of edges | **Not proved.** `tests/steps.py` counts the steps for graphs with some 150, 300 and 600 edges |
| Whoever writes the reason can slow the checker down by its shape: a short proof that names one long clause again and again takes the square of its length | The bound allows it, and so does every checker for this format that reads each clause that a hint names. With one clause of 800 literals named 800 times, formula and proof are 29 KB and `sat` takes 229 million steps. Compiled, 4,000 literals take 2.0 s. Lean's checker grows in the same way and takes 0.09 s, so our checker is further behind it on long clauses than on the proofs that we [timed](#times) |
| They cannot do it by the numbers that they choose for clauses and variables | Proved over a list, because the bound does not mention them. Over the tree **not proved:** the programs in `Runs.fj` use the tree, for which the [number of comparisons is bounded](m12-12-ordered-maps.md#what-is-proved-about-the-cost) |
| **Memory** | Measured only, see [below](#times) |
| **The world outside** | Unknown. Whether the solver finds an answer, and how long it takes, is outside of the programs |

## What the cost should be

The test is reverse unit propagation with hints ([Cruz-Filipe et al.](../bibliography.md#cruz-filipe-et-al-2017)). For each clause that a proof adds, suppose that the clause is false, and go through the clauses that the hints name. Each of them must leave one literal open, which is then true, or none, which ends the step. So the work is:

- one look-up for each hint, among the clauses,
- one look-up for each literal of a clause that a hint names, among the values,
- one change for each clause that is added or removed, and one for each value that is set.

A solver must search for these clauses. The hints spare the checker the search, so its work is in proportion to the text that the hints point to. Over the tree a look-up takes a constant number of steps, up to about a million entries.

### The bound

[`refute_bound`](../../lib/Programs/RefutationCost.fj) says that the checker for SAT proofs takes at most

```text
(1 + clauses + work) * (59 + cost N)
```

steps. `clauses` is how many clauses the formula has. `work` counts what has to be read of the proof. A step that adds a clause counts one, one more for each of its literals, and for each hint 2 and the length of the clause that the hint names. If the proof gives one number to several clauses, one after the other, the length of the longest counts for each hint with this number. A step that removes clauses counts one, and one more for each of them. `N` is the larger of two numbers: the clauses in the formula and the proof together, and the most literals and hints that one step has. So neither map ever has more entries, and `cost N` is the most that one operation of the map takes then. `refute_bound` computes `work` and `N` from the formula and the proof, so the bound has no other condition. `refute_cost`, from which it follows, allows larger numbers, which an author may know without the proof at hand. The bound holds for every proof, also for one that is refused.

So the list above is proved, up to a constant: nothing is looked at more often than it says. The proof is for any map whose costs are known (`CountedMap`, [Programs/MapCost.fj](../../lib/Programs/MapCost.fj)), and the cost of the map enters only through `cost`. The map that is a list has `cost N = 14 + 21 * N`. For it, [`RefutationBound.fj`](../../examples/checkers/RefutationBound.fj) shows that the counted checker is the function that `feijoa extract --steps-module` writes, and `//:refutation_counted_test` checks that this function counts the steps of the extracted program.

On the accepted proofs that `tests/checkers.py` tries, the bound is 4.8 to 9.6 times the steps that the program takes. One reason is that a look-up in a list stops when it finds the key.

**What is left** is the cost of the tree. Its operations cut and join rows, and nobody has proved how many steps that takes (#734). Once the tree has a `CountedMap`, the bound for the checker follows, and only the equation with the generated function is new work. Over the tree that function is long: its module has [about 8,000 lines](../design/program-cost.md#what-is-open) for a program with a tree.

### Measured steps

For shortest paths, the test looks up both ends of each edge once, and each edge of the walk once.

The steps in this report are from after the extractor learned to write functions out where they are called ([#615](https://github.com/d2b4/feijoa/issues/615)). Before that the programs took 1.8 times as many, and the bound was `(1 + clauses + work) * (116 + 34 * N)` over a list. The [times](#times) are from before.

| Program | Steps for n = 50 | 100 | 200 |
| --- | ---: | ---: | ---: |
| `sat`: a proof with n steps of two hints and one of n hints | 349,730 | 810,408 | 1,627,405 |
| `shortest`: a graph with n vertices and 3n edges | 228,064 | 492,806 | 1,034,621 |

## Times

Native programs compiled with `leanc -O3` on a cloud machine with 4 cores. The times are for the test alone, without reading the files, the best of three runs. CaDiCaL wrote the proofs. "By hand" is the same test with Lean's `Std.HashMap`, without a proof. It differs in one point: it refuses a hint whose clause has a literal that is true already, and ours counts that literal as open. On these proofs all four agree. "Lean's checker" is the one that the tactic `bv_decide` uses. It is proved right in Lean and works on arrays that are changed in place.

| Formula | Steps | Hints | `sat`, tree | over the hash map | by hand in Lean | Lean's checker |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| random, 250 variables | 80,544 | 1,590,339 | 1.87 s | 1.45 s | 0.38 s | 0.33 s |
| 9 pigeons, 8 holes | 49,570 | 573,736 | 0.69 s | 0.44 s | 0.13 s | 0.11 s |
| 10 pigeons, 9 holes | 327,418 | 4,300,094 | 6.30 s | 4.26 s | 1.17 s | 0.94 s |

| Graph | `shortest`, tree | by hand in Lean |
| --- | ---: | ---: |
| 10,000 vertices, 30,000 edges | 0.030 s | 0.002 s |
| 100,000 vertices, 300,000 edges | 0.45 s | 0.03 s |

**Whole programs take longer, because of their input.** Extracted programs read JSON, and hold it as a list of characters. The proof about ten pigeons is 69 MB of JSON, and the whole program takes 9.0 s and 1.9 GB. With a reader that we wrote for the measurement, the test itself adds less than 1 MB to what the formula and the proof take. This is a defect of the JSON reader (#769), and every extracted program has it.

The code of `sat` is 1.2 MB of Lean and takes 45 s to compile, against 8 s over the hash map, because the six levels of the tree are written out for each operation.

## Steps that are refused

LRAT has a second kind of step, RAT, which adds a clause that does not follow but does no harm either. Our checker refuses it. CaDiCaL's authors write that neither their solver nor any of the best solvers of the last two competitions used such reasoning ([Pollitt et al.](../bibliography.md#pollitt-et-al-2023)), and none of the proofs that we had it write has one. What is lost: proofs of solvers that break symmetries, which can be much shorter. A user of such a solver would be the reason to add RAT steps, and `refute` is the only part that would change.

## How others do it

| | What is checked | Proved in | RAT | A proof that each true claim has an accepted witness |
| --- | --- | --- | --- | --- |
| Here | LRAT, and any `Checker` | Feijoa | no | yes |
| [Cruz-Filipe et al.](../bibliography.md#cruz-filipe-et-al-2017) | LRAT | Coq and ACL2 | yes | none in the paper |
| [cake_lpr](../bibliography.md#tan-heule-and-myreen-2021) | LRAT, and LPR, which is stronger | HOL4, down to the machine code | yes | none in the paper |
| [Philipp](../bibliography.md#philipp-2026) | LRAT, and formats for SMT and answer sets | Isabelle/HOL, and Verus | yes | no, as completeness is "not a goal" |
| Lean's `bv_decide` | LRAT | Lean | yes | none beside it |

- **Why prove that true claims can be accepted.** Without it, a test that refuses everything is a checker. Philipp names this gap: a checker that refuses valid proofs on purpose still satisfies his theorem. `complete` closes only a part of it, since it speaks of one proof for each formula. That the proofs of a certain solver pass is still tested and not proved.
- **Why not prove the solver.** [McConnell, Mehlhorn, Näher and Schweitzer](../bibliography.md#mcconnell-et-al-2011) give the reasons: the checker is short where the search is long, it protects also against a wrong algorithm, and the search can be changed without a new proof.
- **Checkers need the proof too.** Philipp found errors in three checkers that are in use, each of which accepted a proof for a formula that can be satisfied. One of them accepts the empty clause without looking at its hints, which is the third wrong checker in [`Wrong.fj`](../../examples/checkers/Wrong.fj).
- **The checker uses its own copy of the question.** McConnell et al. warn that the program that searches could change the input. Here the formula comes from `as_formula`, inside the checker. `tests/checkers.py` gives a proof for one graph to the checker with another, and it is refused. Our first encoder in Python listed some clauses in another order, and its proof was refused at the first step.

For shortest paths, McConnell et al. need a further number for each vertex when a weight can be 0. The client here avoids it, because its witness is a walk for the one vertex that is asked about.

## The client by another agent

An agent that had seen neither the SAT checker nor this report wrote `ShortestPaths.fj` from `Programs.Checker` alone. It did not need to look inside another checker. What it asked for, and what came of it:

- **Lemmas for tests that are made of smaller tests.** It had written `unless` and `first_failing` itself. They are in the library now, and its file is 40 lines shorter.
- **`through` with the identity,** to put a claim in other words, is now `restated`.
- **The checker inside a proof ran out of fuel** over the hash map. The header of `Checker.fj` says to use the map that is a list there.
- **Messages.** When a computed test fails inside a proof, Feijoa does not show its value (#770).

By its author's count, 230 of the 385 lines of proof are for the claim that every right answer has a reason. That is the price of `complete` where the reason comes from an algorithm.

## What slowed the work down

- **A declaration takes every hypothesis of its section** once `include` names one. Functions that did not need the map had to move in front of the section, and the errors at their uses did not say why.
- **One look-up in the source became several copies of the tree.** The first version had 2 MB of Lean and Lean gave up on it. Each look-up and each change now stands at one place, because the changes of a step wait in a list until the next one. This made the program less than half as long.
- **Extraction loads the library first.** Each run of an entry takes 6 to 7 s, of which 3 s are for the imports. The tests put many questions into one run.
