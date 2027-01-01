# Checkers of other programs' answers

A search can be hard to prove right when its answer is easy to check. Here another program searches, in any language, and gives its answer with a reason. A program in Feijoa tests the reason, and a theorem says that no wrong answer passes. So nobody has to trust the program that searched. The interface is [`Programs.Checker`](../../lib/Programs/Checker.fj).

| File | What it has |
| --- | --- |
| [Colouring.fj](Colouring.fj) | Can a graph be coloured with `k` colours, so that the two ends of each edge differ? A SAT solver answers, and `decide_colours` tests its answer, whether it is yes or no |
| [ShortestPaths.fj](ShortestPaths.fj) | The distance between two vertices of a graph with weights. The reason is a walk and a table of distances, which Dijkstra's algorithm computes anyway. Another agent wrote it from the interface alone |
| [FourColours.fj](FourColours.fj) | A theorem that a solver found: the Grötzsch graph cannot be coloured with three colours |
| [Wrong.fj](Wrong.fj) | Checkers that are wrong on purpose, and the law that rejects each |
| [Runs.fj](Runs.fj) | The checkers on a fast map, for tests and timing |
| [RefutationBound.fj](RefutationBound.fj) | How many steps the checker for SAT proofs takes over a map that is a list: at most `(1 + clauses + work) * (116 + 34 * N)` (`refute_list_cost`) |
| [RefutationSteps.fj](RefutationSteps.fj) | Written by `feijoa extract --steps-module`: `refute_list_steps`, which returns the number of steps and the result |
| [sat.py](sat.py) | Asks the SAT solver CaDiCaL, which comes with Lean, and prints its answer as the checkers read it |

In `Colouring.fj` and `ShortestPaths.fj`, read section 1 for what is claimed and the last section for the theorem. To ask whether a ring of five vertices can be coloured with two colours:

```sh
runs=".bazel/bin/bin/feijoa extract --root lib --root examples/checkers examples/checkers/Runs.fj --entry CheckerExamples.Runs"
ring='[2,[[0,1],[1,2],[2,3],[3,4],[4,0]]]'
$runs.formula --run "[$ring]" > formula.json
python3 examples/checkers/sat.py formula.json > answer.json
$runs.colours --run "[$ring,$(cat answer.json)]"
```

The result is `{"inr":false}`: no, and that is proved. `{"inr":true}` would be yes. If the reason is wrong, the result says where: `{"inl":{"inr":3}}` is the fourth step of the proof, and `{"inl":{"inl":3}}` the fourth clause of the formula. With `--feijoa`, `sat.py` prints the answer as a term, which is how the proof in `FourColours.fj` was made.

**What these checkers don't do.** They say nothing about a question for which the solver finds no answer. The checker for SAT proofs refuses one kind of step in the format LRAT, called RAT, which adds a clause that does not follow from the others. CaDiCaL writes none with its usual settings, and a solver that does can often be told not to. The bound on the steps is for the checker of SAT proofs over a map that is a list. The programs in `Runs.fj` that use the tree have no proved bound, and `tests/steps.py` tests how their steps grow.

`//:checkers_test` runs [`tests/checkers.py`](../../tests/checkers.py), which compares the checkers with others in Python, on right, damaged and false answers. The [report](../../docs/experiments/m12-16-checkers.md) says what is proved, what is only tested, and how fast the checkers are.

A change to the extractor or to `refute` can change the steps. Then `//:refutation_counted_test` fails. Write the module again, and repair `RefutationBound.fj`:

```sh
.bazel/bin/bin/feijoa extract --root lib --root examples/checkers examples/checkers/Runs.fj \
  --entry CheckerExamples.Runs.refute_list --steps-module CheckerExamples.RefutationSteps \
  --output examples/checkers/RefutationSteps.fj
```
