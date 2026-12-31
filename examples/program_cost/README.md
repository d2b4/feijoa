# A program with a proved cost

A queue made of two lists, and a program that serves a list of requests with it. One request can take many steps, because taking an item out sometimes turns a whole list round. All of them together take a number of steps that is linear in the number of requests, and that is proved for the extracted program ([how](../../docs/design/program-cost.md)).

| File | What it has |
| --- | --- |
| [Queue.fj](Queue.fj) | The program, and a proof that it answers as a queue should (`answers_right`). Nothing in it is about cost |
| [QueueSteps.fj](QueueSteps.fj) | Written by `feijoa extract --steps-module`: `answers_nat_steps`, which returns the number of steps and the answers |
| [QueueCost.fj](QueueCost.fj) | The proof that `n` requests take at most `56 * n + 30` steps (`answers_cost`), so the program is linear (`answers_linear`) |

**How close the bound is:** 1,000 requests that all take from the empty queue run 54,030 steps, and the bound is 56,030.

Write the counting module again after a change of the program, check the proof, and check that the bound is one on the extracted program:

```sh
feijoa=.bazel/bin/bin/feijoa
$feijoa extract --root lib examples/program_cost/Queue.fj --entry CostExamples.Queue.answers_nat \
  --steps-module CostExamples.QueueSteps --output examples/program_cost/QueueSteps.fj
$feijoa check --root lib examples/program_cost/QueueCost.fj
$feijoa extract --root lib examples/program_cost/QueueCost.fj --entry CostExamples.Queue.answers_nat \
  --counted-by CostExamples.QueueSteps.answers_nat_steps
```

In the Bazel build, `//:queue_counted_test` runs the last command, and `//:counted_test` compares `QueueSteps.fj` with what the first one writes.
