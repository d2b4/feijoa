# A linear step bound for a two-list queue

Removing an item can require reversing an entire list. Even so, the extracted program takes at most `56 * n + 30` steps to process `n` requests from an empty queue. This is an amortized bound. A single request can still be expensive.

| File | Role in the proof |
| --- | --- |
| [Queue.fj](Queue.fj) | `answers_right` shows that the queue returns the same replies as a list-based specification. |
| [QueueSteps.fj](QueueSteps.fj) | The generated function `answers_nat_steps` returns both the step count and the replies for the natural-number entry point. |
| [QueueCost.fj](QueueCost.fj) | `answers_cost` establishes the explicit bound. `answers_linear` derives the linear growth rate. |

For 1,000 requests to remove an item from an empty queue, the measured count is 54,030 steps and the upper bound is 56,030. The [cost model](../../docs/design/program-cost.md#what-a-step-is) defines a step and explains what the count omits.

## Recheck the bound

After [building Feijoa](../../README.md#building), run the following commands from the repository root. The first regenerates `QueueSteps.fj`. The second checks the proof about the generated function. The third verifies that the function counts the steps of the current extracted program.

```sh
feijoa=.bazel/bin/bin/feijoa
$feijoa extract --root lib examples/program_cost/Queue.fj --entry CostExamples.Queue.answers_nat \
  --steps-module CostExamples.QueueSteps --output examples/program_cost/QueueSteps.fj
$feijoa check --root lib examples/program_cost/QueueCost.fj
$feijoa extract --root lib examples/program_cost/QueueCost.fj --entry CostExamples.Queue.answers_nat \
  --counted-by CostExamples.QueueSteps.answers_nat_steps
```

Bazel runs the correspondence check in `//:queue_counted_test`. The test `//:counted_test` compares the checked-in `QueueSteps.fj` with the generated module. See [testing](../../docs/testing.md#counting-functions-adr-33) for the other examples.
