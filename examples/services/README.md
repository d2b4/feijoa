# A job queue and a rate limiter

Each service processes requests in order and maintains state between requests. The proofs compare the implementation with a simpler specification for any map and queue that satisfy the library interfaces. The [wire protocol](../../lib/Programs/Wire.fj) translates between typed requests and byte sequences.

| File | What to look for |
| --- | --- |
| [JobQueue.fj](JobQueue.fj) | Section 2 specifies the service with two lists. Sections 3–5 implement it with a map and a queue and prove that jobs are served in order. A released job returns to the end of the queue. |
| [RateLimiter.fj](RateLimiter.fj) | `limiter_right` establishes agreement with a list-based specification. `at_most_limit` bounds each client's accepted requests in a time window. Earlier timestamps are clamped to the latest time seen across all clients. |
| [Wrong.fj](Wrong.fj) | Deliberately faulty queues and formats, with the laws they violate. |
| [Runs.fj](Runs.fj) | Entry points for testing and timing the implementations. |
| [LimiterSteps.fj](LimiterSteps.fj) | Generated counting function for `limits_list`. |
| [LimiterParts.fj](LimiterParts.fj) | Relates the generated function to the counted library operations. |
| [LimiterCost.fj](LimiterCost.fj) | Proves the step bound for the list-based rate limiter. |

## Run the job queue

After [building Feijoa](../../README.md#building), run these commands from the repository root. The `jobs_tree` entry uses a balanced tree and a two-list queue. The tree avoids the hash collisions that can arise when clients choose job identifiers.

```sh
roots="--root lib --root examples/services"
.bazel/bin/bin/feijoa check $roots examples/services/JobQueue.fj
.bazel/bin/bin/feijoa extract $roots examples/services/Runs.fj --entry ServiceExamples.Runs.jobs_tree \
  --run '[[0,5, 0,7,2,104,105, 0,2, 1,0, 0,2, 1,0, 0,1, 9]]'
```

Each request begins with a two-byte length, most significant byte first. The first request submits job 7 with the payload `hi` (bytes 104 and 105). Two workers then request a job. The last frame contains an invalid request.

The output is `[1,0,0,7,2,104,105,1,1,0,1,1,1]`. The replies indicate, in order, that the submission succeeded, the first worker received job 7, no job was available for the second worker, and the last request was invalid. Each reply's format determines its length.

These entry points take a complete list of bytes and return a list of bytes. A socket-based service would also need an [I/O loop](../../docs/design/programs-with-effects.md).

## Recheck the rate limiter's step bound

For `n` requests whose client IDs all appear in a supplied list of length `c`, `limits_cost` proves an upper bound of `n * (383 + 67 * c) + 36` steps. The theorem covers `limits_list` on typed requests. It leaves the tree implementation, byte encoding, and memory usage outside the bound.

After changing the rate limiter, regenerate the counting module with the first command below. Update `generated_step` in `LimiterParts.fj` to match the generated step and revise the proof as needed. Then run the two checks.

```sh
.bazel/bin/bin/feijoa extract $roots examples/services/Runs.fj --entry ServiceExamples.Runs.limits_list \
  --steps-module ServiceExamples.LimiterSteps --output examples/services/LimiterSteps.fj
.bazel/bin/bin/feijoa check $roots examples/services/LimiterCost.fj
.bazel/bin/bin/feijoa extract $roots examples/services/LimiterCost.fj --entry ServiceExamples.Runs.limits_list \
  --counted-by ServiceExamples.LimiterSteps.limits_list_steps
```

Bazel runs the generation and correspondence checks in `//:counted_test` and `//:limiter_counted_test`. The [service report](../../docs/experiments/m12-14-small-service.md) separates proved properties from test results and benchmarks.
