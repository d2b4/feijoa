# Two small services

Programs that answer requests one after another and remember something in between. Each takes its map and its queue as arguments, so its theorems hold for every implementation, and one line chooses the implementations that run. The implementations in `Runs.fj` are a balanced tree and a queue of two lists. A map by a hash would be slow for clients that choose their names so that they share a hash. The numbers in a request are below 2<sup>63</sup>, so that nobody can keep a service busy with a very long one. Requests and replies are values in the program, and [`Programs.Wire`](../../lib/Programs/Wire.fj) makes a service on bytes from it.

| File | What it has |
| --- | --- |
| [JobQueue.fj](JobQueue.fj) | Clients put jobs in and workers take them out, first come first served. It answers every request like a specification with two lists, and no job is lost or passed over |
| [RateLimiter.fj](RateLimiter.fj) | Each client may do something a limited number of times in any window of time. It answers like a specification that counts in one list, and no client gets more than the limit |
| [Wrong.fj](Wrong.fj) | Queues and formats that are wrong on purpose, and the law that rejects each |
| [Runs.fj](Runs.fj) | The services on bytes with fast parts, for tests and timing |
| [LimiterCost.fj](LimiterCost.fj) | How many steps the rate limiter takes: at most `n * (203 + 39 * c) + 22` for `n` requests from `c` clients, over a map that is a list (`limits_cost`) |
| [LimiterSteps.fj](LimiterSteps.fj) | Written by `feijoa extract --steps-module`: `limits_list_steps`, which returns the number of steps and the replies |
| [LimiterParts.fj](LimiterParts.fj) | A proof that this function is made of the counted parts in the library |

In `JobQueue.fj`, read section 2, which is the specification, and section 5, which has the theorems. The program is section 3 and the proof section 4. Check the file, and run the service:

```sh
roots="--root lib --root examples/services"
.bazel/bin/bin/feijoa check $roots examples/services/JobQueue.fj
.bazel/bin/bin/feijoa extract $roots examples/services/Runs.fj --entry ServiceExamples.Runs.jobs_tree \
  --run '[[0,5, 0,7,2,104,105, 0,2, 1,0, 0,2, 1,0, 0,1, 9]]'
```

Each request has two bytes for its length and then its message. The first puts in job 7 with the content `hi`, the bytes 104 and 105. Two workers then ask for a job, and the last message is not a request. The answer is `[1,0,0,7,2,104,105,1,1,0,1,1,1]`: yes, job 7 with its content, no, and "not a request". A client can tell the replies apart without lengths, because each says itself where it ends.

**What these programs don't do.** They take the whole input as one list and return one list. A program that reads from a socket needs a loop around the service, which [programs with input and output](../../docs/design/programs-with-effects.md) proposes and nobody has built. Only the rate limiter over a list has a proved bound on its steps, and no program has one on its memory.

**After a change of the rate limiter,** write the counting module again, copy its new step into `generated_step` in `LimiterParts.fj`, repair the proof, and check that the bound is one on the extracted program. In the Bazel build, `//:counted_test` and `//:limiter_counted_test` do these checks:

```sh
.bazel/bin/bin/feijoa extract $roots examples/services/Runs.fj --entry ServiceExamples.Runs.limits_list \
  --steps-module ServiceExamples.LimiterSteps --output examples/services/LimiterSteps.fj
.bazel/bin/bin/feijoa check $roots examples/services/LimiterCost.fj
.bazel/bin/bin/feijoa extract $roots examples/services/LimiterCost.fj --entry ServiceExamples.Runs.limits_list \
  --counted-by ServiceExamples.LimiterSteps.limits_list_steps
```

The [report](../../docs/experiments/m12-14-small-service.md) says what is proved, what is only tested, and how fast the services are.
