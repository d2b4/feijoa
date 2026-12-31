# `M12.14`: parts for a small service

- **Date:** 2026-12-31. **Commits:** the pull request that adds this report.
- **Replay:** `bash scripts/verify-lib.sh` checks the library, `bash tests/extraction.sh --filter "services"` runs the comparison with Python, `python3 tests/steps.py .bazel/bin/bin/feijoa` counts the steps, and [run.py](m12-14-small-service/run.py) prints the times below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 15, and issue #715. **Design:** [how the library of programming constructs should be built](../design/program-library.md). **Earlier stage:** [M12.13](m12-13-modules-matrices.md).

## Result

The library has the parts from which a user can build a program that answers requests on bytes, with a proof about every input. This is the first of two steps: how long such a program takes is tested here, and is to be proved in the second. No stop condition was met.

- **What was added:** queues, message formats, and services with a way to prove that one service answers like another, in [`lib/Programs/`](../../lib/Programs/Service.fj). Two example services are in [`examples/services/`](../../examples/services/README.md): a job queue with the commands of [beanstalkd](../bibliography.md#beanstalk-protocol), and a rate limiter.
- **What it makes possible:** an author writes a short service that is easy to read, as the specification, and a fast one over a map and a queue. One theorem relates a single step of the two. The library then gives the same replies for all requests, on bytes too, also for messages that nobody can read.
- **How fast it is:** 100,000 jobs, which are 400,000 requests on bytes, take 1.2 s and 177 MB. A program written by hand in Lean takes 0.15 s, so the factor is 8. Most of the difference goes [into the bytes](#where-the-factor-comes-from).
- **Size:** 1,053 lines and 180 declarations in five modules, without blank and comment lines. The two examples are 778 lines with their proofs.
- **What it assumes:** nothing. No declaration has an axiom.
- **What is not proved:** time and memory. Nobody has built the loop that connects such a service to a file or a socket.
- **Defects:** nothing false was accepted. Three causes of slowness were found: #711, #714 and #716.

## What the proofs cover

| Property | How it is known |
| --- | --- |
| **Right answers** | |
| The job queue answers all requests as two plain lists of jobs would | Proved for every map and every queue: `job_queue_right` |
| Workers get the jobs in the order in which they joined, none is lost, and none is given out twice unless it was released | Proved for every map and every queue: `first_come_first_served` |
| The rate limiter answers all requests as one list of allowed requests with a count would | Proved for every map and every queue: `limiter_right` |
| No client is allowed more than the limit in any window of time, by the clock of the service | Proved: `at_most_limit`. If the times never go down, the clock changes nothing: `by_clock_in_order` |
| On bytes, both answer every input as their specifications do | Proved: `job_server_right`, `limiter_server_right` |
| A client that writes requests in the format gets the replies of the specification | Proved: `job_server_answers`, `limiter_server_answers` |
| Every value reads back from its bytes, and only the bytes that the format writes are read | Proved for every format: `decode_enc`, `decode_only` |
| Every byte of the input belongs to a message or to the unfinished rest | Proved: `input_is_frames` |
| The laws rule out a stack, a queue that loses items, one that says that nothing waits, a format that reads one value from two inputs, and one that does not say where a value ends | Proved: the theorems of `Wrong.fj` |
| The native programs do what the proofs say | Proved up to `CoreIR`, and [trusted from there](../design/extraction.md). Tested on 32 streams of up to 3,000 messages, some of them spoiled, against models in Python that were written from the description of the format ([tests/services.py](../../tests/services.py)) |
| **Time** | |
| The time grows with the number of requests, if the numbers in them are short | **Not proved.** `tests/steps.py` counts the steps for 25, 50 and 100 jobs and for 50, 100 and 200 requests to the rate limiter |
| The time grows with the length of a message | **It does not** for a message with a long number, which takes [quadratic time](#a-message-that-takes-half-a-second) |
| **Memory** | Measured only, see [below](#times). The rate limiter never forgets a client, so it grows with their number |
| **The world outside** | Unknown. A connection that stalls, a disk that fails and a restart are outside of the programs |

## What the cost should be

The operations are standard, and so are their costs:

- **A queue** adds at one end and takes at the other. The one with [two lists](../bibliography.md#okasaki-1998) takes constant time for each operation, on average over any sequence in which each queue is used once.
- **A map** by a hash looks at a few levels of a tree, as long as few keys share a hash ([finite maps](m12-10-finite-maps.md)).
- **The rate limiter** keeps the times of each client in a queue. Each time enters once and leaves once, so all requests together do a constant number of queue operations each on average, whatever the limit is.
- **Reading and writing** should take time in proportion to the number of bytes.

So a service should take a constant number of steps for each request of bounded length, on average. Step 2 is to prove this for a whole run, with [the counting function](../decisions/adr-33-program-cost.md) that is being built. Until then the numbers here are tests.

| Program | Steps for n = 10 | 100 | 1,000 |
| --- | ---: | ---: | ---: |
| `day_hash`: n jobs come in, and each is taken, looked at and finished, on bytes | 140,204 | 1,563,699 | 16,441,630 |
| `day_hash_only`: the same without the bytes | 63,954 | 695,776 | 7,096,575 |
| `ticks_hash`: n requests of one client to the rate limiter, on bytes, with a limit of n | 25,008 | 250,728 | 2,761,764 |

## Times

Native programs compiled with `leanc -O3` on a cloud machine with 4 cores. Each time is the best of three runs of the whole process, printed by `run.py`. [Baseline.lean](m12-14-small-service/Baseline.lean) does the work of `day_hash` with Lean's `Std.HashMap` and arrays of bytes.

| Program | 1,000 | 10,000 | 100,000 |
| --- | ---: | ---: | ---: |
| `day_hash`, four requests for each job | 0.012 s | 0.096 s | 1.214 s, 177 MB |
| Written by hand in Lean | 0.005 s | 0.018 s | 0.150 s, 33 MB |
| `day_hash_only`: without the bytes | 0.005 s | 0.024 s | 0.229 s, 53 MB |
| `ticks_hash`, one request for each | 0.004 s | 0.012 s | 0.119 s, 37 MB |

The code of `day_hash` is 169 KB of Lean and takes 5 s to compile.

### Where the factor comes from

About a second of the 1.2 s goes into the bytes. A digit of seven bits needs a comparison, a remainder and a quotient by a fixed number, and the extracted program takes 13, 62 and 51 steps for them, where an addition takes 5 (#714). Lists of bytes, with an object for each, are most of the memory.

## What testing found that the proofs did not

All three programs below were proved right.

### Every step was done twice

The first version of the loop took a step from the service by its field, and the extracted program computed each step two times. The extractor shares the value of a `let`, but not when it comes through a structure that has a type as a parameter (#711). The loop now takes the step as an argument, and a run over bytes that ask for nothing went from 1,331 steps to 730.

### Looking at the first item took it out

The interface of queues at first had `pop` and no way to look. The rate limiter took out the oldest time, saw that it was still recent, and kept the queue from before. With two lists, `pop` may turn a long list around, and this work was thrown away and done again at the next request. So 10, 100 and 1,000 requests took 1,743, 44,673 and 3,146,973 steps. The average cost of the two lists holds only when each queue is used once.

`Queue` now has `first`, and `drop_front` takes out items while they pass a test. The program became 86 lines shorter and the steps grow in proportion. `tests/steps.py` has the case that was slow.

### A message that takes half a second

The format of numbers has no limit on their length, and reading adds one digit at a time to a number that grows. One request with a number of 65,000 digits takes 0.54 s, and half the digits take 0.16 s. The count of steps does not show it, because an addition is one step at any length. A frame has at most 65,535 bytes, so this is the worst that one message can do, but a client who sends such messages costs the service roughly 25 times as much for each byte as others do (#716). Protocol Buffers and WebAssembly limit the length of their numbers. We will add a format with a limit in step 2, before the bound, which is false without it.

## The client written by someone else

Another agent wrote the rate limiter from the interfaces alone, proved it, and never had to look inside an implementation. It reported the slow first version above, and its complaints changed the library:

- **`first`, `drop_front` and `find_or_put` are there because of it,** and so are `by_test`, `by_option` and `at_answers`, which replace the steps that it repeated in each proof by cases.
- **What it asked for and did not get:** reading and changing an entry of a map in one pass, the number of items of a queue, a format whose reply to a bad message need not be a value of the reply type, and general lemmas on the larger of two numbers, on counting and on lists that rise. The last are in its file, and a second program that needs them would move them to the library.
- **What slowed it down in Feijoa:** two error messages that don't name the cause. A theorem that forgets to pass on a section variable fails with `NON_STRUCTURAL_RECURSION` or `UNSOLVED_LEVEL_META`.

Statements with a map and a queue stayed readable. Each theorem takes the two as ordinary arguments, and the statement of the longest theorem has four lines. The section of a proof fixes them once.

## How others do it

- **State machines and a specification that is one too.** [IronFleet](../bibliography.md#hawblitzel-et-al-2015) proves its systems this way, by a relation between the states that every step keeps. `InStep` is the simplest case: one step for one step, with equal replies.
- **Formats that are written once and used in both directions.** [Narcissus](../bibliography.md#delaware-et-al-2019) derives a reader and a writer in Rocq from one description of the format. Its formats are relations, so a value may have several encodings. Ours are functions, which it says "rules out many common formats", among them Protocol Buffers and DNS. We chose this because it makes the theorem on bytes short, and because one encoding for each value also rules out two inputs that look different and mean the same. For a format that others have fixed, ours will often not do.
- **Numbers in digits of seven bits** are those of [Protocol Buffers](../bibliography.md#protocol-buffers-encoding) and [WebAssembly](../bibliography.md#webassembly-binary-integers). Both accept zeros at the end of a number, so that `3` has several encodings. Ours refuses them.
- **The queue** is the one with two lists of [Lean's `Std.Queue`](../bibliography.md#lean-queue), which has no proofs.

## Changed statements

None. `Programs.BoolTest`, `Programs.AssocList` and `Programs.FiniteMap` have new declarations: `by_test`, `at_answers`, `by_option`, `look_end`, `once_end` and `find_or_put`.

## Stop conditions

| Condition | Measured | Met? |
| --- | --- | --- |
| A client has to look inside an implementation | neither does | no |
| The fast service takes more than a hundred times as long as one written by hand | 8 times at 400,000 requests | no |
| Library gate time over 10 minutes | 88 s for 247 modules | no |
| Acceptance of a false or mis-stated declaration | none | no |
| The same step failed three times for the same reason | none | no |

## What comes next

Step 2 of this stage: a format with a limit (#716), and a theorem that bounds the steps of a whole run by the number of requests. It waits for the function that counts the steps of an extracted program. After it, stages alternate, so a port from Quince is next.
