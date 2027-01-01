# `M12.14`: parts for a small service

- **Date:** 2026-12-31. **Commits:** the pull requests that add this report (step 1) and [the bound on the steps](#step-2-a-proved-bound-on-the-steps) (step 2).
- **Replay:** `bash scripts/verify-lib.sh` checks the library, `bash tests/extraction.sh --filter "services"` runs the comparison with Python, `python3 tests/steps.py .bazel/bin/bin/feijoa` counts the steps, and [run.py](m12-14-small-service/run.py) prints the times below. `python3 tests/counted.py .bazel/bin/bin/feijoa` and `bazel test //:limiter_counted_test` check what step 2 proves.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 15, and issue #715. **Design:** [how the library of programming constructs should be built](../design/program-library.md). **Earlier stage:** [M12.13](m12-13-modules-matrices.md).

## Result

The library has the parts from which a user can build a program that answers requests on bytes, with a proof about every input. It also has the parts for a proof of how many steps such a program takes, and the rate limiter has that proof. One stop condition was met, by a version that is [repaired](#names-that-share-a-hash).

- **What was added:** queues, message formats, and services with a way to prove that one service answers like another, in [`lib/Programs/`](../../lib/Programs/Service.fj). Two example services are in [`examples/services/`](../../examples/services/README.md): a job queue with the commands of [beanstalkd](../bibliography.md#beanstalk-protocol), and a rate limiter.
- **What it makes possible:** an author writes a short service that is easy to read, as the specification, and a fast one over a map and a queue. One theorem relates a single step of the two. The library then gives the same replies for all requests, on bytes too, also for messages that nobody can read.
- **How fast it is:** 100,000 jobs, which are 400,000 requests on bytes, take 1.7 s and 177 MB. A program written by hand in Lean takes 0.16 s, so the factor is 10. Most of the difference goes [into the bytes](#where-the-factor-comes-from).
- **Size:** 1,318 lines and 215 declarations in six modules, without blank and comment lines. The two examples are 800 lines with their proofs.
- **What it assumes:** nothing. No declaration has an axiom.
- **What it costs:** for the rate limiter over a map that is a list, `n` requests from `c` clients take at most `n * (201 + 39 * c) + 22` steps, whatever the limit and the window are. That is [proved for the program that is extracted](#step-2-a-proved-bound-on-the-steps).
- **What is not proved:** the steps of the services over a tree and on bytes, and memory. Nobody has built the loop that connects such a service to a file or a socket.
- **Defects:** nothing false was accepted. Six causes of slowness were found. #716 and the [choice of the map](#names-that-share-a-hash) are repaired here, #714 is open in the extractor, #721 in the elaborator and #723 in the checker, and #711 was repaired later.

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
| A reader that refuses long numbers early gives the same answers as one that reads them to the end and then refuses | Proved: `read_most_same`, `read_few_same` |
| Every byte of the input belongs to a message or to the unfinished rest | Proved: `input_is_frames` |
| The laws rule out a stack, a queue that loses items, one that says that nothing waits, a format that reads one value from two inputs, and one that does not say where a value ends | Proved: the theorems of `Wrong.fj` |
| The native programs do what the proofs say | Proved up to `CoreIR`, and [trusted from there](../design/extraction.md). Tested on 32 streams of up to 3,000 messages, some of them spoiled, against models in Python that were written from the description of the format ([tests/services.py](../../tests/services.py)) |
| **Time** | |
| The rate limiter over a list of clients takes at most `n * (201 + 39 * c) + 22` steps for `n` requests from `c` clients | Proved: `limits_cost`. The function that it bounds is [proved to count](../design/program-cost.md#what-ties-a-bound-to-the-program) the steps of the extracted program, for all inputs |
| The time of the services over a tree and on bytes grows with the number of requests | **Not proved.** `tests/steps.py` counts the steps for 25, 50 and 100 jobs and for 50, 100 and 200 requests to the rate limiter |
| Clients who choose their names cannot slow a service down | **Not proved.** `tests/services.py` sends 40,000 names that share a hash. Both services miss its time limit over the hash map, and take under half a second over the tree |
| A message with a very long number takes no longer than others of its length | **Not proved.** `tests/services.py` has a time limit, which the [first version](#a-message-that-took-half-a-second) misses |
| **Memory** | Measured only, see [below](#times). The rate limiter never forgets a client, so it grows with their number |
| **The world outside** | Unknown. A connection that stalls, a disk that fails and a restart are outside of the programs |

## What the cost should be

The operations are standard, and so are their costs:

- **A queue** adds at one end and takes at the other. The one with [two lists](../bibliography.md#okasaki-1998) takes constant time for each operation, on average over any sequence in which each queue is used once.
- **A map** in the tree `b_tree`, which has six levels, makes at most 92 comparisons of keys in a look-up and 98 in a change, and one more for every 117,649 entries, whatever the keys are. That is [proved](m12-12-ordered-maps.md#what-is-proved-about-the-cost) about counts written beside the program. So the cost is a constant up to about a million entries, and beyond that it grows slowly in proportion to their number. A map by a hash is faster for most keys, and has no such bound when [strangers choose the keys](#names-that-share-a-hash).
- **The rate limiter** keeps the times of each client in a queue. Each time enters once and leaves once, so all requests together do a constant number of queue operations each on average, whatever the limit is.
- **Reading and writing** should take time in proportion to the number of bytes.

So over the tree a request of bounded length should take a constant number of steps on average, up to about a million jobs or clients, and beyond that a few more for every 117,649 of them. The numbers here are tests of that. [Step 2](#step-2-a-proved-bound-on-the-steps) proves the part about the queues.

| Program | Steps for n = 10 | 100 | 1,000 |
| --- | ---: | ---: | ---: |
| `day_tree`: n jobs come in, and each is taken, looked at and finished, on bytes | 70,413 | 847,431 | 10,067,549 |
| `day_tree_only`: the same without the bytes | 26,650 | 358,654 | 4,877,000 |
| `ticks_tree`: n requests of one client to the rate limiter, on bytes, with a limit of n | 12,560 | 129,830 | 1,433,330 |

The counts of steps on this page are from after the extractor learned to write functions out where they are called ([#615](https://github.com/d2b4/feijoa/issues/615)). Before that the programs took 1.7 to 1.9 times as many steps, and the bound below was `n * (383 + 67 * c) + 36`. The times are from before.

## Times

Native programs compiled with `leanc -O3` on a cloud machine with 4 cores. Each time is the best of three runs of the whole process, printed by `run.py`. [Baseline.lean](m12-14-small-service/Baseline.lean) does the work of `day_tree` with Lean's `Std.HashMap` and arrays of bytes.

| Program | 1,000 | 10,000 | 100,000 |
| --- | ---: | ---: | ---: |
| `day_tree`, four requests for each job | 0.013 s | 0.109 s | 1.657 s, 177 MB |
| Written by hand in Lean | 0.006 s | 0.018 s | 0.159 s, 33 MB |
| `day_tree_only`: without the bytes | 0.006 s | 0.033 s | 0.453 s, 51 MB |
| `ticks_tree`, one request for each | 0.005 s | 0.021 s | 0.127 s, 37 MB |

The code of `day_tree` is 546 KB of Lean and takes 20 s to compile, three times as much as over the hash map.

### Where the factor comes from

About 1.2 s of the 1.7 s go into the bytes. A digit of seven bits needs a comparison, a remainder and a quotient by a fixed number, and the extracted program took 13, 62 and 51 steps for them, where an addition took 5 (#714). Lists of bytes, with an object for each, are most of the memory.

## What testing found that the proofs did not

All programs below were proved right.

### Every step was done twice

The first version of the loop took a step from the service by its field, and the extracted program computed each step two times. The value of a `let` was not shared when it came through a structure that has a type as a parameter (#711, repaired later). The loop now takes the step as an argument, and a run over bytes that ask for nothing went from 1,331 steps to 730.

### Looking at the first item took it out

The interface of queues at first had `pop` and no way to look. The rate limiter took out the oldest time, saw that it was still recent, and kept the queue from before. With two lists, `pop` may turn a long list around, and this work was thrown away and done again at the next request. So 10, 100 and 1,000 requests took 1,743, 44,673 and 3,146,973 steps. The average cost of the two lists holds only when each queue is used once.

`Queue` now has `first`, and `drop_front` takes out items while they pass a test. The program became 86 lines shorter and the steps grow in proportion. `tests/steps.py` has the case that was slow.

### A message that took half a second

The format of numbers has no limit on their length, and reading adds one digit at a time to a number that grows. One request with a number of 65,000 digits took 0.54 s, and half the digits took 0.16 s. The count of steps does not show it, because an addition is one step at any length. So a client who sent such messages cost the service roughly 25 times as much for each byte as others do (#716).

`number_upto` and `list_upto` stop after a given number of digits, as Protocol Buffers and WebAssembly do. The limit is in the type of the values, and the services read their numbers this way, with at most nine digits. A message with a long number is now refused, in about the time that any message of its length takes. `tests/services.py` sends 20 of them to each service within a limit of 8 s, which the first version misses. This one takes under half a second for both.

### Names that share a hash

The services first ran on `hash_map nat_keys nat_hash`. That hash is the remainder by 1,048,573, so all multiples of this number share one place, which is a list. The names of jobs and the numbers of clients come from the requests, so a client can choose them that way. The [report on finite maps](m12-10-finite-maps.md) had warned of it, and we used that map all the same. The [review of this change](https://github.com/d2b4/feijoa/pull/718#pullrequestreview-6577088758) found it.

The services now run on a balanced tree, `b_tree nat_order`. Times of whole native programs, where each job is put in, taken and finished, and each client asks once:

| Requests | Names | Hash map | Tree |
| --- | --- | ---: | ---: |
| 60,000 to the job queue, 20,000 jobs | 0, 1, 2, … | 0.12 s | 0.15 s |
| the same | multiples of 1,048,573 | **8.21 s** | 0.18 s |
| 180,000 to the job queue, 60,000 jobs | multiples of 1,048,573 | not run | 0.66 s |
| 20,000 to the rate limiter | 0, 1, 2, … | 0.04 s | 0.06 s |
| the same | multiples of 1,048,573 | **6.44 s** | 0.07 s |
| 60,000 to the rate limiter | multiples of 1,048,573 | not run | 0.22 s |

No proof and no statement of the services changed. They ask for a map for the test `nat_keys`, and the tree has the test that comes from its order. `for_keys` in `Programs.FiniteMap` turns a map for one test into a map for another, because two tests for the same keys always agree (`eqb_unique`). So a client that was written for any finite map can run on an ordered one.

A hash with a secret key, chosen anew for each run, would also help, and is what many languages do. It needs a source of random numbers, which Feijoa's programs don't have.

## Step 2: a proved bound on the steps

**The problem.** The limiter must know how many requests a client made in the last `window` units of time. The usual algorithm keeps their times in a queue, drops the old ones from the front, and compares the length with the limit. One request can drop many times, so the bound is about all requests together. Each time enters once and leaves once, which is the textbook example of [Tarjan's](../bibliography.md#tarjan-1985) amortized analysis. The program should do a constant number of queue operations for each request on average, and one look-up and one change in the map.

**What is proved.** `cs` is any list with all clients of `l` in it:

```text
theorem limits_cost (limit window : Nat) (cs : List Nat) (l : List Request) (known : for_all (Known_client cs) l) :
  leq (fst (limits_list_steps limit window l)) (add (mul (length l) (add 201 (mul (length cs) 39))) 22)
```

`limits_list_steps` is the function that Feijoa wrote to count the steps of `limits_list`, and `feijoa extract --counted-by` checks that it still is that function. The bound does not mention the limit, which is the point: with the first version of the client, [which turned a queue for nothing](#looking-at-the-first-item-took-it-out), no such theorem holds. The part `39 * c` is the way through the map, which is a list in this program. The tree on which the services run would have a constant in its place, up to about a million clients. [`Programs.BTreeCost`](../../lib/Programs/BTreeCost.fj) bounds the comparisons of the tree, and nobody has proved a bound on its steps.

**How close it is.** Requests go round the clients, one in each unit of time, with a limit of 10 in a window of 50:

| Clients | Requests | Steps taken | Bound |
| ---: | ---: | ---: | ---: |
| 1 | 100 | 13,134 | 24,022 |
| 1 | 400 | 53,688 | 96,022 |
| 20 | 400 | 198,142 | 392,422 |
| 100 | 400 | 669,822 | 1,640,422 |

**The parts that other programs can use:**

| Module | What it has |
| --- | --- |
| [`Programs.Credits`](../../lib/Programs/Credits.fj) | `Costs m p Q`: `p` credits pay for the steps of `m`, and `Q a` are left. One rule for each way in which Feijoa puts a counted program together |
| [`Programs.QueueCost`](../../lib/Programs/QueueCost.fj) | The operations of the queue with two lists, with 6 credits saved for each item that waits in the second list. A look at the first item takes at most 10 steps (`first_costs`), and taking it at most 16 beside the credits (`pop_costs`). Settling the queue after a new item takes at most 8 beside them (`settle_costs`). `drop_costs`: taking items while they pass a test costs a constant, and the rest is paid by the items that go |
| [`Programs.AssocListCost`](../../lib/Programs/AssocListCost.fj) | A look-up and a change in the map that is a list, and why the list is no longer than the number of clients |
| [`Programs.ServiceCost`](../../lib/Programs/ServiceCost.fj) | `run_costs`: from one theorem about a single step, the bound for a whole run |
| [`Programs.Sums`](../../lib/Programs/Sums.fj) | `sums`: inequalities between long sums, by computation |

The example itself is [LimiterCost.fj](../../examples/services/LimiterCost.fj), where the proof about one request is, and [LimiterParts.fj](../../examples/services/LimiterParts.fj), which says that the generated function is made of the library's parts. They have 354 lines without blanks and comments. The program has 21, and its proof of correctness about 300.

**What was hard:**

- **A refused request.** It looks at the queue, finds it full, and keeps the state from before. If it had dropped anything, that work would be lost and done again. The proof needs that a queue never has more than `limit` times. Then a request that dropped one is always allowed. So the bound rests on an invariant of the program, and not only on its loops.
- **Adding up.** The step of one request has nine facts and sixteen unknown numbers. Moving such terms by hand took about 20 lines for a sum with two facts, so `Programs.Sums` replaces it by a computation. Checking the sum for a request takes a tenth of a second. At the usual fuel the constants of a side can add up to about 500, and larger ones need `--fuel` ([#595](https://github.com/d2b4/feijoa/issues/595)). The largest here is below that.
- **The program tests a time in the middle of a turn,** and the library's loop has the test as one part. The two differ by where `bnd` is nested, so `drop_same` and `run_same` in `LimiterParts.fj` prove them equal by induction, with `bnd_assoc` from `Programs.Credits`.
- **Two slow places in Feijoa.** The checker did not finish in 170 s when it compared the first generated function with its parts at once, and needed a copy of the generated step in between ([#723](https://github.com/d2b4/feijoa/issues/723)). The shorter function of today does not need the copy. The elaborator takes exponential time on a chain of `let`s whose types depend on an omitted list of numbers ([#721](https://github.com/d2b4/feijoa/issues/721)), so `Programs.Sums` has no implicit arguments.

**How others do it.** [Guéneau et al.](../bibliography.md#guéneau-et-al-2018) prove such bounds with time credits in a program logic, for OCaml programs that change memory, and the credits belong to a part of the memory. Here nothing changes in place, so a credit is a number in a function of the state. Rocq's `lia` and Lean's `omega` search for the proof of an inequality. `sums` only checks one, from facts that the author names.

## The client written by someone else

Another agent wrote the rate limiter from the interfaces alone, proved it, and never had to look inside an implementation. It reported the slow first version above, and its complaints changed the library:

- **`first`, `drop_front` and `find_or_put` are there because of it,** and so are `by_test`, `by_option` and `at_answers`, which replace the steps that it repeated in each proof by cases.
- **What it asked for and did not get:** reading and changing an entry of a map in one pass, the number of items of a queue, a format whose reply to a bad message need not be a value of the reply type, and general lemmas on the larger of two numbers, on counting and on lists that rise. The last are in its file, and a second program that needs them would move them to the library.
- **What slowed it down in Feijoa:** two error messages that don't name the cause. A theorem that forgets to pass on a section variable fails with `NON_STRUCTURAL_RECURSION` or `UNSOLVED_LEVEL_META`.

Statements with a map and a queue stayed readable. Each theorem takes the two as ordinary arguments, and the statement of the longest theorem has four lines. The section of a proof fixes them once.

## How others do it

- **State machines and a specification that is one too.** [IronFleet](../bibliography.md#hawblitzel-et-al-2015) proves its systems this way, by a relation between the states that every step keeps. `InStep` is the simplest case: one step for one step, with equal replies.
- **Formats that are written once and used in both directions.** [Narcissus](../bibliography.md#delaware-et-al-2019) derives a reader and a writer in Rocq from one description of the format. Its formats are relations, so a value may have several encodings. Ours are pairs of functions with a round trip. It names two works that prove the same for such pairs (Protzenko et al. 2017 and Collins et al. 2017, which we have not read), and says that this "rules out many common formats", among them DNS and Protocol Buffers. The nearest system that we know is [EverParse](../bibliography.md#ramananandro-et-al-2019), a library of combinators in F* that proves both of our laws, reading as the inverse of writing and one encoding for each value. It also generates C that reads messages in place, and covers the formats of TLS, which is far beyond ours. We chose functions because it makes the theorem on bytes short, and because one encoding for each value also rules out two inputs that look different and mean the same. For a format that others have fixed, ours will often not do.
- **Numbers in digits of seven bits** are those of [Protocol Buffers](../bibliography.md#protocol-buffers-encoding) and [WebAssembly](../bibliography.md#webassembly-binary-integers). WebAssembly accepts zeros at the end of a number, so that `3` has several encodings. Ours refuses them.
- **The queue** is the one with two lists of [Lean's `Std.Queue`](../bibliography.md#lean-queue), which has no proofs.

## Changed statements

None. `Programs.BoolTest`, `Programs.AssocList`, `Programs.KeyEq` and `Programs.FiniteMap` have new declarations: `by_test`, `at_answers`, `by_option`, `look_end`, `once_end`, `eqb_unique`, `find_or_put`, `look_keys`, `once_keys` and `for_keys`. In step 2, `leq_add_cancel` moved from `Programs.BTreeShape` to `Foundations.Naturals`.

## Stop conditions

| Condition | Measured | Met? |
| --- | --- | --- |
| A client has to look inside an implementation | neither does | no |
| The fast service takes more than a hundred times as long as one written by hand | 10 times at 400,000 requests. The first version took several hundred times as long [for chosen names](#names-that-share-a-hash) | only by the first version |
| Library gate time over 10 minutes | 88 s for 254 modules | no |
| Acceptance of a false or mis-stated declaration | none | no |
| The same step failed three times for the same reason | none | no |

## What comes next

This stage is complete. Stages alternate, so a port from Quince is next. For programs, the next gap is the cost of the tree on which the services run: a bound on its steps, and one for reading and writing bytes, which this stage had planned and did not prove (#734).
