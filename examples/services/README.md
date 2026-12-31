# Two small services

Programs that answer requests one after another and remember something in between. Each takes its map and its queue as arguments, so its theorems hold for every implementation, and one line chooses the implementations that run. The implementations in `Runs.fj` are a balanced tree and a queue of two lists. A map by a hash would be slow for clients that choose their names so that they share a hash. The numbers in a request are below 2<sup>63</sup>, so that nobody can keep a service busy with a very long one. Requests and replies are values in the program, and [`Programs.Wire`](../../lib/Programs/Wire.fj) makes a service on bytes from it.

| File | What it has |
| --- | --- |
| [JobQueue.fj](JobQueue.fj) | Clients put jobs in and workers take them out, first come first served. It answers every request like a specification with two lists, and no job is lost or passed over |
| [RateLimiter.fj](RateLimiter.fj) | Each client may do something a limited number of times in any window of time. It answers like a specification that counts in one list, and no client gets more than the limit |
| [Wrong.fj](Wrong.fj) | Queues and formats that are wrong on purpose, and the law that rejects each |
| [Runs.fj](Runs.fj) | The services on bytes with fast parts, for tests and timing |

In `JobQueue.fj`, read section 2, which is the specification, and section 5, which has the theorems. The program is section 3 and the proof section 4. Check the file, and run the service:

```sh
roots="--root lib --root examples/services"
.bazel/bin/bin/feijoa check $roots examples/services/JobQueue.fj
.bazel/bin/bin/feijoa extract $roots examples/services/Runs.fj --entry ServiceExamples.Runs.jobs_tree \
  --run '[[0,5, 0,7,2,104,105, 0,2, 1,0, 0,2, 1,0, 0,1, 9]]'
```

Each request has two bytes for its length and then its message. The first puts in job 7 with the content `hi`, the bytes 104 and 105. Two workers then ask for a job, and the last message is not a request. The answer is `[1,0,0,7,2,104,105,1,1,0,1,1,1]`: yes, job 7 with its content, no, and "not a request". A client can tell the replies apart without lengths, because each says itself where it ends.

**What these programs don't do.** They take the whole input as one list and return one list. A program that reads from a socket needs a loop around the service, which [programs with input and output](../../docs/design/programs-with-effects.md) proposes and nobody has built. No bound on time or memory is proved.

The [report](../../docs/experiments/m12-14-small-service.md) says what is proved, what is only tested, and how fast the services are.
