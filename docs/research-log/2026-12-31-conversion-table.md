# 2026-12-31 — The Comparison of Terms Keeps Its Answers (#677, #720)

- **Question:** can the kernel compare two chains of definitions without asking the same question again, with a proof that no answer changes and a bound on the work? The [design](../design/conversion-table.md) and [ADR-44](../decisions/adr-44-conversion-table.md) say what was chosen.
- **Change:** `Kernel/Question.lean`, `Kernel/Conv/Stored.lean` and `Syntax/Hash.lean` are new. `Kernel/Conv/Core.lean` has the rules with an interface for the calls. `Syntax/Trim.lean` leaves out unused variables. `Kernel/Conv/Mono.lean` and `Kernel/Conv/Trim.lean` have the proofs, on top of `Kernel/Eval/Rename.lean`, `Kernel/Conv/Rename.lean` and the files beside them. `Cost/Hash.lean`, `Cost/StoredConv.lean` and `Cost/Trim.lean` have the bounds.
- **Proofs:** the theorems of the [design's table](../design/conversion-table.md#what-is-proved) are in `Feijoa/Audit.lean`. They rest on `propext` and `Quot.sound`.

## Growing input

One run each on a cloud worker that was also running tests, in seconds. So small differences mean nothing. Before is main at `7471b1f`.

| Input | Size | Before | After |
| --- | ---: | ---: | ---: |
| Two chains of definitions, each using the one before twice (`#677`) | 18 links | 4.2 | 0.02 |
| | 20 links | 11.8 | 0.02 |
| | 160 links | not run | 0.04 |
| A chain whose last function ignores the argument that differs (`#677i`) | 18 links | 4.8 | 0.02 |
| Calls nested in an argument that differs only after unfolding (`#677d`) | 18 calls | 2.4 | 0.01 |
| Two chains of function types (`#720`) | 18 links | 1.9 | 0.01 |
| | 20 links | 7.9 | 0.01 |
| | 80 links | not run | 0.02 |

At 320 links the default `--fuel` is used up, and the program says so after 0.06 s. That is the depth of the comparison.

## The library

Six modules, one run each on the same worker, from their object files: seconds of processor time and memory. They have the longest comparisons of the library.

| Module | Before | The table alone | Without unused variables |
| --- | ---: | ---: | ---: |
| `Analysis.CauchyProduct` | 1.83 s, 75 MB | 4.35 s, 211 MB | 0.51 s, 80 MB |
| `Analysis.ExpModel` | 2.17 s, 82 MB | 2.46 s, 207 MB | 0.48 s, 88 MB |
| `Analysis.AbsoluteSeries` | 0.68 s, 72 MB | 0.82 s, 84 MB | 0.38 s, 74 MB |
| `Analysis.ExpBinomial` | 0.55 s, 82 MB | 0.58 s, 103 MB | 0.42 s, 84 MB |
| `Numbers.ConstructiveReals` | 0.40 s, 39 MB | 0.41 s, 41 MB | 0.48 s, 43 MB |
| `Numbers.CutsRationals` | 0.15 s, 37 MB | 0.14 s, 37 MB | 0.15 s, 39 MB |

The worker was busy, and the 4.35 s was 2.6 s in an earlier run. How many different questions three of them ask, counted with a changed copy of the program that writes each question down (not in the repository):

| Module | Questions | Different | Different without unused variables |
| --- | ---: | ---: | ---: |
| `Analysis.AbsoluteSeries` | 91,983 | 74,686 | 1,691 |
| `Analysis.CauchyProduct` | 363,683 | 308,509 | 2,688 |
| `Analysis.ExpModel`, stopped after 25 s | 317,752 | 272,736 | 1,556 |

## What the first review found

The first version of the pull request had a hash that read 16 nodes of the type of each variable, and a fixed limit of 2,047 nodes for a question. The review sent two programs that this made slower than before, and a third came from timing the repair. Seconds of processor time on a cloud worker, one run each, so small differences mean nothing.

| Program | Size | Before the table | First version | Now |
| --- | ---: | ---: | ---: | ---: |
| Questions that differ only deep in the type of a variable | 4,096 leaves | 0.12 | 0.94 | 0.28 |
| | 16,384 leaves | 0.45 | 20.0 | 1.3 |
| | 65,536 leaves | 1.7 | 657 | 7.0 |
| The chain of #677 with an argument of 300 leaves | 12 links | 0.12 | 1.1 | 0.39 |
| | 16 links | 2.1 | 17.8 | 0.60 |
| The same with 800 leaves | 16 links | 3.3 | 19.4 | 3.8 |
| | 40 links | not run | not run | 7.0 |
| 4,096 leaves under 200 variables | | 0.12 | 1.2 (*) | 0.38 |
| 4,096 leaves under 1,000 variables | | 0.12 | 6.3 (*) | 0.71 |
| The chain of [#752](https://github.com/d2b4/feijoa/issues/752), whose argument doubles at each link | 14 links | 13.4 | not run | 0.47 |
| | 16 links | over 30 | not run | 3.9 |

The 657, 17.8 and 19.4, and the 1.7 and 3.3 beside them, are the review's. The two with a star are from the repaired version before it read the variables in groups. Without the table the chains double with each link.

- **The hash reads every node now,** with levels, dimensions and faces. A test changes each part of a question in 500 ways and compares the hashes (`FeijoaTests/QuestionHash.lean`).
- **The limit grows with the steps.** `Question.stored_steps_le` says what that gives.
- **The used variables are a number with one bit for each.** Above 63 variables such a number is an object of its own, and the first version halved it once for each variable. Now it is taken apart 31 bits at a time.

## What was tried on the way

| Version | Result |
| --- | --- |
| A step that needs an answer stops, and starts again when the answer is there | Right answers, but each step ran up to three times: up to 5 times slower on these modules |
| Each step carries the table, and every answer is kept | 1.2 GB for `Analysis.CauchyProduct` |
| One answer in 16 is kept, after the first 4,096 | 210 MB |
| The hash reads the whole question | Terms from the evaluator share their parts, so this can be exponential in the memory they take. Not kept, although no program of the library showed it |
| The hash stops after 2,047 nodes for the terms, and as many for the types in scope | `Analysis.CauchyProduct` took 3.3 s, for the many types in scope |
| Only the kind of the outermost node of each type in scope | 6.5 s: too many questions had the same hash |
| At most 16 nodes of each type in scope | 2.5 s, and slow where the types differ further in (above) |
| The whole question again, after unused variables are left out and only if it is below the limit | This is the version in use |
| Unused variables left out by the substitution that the rules are stated with | 20 s for `Analysis.ExpBinomial`, which took 0.6 s: it copies a function at each binder |
| The same as one more kind of the substitution that the evaluator uses | 0.4 s. This is the version in use |
| When fuel runs out, compare once more without the table | It made the first proof easy, but the second run had no bound. Now the proof shows that it is not needed |

## Left

- No theorem says how many different questions a program leads to.
- A question about two terms whose type is to be found keeps all its variables, because its answer is a type in them.
- Terms that share their parts can be exponentially large when written out, and questions about them are asked again ([#752](https://github.com/d2b4/feijoa/issues/752)).
