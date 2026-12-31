# 2026-12-31 — What Would Have Ruled Out Each Slowdown, and Four Trials (ADR-41)

- **Question:** what has to be proved to know that Feijoa's own code is fast, and is it the same as what we ask of users' programs? The answer is the [proposal](../design/checker-cost.md).
- **Files:** [`docs/experiments/checker-cost/`](../experiments/checker-cost). Nothing in `Feijoa/` changes.

## The slowdowns

One agent read the 32 issues that [ADR-40's log](2026-12-31-proof-coverage.md) lists as "takes far too long", with #668 and #673, and asked of each: which one statement, had it been proved, would have made the slowdown impossible? Where two would do, the table has the one closer to the cause. The last column says what the statement would have been about.

| Issue | Class | Why |
| --- | --- | --- |
| #136 | Steps | `List.length` of the rest of the input at every character: quadratic |
| #249 | Steps | A value that was not needed was worked out first, twice at each level |
| #258 | Steps | The matcher tried a refused application a second time, at each level |
| #603 | Steps | A chain of `let`s with omitted arguments: cubic |
| #620 | Steps | The time to check a module: quadratic in its declarations |
| #631 | Steps | A pass renames the whole rest of the program at each `let`: quadratic or worse |
| #660 | Steps | `linarith` reads its whole certificate again below each `let` |
| #668 | Steps | The matcher retries under each annotation |
| #673 | Steps | The matcher pairs `let`s in every possible way |
| #97, #98 | Size | A `let` is copied to each use, so the term doubles at each level |
| #493, #503 | Size | A rule for composition copies its tube twice, in the kernel and in the extractor's reducer |
| #615 | Size | An element of `Fin n` is a chain of `n` constructors, and a function on it grows with each |
| #616, #664 | Size | The extractor writes a function out at each call |
| #3 | Repeated | Comparing two neutral terms, and then again after unfolding |
| #617, #632, #661 | Repeated | The extractor tries a term again after a failure inside it |
| #623, #636 | Repeated | The evaluator computes a value at each use |
| #152, #301 | Cases | The product of all faces is listed, though few of its branches are consistent |
| #2, #18, #412 | Compiled code | A closure compiled from `Fin.cases` works out an argument that it ignores, or builds a deeper closure at each binder |
| #629 | None | Reading a numeral: long multiplication at each digit |
| #409 | None | Instance search did three times the needed work, by a constant factor |
| #568, #586, #592, #593, #599 | Extracted program | The program that comes out is slow, not Feijoa |

#258, #668 and #673 are searches of the matcher.

**A second agent sorted them again** and agreed on most. Its doubts: a bound on steps would also have failed for #152, #301, #617, #632 and #661, so the class "Steps" has 9 or 14. #616 may not be about size, since it takes 16.6 s for 106 KB of output while #664 takes 0.31 s for 1.6 MB. And the probe of ADR-24 was already in place when #412 was measured. What was added for it is a list of allowed closures, which covers only the functions that it names.

## Four new slowdowns

They were found by asking of each search and comparison in the code what it repeats, and then writing a file that makes it do so. `growth.py`, on a program built from 1508890 without its proofs:

| `let`s of equal value | 12 | 14 | 16 | 18 |
| --- | ---: | ---: | ---: | ---: |
| Seconds, accepted | 0.07 | 0.26 | 1.27 | 6.1 |

| Definitions in each chain | 14 | 16 | 18 | 19 |
| --- | ---: | ---: | ---: | ---: |
| Seconds, accepted | 0.14 | 0.54 | 2.1 | 4.2 |

- **#673:** `let`s of equal value in the matcher. The elaborator takes 0.01 s. With different values the matcher does too.
- **#677:** two chains of definitions with equal bodies in the comparison of terms. Lean 4.36.0's kernel accepts the same with 60 definitions at once.
- **#680 and #681:** both in the elaborator, found by the agent that reviewed the design. The issues have the scripts and the times.

## The trials

- **`Ask.lean`** has a search with a table and a check that follows a record, for any function `next` that lists the ways to answer a question, with the theorems that the proposal shows. An earlier version remembered a question as "no" while it was still open and when the fuel ran out. Its yes was proved right, and two reviewers each proved in Lean that its no could be wrong. Now a question is stored when it is finished, and the theorem needs a measure that gets smaller.
- **`Matcher.lean`** counts the steps of the real `checkBody` with `count_steps` and four counts written by hand, and runs the same `bodyWays` and `ways` through `Ask`. For the marks, core says of each kept `let` which one it is, and the ways that keep another are left out. The table in the proposal comes from here. For `2k` `let`s, every other one kept:

  | `k` | 1 | 2 | 3 | 4 | 5 |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | As it was at e9f2ba9 | 18 | 124 | 716 | 3,674 | 17,701 |
  | With a table | 16 | 60 | 212 | 769 | 2,874 |
  | With a table and marks | 10 | 18 | 26 | 34 | 42 |
  | With a record | 10 | 18 | 26 | 34 | 42 |

  An earlier version measured `check`, which compares the terms inside a body, and missed that `checkBody` tries each `let` once more. Where core repeats a part, a table does better than a record: for a chain of 6 `let`s that each use the one before twice, 262 comparisons as it was, 22 with a table and 262 with a record. That is the size of the core term, which is #680. An earlier version of the proposal chose the record. The marks came with [#689](https://github.com/d2b4/feijoa/pull/689), and we then added them to the trial. The proof that the questions of the matcher get smaller, which the table needs, is in #689 and not here.
- **`Chain.lean`** proves that functions with linear bounds can make a program that takes at least `2 ^ k` steps.
- **`auto.py`** runs `count_steps`, as it was at d4bd132 (#672), and one tactic on each function of `cost_gaps.txt`:

  | Result | Functions |
  | --- | ---: |
  | Counted, and at most 12 times the size of the arguments, plus 12 | 59 |
  | Counted, no bound found | 225 |
  | Not counted | 234 |
  | No answer in ten minutes for the module | 35 |

  The most frequent reasons for no count: an operation of an instance argument (106), a function whose steps are not known (55), and a function that data carries (38). Two runs gave the same totals. The size of a number is its value here, so a bound may be linear in the fuel. To get further, the trial counts eight more operations on characters and numbers as free.

- **Proofs:** `work_le`, `solve_iff` and `program_ge` print `[propext, Quot.sound]`, `follow_iff` prints `[propext]`, and `Yes.mono` uses no axiom.
- **Replay,** with `Feijoa/` as at e9f2ba9, because #689 replaces the functions that `Matcher.lean` counts:

  ```bash
  E=docs/experiments/checker-cost
  bash scripts/bazel.sh build //:lean_env //:feijoa-unproved
  T=$(mktemp -d); cp tools/CountSteps.lean $E/Ask.lean $E/Matcher.lean $E/Chain.lean $T
  bash scripts/bazel.sh run //:lean_env -- sh -c 'cd '$T'; LEAN_PATH=.:$LEAN_PATH; export LEAN_PATH
    for m in CountSteps Ask Matcher Chain; do lean -o $m.olean -i $m.ilean $m.lean; done'
  bash scripts/bazel.sh run //:lean_env -- python3 $PWD/$E/auto.py $PWD $(mktemp -d)   # 10 minutes
  python3 $E/growth.py .bazel/bin/bin/feijoa-unproved
  ```
