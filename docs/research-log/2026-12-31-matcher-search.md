# 2026-12-31 — The Matcher Answers Each Question Once (#668, #613, #673)

- **Question:** can the matcher refuse a body in polynomial time, and can its limit on the depth go?
- **Change:** `Validate/{Search,Size,Key,Same,Check}.lean`, `Feijoa/Cost/{Search,MatcherSizes}.lean`. The rules in `Validate/Numbered.lean` are the same but for `let`.

## What was wrong

A comparison can go on in several ways, and the matcher tried them one after another. Under nested annotations the same two terms come up again for each order in which core's annotations can be skipped. After a refusal all orders were tried, so the time doubled with each annotation (#668). The depth was limited by `--fuel`, and running out of it was reported as a mismatch (#613).

## What it does now

- **Each question at most once.** `search` keeps the answers to the questions that have two ways or more, in a binary tree, found by a number made from the text, the core and the scope. `check_iff` and `checkBody_iff` prove that the answer is yes exactly if the rules allow it.
- **No limit on the depth.** Every way leads to smaller comparisons: to parts of the core that do not overlap, or to the same core with less text (`Ask.falls`). So `check` works out from its input how deep it can go. For this, a `let` counts as three nodes of text, because its value may be written at the name together with its type.
- **A bound on the steps.** `search_steps_le` bounds the counted steps of `search` for every answer, by the number `N` of questions that can come up, the steps for the ways and the comparisons, and the number of ways.

## Measured

The program at 1508890 (before) and this change (after), on one cloud worker.

| Input | Before | After |
| --- | ---: | ---: |
| #668, refused under 24 annotations | 13.7 s | 0.02 s |
| #668, refused under 200, 400 and 800 | – | 0.18 s, 1.25 s, 8.4 s |
| A chain of 600 `let`s with the default `--fuel` (#613) | refused after 1.9 s | accepted in 0.12 s |
| A chain of 1,500 `let`s | refused after 3.1 s | accepted in 2.1 s |
| 18 and 200 `let`s of equal value (#673) | 5.1 s, – | under 0.01 s, 0.06 s |
| The whole library (212 modules) with `check --core` | 19.7 s | 19.7 s |

The report on the library is the same, byte for byte.

The answers were in a list first. At 120 annotations, 82% of the instructions went into walking it (`valgrind`), and 200 annotations took 2.3 s. The tree brought that to 0.18 s. What is left grows with the cube: about `n^2` questions, and work in the size of the terms for each.

The tree was searched by the sizes and the names in scope at first. Then all parts of one size are under one number, and each look-up compares with all of them. The review of this change found that, on files that are accepted. `Ask.key` now mixes in everything that the text and the core say (`Validate/Key.lean`), and `Ask.key_steps_le` proves that this takes linear time. Seconds of processor time for a balanced tree of additions with 16,384 leaves:

| Leaf number `i` | By the sizes | By everything |
| --- | ---: | ---: |
| `(i : Nat)` | 18.07 | 0.40 |
| `(let y : Nat := i in y)` | 59.84 | 0.52 |
| `(let yi : Nat := 0 in yi)` | 49.59 | 0.39 |
| `(let y := i in add y y)` | 20.78 | 0.57 |

Before this change, the first two took 0.22 s and 0.32 s on the reviewer's machine. The counts of allocations in `tests/boundaries.sh` did not show the fault, since walking a list allocates nothing. `search_steps_le` did not either: its bound has the square of the number of questions. The new tests compare the numbers of many parts, and set a limit on the time.

Lean can derive such a number (`Hashable`). For these types it derives a function that no theorem can look into, so neither the range nor the cost could be proved.

## Which `let` core keeps

A table does not help against many `let`s of equal value ([#673](https://github.com/d2b4/feijoa/issues/673)). The elaborator keeps a `let` as a function applied to its value, or puts the value in its place. The matcher learned which only later, and each choice gave another scope, so there were exponentially many questions, also in files that are accepted. With the table alone, 18 such `let`s took 2.8 s and 137 MB.

Now core says which `let` a kept one is: the name of a binder that nothing uses holds the size of the `let` in the text. `let`s inside each other have different sizes, so only one fits. The first try was the number of replaced `let`s around the kept one. It refused `let y := e in let z := y in z` with a `let` kept in `e`, because the elaborator can't leave a count on a plain name. [The design](../design/elaborator.md) has the rule.

## What is left

`N` is still not bounded by the sizes of the text and the core in a theorem ([#685](https://github.com/d2b4/feijoa/issues/685)). That it stays small is measured only.

One trial: if the matcher takes only the first way that fits, except at applications, projections, `let`s and bodies, it still accepts the whole library. So annotations and the wrappers that only core has seem to need no search. Nothing in this change uses that.

- **Proofs:** the new pinned theorems print `[propext, Quot.sound]`.
- **Audit:** the list of recursive functions without a bound is two shorter: `check` and `checkBody` are no longer recursive, and every new recursive function has a bound.
