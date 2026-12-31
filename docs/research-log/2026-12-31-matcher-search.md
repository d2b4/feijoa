# 2026-12-31 — The Matcher Answers Each Question Once (#668, #613, #673)

- **Question:** can the matcher refuse a body in polynomial time, and can its limit on the depth go?
- **Change:** `Validate/{Search,Size,Smaller,Part,Place,Same,Check}.lean`, `Feijoa/Cost/{Search,MatcherSizes}.lean`. The rules in `Validate/Numbered.lean` are the same but for `let`.

## What was wrong

A comparison can go on in several ways, and the matcher tried them one after another. Under nested annotations the same two terms come up again for each order in which core's annotations can be skipped. After a refusal all orders were tried, so the time doubled with each annotation (#668). The depth was limited by `--fuel`, and running out of it was reported as a mismatch (#613).

## What it does now

- **Each question at most once.** `search` keeps the answers to the questions that have two ways or more, in a binary tree, found by a number made from those of the text, the core and the scope. Each part of the text and the core gets its number once, before the search. `check_iff` and `checkBody_iff` prove that the answer is yes exactly if the rules allow it.
- **No limit on the depth.** Every way leads to smaller comparisons: to parts of the core that do not overlap, or to the same core with less text (`Ask.falls`). So `check` works out from its input how deep it can go. For this, a `let` counts as three nodes of text, because its value may be written at the name together with its type.
- **A bound on the steps.** `search_steps_le` bounds the counted steps of `search` for every answer, by the number `N` of questions that can come up, the steps for the ways and the comparisons, and the number of ways.

## Measured

The program at 1508890 (before) and this change (after), on one cloud worker.

| Input | Before | After |
| --- | ---: | ---: |
| #668, refused under 24 annotations | 13.7 s | 0.02 s |
| #668, refused under 200, 400 and 800 | – | 0.11 s, 0.45 s, 1.9 s |
| A chain of 600 `let`s with the default `--fuel` (#613) | refused after 1.9 s | accepted in 0.11 s |
| A chain of 1,500 `let`s | refused after 3.1 s | accepted in 1.9 s |
| 18 and 200 `let`s of equal value (#673) | 5.1 s, – | 0.01 s, 0.06 s |
| The whole library (212 modules), from its source | 123.1 s | 123.3 s |

The report on the library is the same, byte for byte.

### How an answer is found again

This took four tries. Each of the first three was slow only on files of a certain shape, and the reviews found the second and the third.

1. **A list of answers.** At 120 annotations, 82% of the instructions went into walking it (`valgrind`), and 200 annotations took 2.3 s.
2. **A tree, searched by the sizes and the names in scope.** All parts of one size are then under one number, and each look-up compares with all of them.
3. **A tree, searched by a number made from everything that the question says.** Each question now reads its whole text, core and scope. Under nested text there are as many questions as levels, so the time is quadratic in the depth, and many questions under a few large `let`s read these again each time.
4. **Numbers given out once.** `Validate/Part.lean` numbers every part of the text and of the core before the search. `Validate/Place.lean` hands each smaller question the numbers of its parts, and `Placed.ways_right` proves that they are the right ones. Two parts with the same number are the same term (`Part.Right.same`), so comparing two questions about expressions reads no text either.

Seconds on one worker, of processor time, and for the rows marked * on the clock. The third try is commit a11b42b.

| Input | Before this change | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: |
| 16,384 leaves `(i : Nat)` | 0.24 | 18.07 | 0.40 | 0.31 |
| 16,384 leaves `(let y : Nat := i in y)` | 0.34 | 59.84 | 0.52 | 0.50 |
| 16,384 leaves `(let yi : Nat := 0 in yi)` | 0.45 | 49.59 | 0.39 | 0.62 |
| 16,384 leaves `(let y := i in add y y)` | 0.58 | 20.78 | 0.57 | 0.71 |
| 8,000 annotations inside each other* | 0.03 | 0.37 | 17.06 | 0.04 |
| 32,000 annotations inside each other* | 0.13 | – | – | 0.20 |
| 50 `let`s with 200 additions each, and 8,192 leaves `(i : Nat)`* | 0.94 | over 15 | 41.73 | 1.00 |

The counts of allocations in `tests/boundaries.sh` did not show the faults of the second and third try, since reading allocates nothing. `search_steps_le` has the cost of a look-up as a number that is put in, so it does not show them either. The third try had a proof that a key takes linear time, and that was the fault: a cost per question has to be stated next to the number of questions. Now `Placed.key_steps_le` says that a key takes at most six steps, whatever the question, and `number_steps_le` that numbering takes linear time, once. The tests set a limit on the time for one input of each shape.

Lean can derive a number for a term (`Hashable`). For these types it derives a function that no theorem can look into, so neither the range nor the cost could be proved.

## Which `let` core keeps

A table does not help against many `let`s of equal value ([#673](https://github.com/d2b4/feijoa/issues/673)). The elaborator keeps a `let` as a function applied to its value, or puts the value in its place. The matcher learned which only later, and each choice gave another scope, so there were exponentially many questions, also in files that are accepted. With the table alone, 18 such `let`s took 2.8 s and 137 MB.

Now core says which `let` a kept one is: the name of a binder that nothing uses holds the size of the `let` in the text. `let`s inside each other have different sizes, so only one fits. The first try was the number of replaced `let`s around the kept one. It refused `let y := e in let z := y in z` with a `let` kept in `e`, because the elaborator can't leave a count on a plain name. [The design](../design/elaborator.md) has the rule.

## What is left

`N` is still not bounded by the sizes of the text and the core in a theorem ([#685](https://github.com/d2b4/feijoa/issues/685)). That it stays small is measured only.

One trial: if the matcher takes only the first way that fits, except at applications, projections, `let`s and bodies, it still accepts the whole library. So annotations and the wrappers that only core has seem to need no search. Nothing in this change uses that.

- **Proofs:** the new pinned theorems print `[propext, Quot.sound]`.
- **Audit:** `check` and `checkBody` left the list of recursive functions without a bound, and three new ones are on it: `sameScope` compares entries with a derived equality, which `count_steps` can't count, and `findMark` and `projsY` do what `find` and `projs`, which are on it already, do.
