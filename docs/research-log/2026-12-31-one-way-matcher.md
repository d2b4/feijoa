# 2026-12-31 — The Matcher Has One Way at Each Step (#685)

- **Question:** is the number of the matcher's questions bounded by the sizes of the text and of core?
- **Answer:** it was not. With rules that pick one way at each step it is, and the table of answers is no longer needed.
- **Change:** `Validate/{Numbered,Smaller,Check}.lean`, the mark of a `let` in `Elab.lean`, `searchField` in `Struct.lean`, `Feijoa/Cost/{Matcher,MatcherStep,StructFields}.lean`. `Validate/{Search,Part,Place,Same}.lean` and `Cost/Search.lean` are gone, about 2,000 lines.

## The input that doubled

The proof needed that the scope of a question follows from its place in the text and in core. It does not. In

```
let x := _ in (fun y => let r := V in let s := _ in (r : s)) x
```

against two functions applied to values, inside each other, `y` can stand for either binder of core: in one case core keeps `let x` and replaces the function, in the other it is the other way round. Each level adds such a choice, so the scopes double. The core is made by hand, and the elaborator never writes it. But the matcher does not trust core.

| Levels | 6 | 7 | 8 | 9 | 10 | 30 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| With the table | 19 ms | 39 ms | 100 ms | 157 ms | 310 ms | – |
| One way | under 1 ms | | | | under 1 ms | 3 ms |

## The rules now

[The design](../design/elaborator.md) lists the four choices and the rule for each. Every text and core that the elaborator produces for the library, the examples and their rewrites (#670) is still accepted. No theorem says so: that would be a theorem about the whole elaborator.

The mark of a kept `let` is another number than before, so core files have version 7. A core file of an older program is refused with that reason, and not as core that doesn't say the text.

Two pairs in the tests were accepted before and are refused now, because core has the form of a recursion where no branch calls the declaration. The elaborator writes the plain form there.

## Time

Processor time on one worker, and memory. The inputs are those of [the log on the table](2026-12-31-matcher-search.md).

| Input | With the table | One way |
| --- | ---: | ---: |
| 16,384 leaves `(let y : Nat := i in y)` | 0.51 s, 76 MB | 0.28 s, 77 MB |
| 16,000 annotations inside each other | 0.11 s, 51 MB | 0.05 s, 39 MB |
| 50 `let`s with 200 additions each, and 8,192 leaves `(i : Nat)` | 1.05 s | 0.94 s |
| A chain of 1,500 `let`s | 1.56 s | 1.36 s |
| #668, refused under 800 annotations | 2.04 s, 186 MB | under 0.01 s, 18 MB |

## Looking up a field

A bound on one question has to cover the look-up of a field in a structure. `findStructFieldPaths` listed every chain of projections to it. Where two structures extend the same two at each level, the chains double:

| Levels | 16 | 18 | 20 | 60 |
| --- | ---: | ---: | ---: | ---: |
| A field that does not exist, before | 0.23 s | 1.0 s | 4.4 s | – |
| An ambiguous field, before | 0.31 s, 41 MB | 1.1 s, 141 MB | 5.7 s, 483 MB | – |
| Both, now | under 0.01 s | under 0.01 s | 0.01 s | 0.02 s |

This is the member lookup problem of C++ classes with several bases, for which [Ramalingam and Srinivasan](../bibliography.md#ramalingam-and-srinivasan-1997) give an efficient algorithm. We could read only the abstract. Our case has no virtual bases and is simpler: the search goes up level by level and keeps at most two places for each structure. Two are enough to know that a field is ambiguous. `searchField_eq` proves that the answer is the one that the list of all chains gives, and `searchField_steps_le` that a level costs at most twice what the structures above cost.
