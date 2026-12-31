# `M12.12`: maps that keep their keys in order

- **Date:** 2026-12-31. **Commits:** the pull request that adds this report.
- **Replay:** `bash scripts/verify-lib.sh` checks the library, `bash tests/extraction.sh --filter "ordered maps"` runs the test, and [run.py](m12-12-ordered-maps/run.py) runs the random tests and prints the times below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 13, and issue #678. **Design:** [how the library of programming constructs should be built](../design/program-library.md). **Earlier stage:** [M12.11](m12-11-series-derivatives-exponential.md).

## Result

The library has its second data structure for certified programs: a map that keeps its keys in order, with a proof of what every operation returns and a proof that its tree stays balanced. No stop condition was met.

- **What was added:** an interface with laws, a sorted list and a B-tree as implementations, and orders for common keys, in [`lib/Programs/`](../../lib/Programs/OrderedMap.fj). Two client programs and five wrong maps are in [`examples/ordered_maps/`](../../examples/ordered_maps/README.md).
- **What it makes possible:** programs that ask for the nearest entry to a key, the first or the last entry, or all entries between two keys. Examples are bookings that must not overlap, rankings, and events in the order of their times.
- **How fast it is:** writing and finding 100,000 entries takes 0.13 s, and 1,000,000 take 4.1 s and 59 MB. The same program over Lean's `Std.TreeMap` takes 0.04 s, and 0.45 s and 54 MB. So the factor is 3 at 100,000 entries and 9 at a million (8 on a reviewer's machine), where the time goes into [reading memory](#where-the-factor-comes-from).
- **Size:** 2,965 lines and 419 declarations in nine modules, without blank and comment lines. The clients, the wrong maps and the programs for timing are 392 lines more. Each module checks in under a second once its imports are checked.
- **What it assumes:** nothing. No declaration has an axiom.
- **What is not proved:** the running time. The number of comparisons of keys is bounded for a look-up and a change, by [counts written beside the program](#what-is-proved-about-the-cost).
- **Feijoa changes:** none were needed. **Defects:** nothing false was accepted. One slowness of extracted programs was found, #684.

## What the proofs cover

| Property | How it is known |
| --- | --- |
| Everything that finite maps promise, such as what a look-up gives after a change | Proved: an ordered map is a finite map, so [its laws and facts](m12-10-finite-maps.md#what-the-proofs-cover) hold |
| The list of entries has its keys in order | Proved: `sorted_entries` |
| The first and the last entry whose key passes a test: it is in the map, it passes, and no key of the map that passes comes before it, or after it | Proved for every ordered map: `first_found`, `first_passes`, `first_least`, `first_none`, and the same four for `last` |
| The entries between two keys are all of them, in order | Proved for every ordered map: `look_between` and `sorted_between` |
| Two maps with the same look-ups answer every question alike, whatever built them | Proved for any two implementations: `entries_same`, `first_same`, `last_same` and `between_same` |
| The tree stays balanced: below the root no row has more than 16 subtrees, and only the last subtree of a row may have fewer than 8 | Proved: `levels_fit`. It is part of the type of the map, so no program can build a tree without it |
| The root stays short: it has at most one subtree more for every 117,649 entries | Proved: `root_length` |
| A look-up makes at most 92 comparisons of keys and a change at most 98, and one more for every 117,649 entries | Proved about counts that are written beside the program: `find_count_leq` and `alter_count_leq`. See [below](#what-is-proved-about-the-cost) |
| `first`, `last` and `between` read a few paths of the tree and not the whole map | **Not proved.** Measured, and `tests/extraction.sh` fails if one of them reads the whole map |
| The laws rule out a map in the order of writing, a first entry that is never found, one that is not the first, bounds that are ignored, and an order in which two different keys are below each other | Proved: `not_as_they_came`, `not_blind`, `not_last`, `not_open` and `not_flat` in `WrongMaps.fj` |
| Accepted bookings never overlap, stay booked, and a refused request overlaps a booking | Proved for every ordered map: `no_overlap`, `book_keeps`, `book_accepted` and `refused` in `Bookings.fj` |
| The leaderboard's three answers are right about the list of scores that it was given | Proved for every ordered map: `between_count`, `best_count`, `best_above`, `nearest_above`, `nearest_first`, and `best_none` and `nearest_none` for the cases without an answer, in `Leaderboard.fj` |
| The native programs do what the proofs say | Proved up to `CoreIR`, and [trusted from there](../design/extraction.md). Tested against Python on 100 random inputs of up to 3,000 commands by `run.py`, and on 40 smaller ones by `tests/extraction.sh` |

## What is proved about the cost

`Programs.BTreeCost` has a function for the number of comparisons that a look-up makes, one for a change, and a bound on each. They cover every map that a program can build, because the shape of the tree is in its type.

- **No theorem ties the counts to the program.** They are recursive functions with one more for each comparison that the program makes, and a reader has to compare the two. [ADR-33](../decisions/adr-33-program-cost.md) decides how Feijoa will count the steps of the extracted program itself. When that exists, it takes the place of these counts.
- **Comparisons are not the whole cost.** Between two comparisons of a look-up there is a fixed amount of work. A change also cuts and joins rows, at most twice at each of the six levels, and those rows have at most 32 subtrees.
- **The bounds are for the worst case.** Each row is searched from its start, so six rows of 16 cost up to 92 comparisons where a well-balanced binary tree of a million entries needs about 20.

## Times

Native programs compiled with `leanc -O3` on a cloud machine with 4 cores. Each time is the best of three runs of the whole process, printed by `run.py`. The second line of each pair is the same program over Lean's `Std.TreeMap` ([Baseline.lean](m12-12-ordered-maps/Baseline.lean)).

| Program | 1,000 | 10,000 | 100,000 | 1,000,000 |
| --- | ---: | ---: | ---: | ---: |
| `with_tree`: write and find n entries, in no order | 0.004 s | 0.011 s | 0.131 s | 4.053 s |
| `Std.TreeMap` | 0.003 s | 0.006 s | 0.040 s | 0.446 s |
| `tree_up`: the same, with the keys going up | 0.004 s | 0.012 s | 0.114 s | 1.256 s |
| `Std.TreeMap` | 0.003 s | 0.007 s | 0.055 s | 0.615 s |
| `tree_near`: write n entries, then find the nearest keys below and above each | 0.004 s | 0.016 s | 0.206 s | 5.337 s |
| `Std.TreeMap` | 0.004 s | 0.008 s | 0.067 s | 0.755 s |
| `tree_drop`: write 2n entries and delete n | 0.005 s | 0.025 s | 0.409 s | 4.828 s for 500,000 |
| `Std.TreeMap` | 0.004 s | 0.011 s | 0.094 s | 0.521 s for 500,000 |
| `tree_slice`: write n entries and list n short ranges | 0.004 s | 0.013 s | 0.192 s | |
| `with_list`: `with_tree` over the sorted list | 0.008 s | 0.106 s for 4,000 | | |

The compiled code is large: 383 KB of Lean for `with_tree`, which takes 3 s to extract and 12 s to compile with three other builds beside it. The leaderboard uses three operations of the map and takes 35 s to compile. For small maps the sorted list has 28 KB.

### Where the factor comes from

Mostly from waiting for memory. Each item of a row is two objects, a cell of the list and a pair, and a look-up passes up to 16 of them at each level. When the keys go up, neighbours in the tree are neighbours in memory. For 300,000 entries that program runs 5.2 billion instructions in 0.35 s, and the one with keys in no order runs 4.3 billion in 0.62 s (counted with Valgrind's `cachegrind`). So the one with fewer instructions takes almost twice as long, and at a million entries three times.

We tried other shapes at 1,000,000 entries: rows of 4 to 8 with eight levels, 4 to 8 with ten, 6 to 12 with seven, and 5 to 10 with eight. All took between 3.6 and 4.2 s, with a variant of the program that compares fewer lengths, so the shape matters little. Arrays in the extractor would put a row in one place. That is [an open question of the design](../design/program-library.md#what-is-open), and a real program that is too slow with this map would be the reason to take it up.

## What timing found that the proofs did not

The first proved version of the tree was right in every law and balanced, and two of its operations read the whole map. "The last entry before a key" and "the entries between two keys" looked at one path of the tree in the source. The extracted programs went through every subtree, because a recursion over a list visits all of it when the recursive result is used under a condition *inside* another expression (#684). For a client that asks the nearest key a hundred thousand times, that is the difference between a second and more than 20.

- **The repair here** was to write both as loops that carry their answer along, and to prove them again.
- **The first speed test did not see it.** It mixed 100,000 commands from an empty map, and the slow draft took 5 s, within the limit. The test now writes 100,000 entries first. We ran it against the slow draft to see that it fails.
- **What would have caught it by proof** is a bound on the steps of the extracted program, which [ADR-33](../decisions/adr-33-program-cost.md) plans. A count written by hand beside the source would have shown the path that the source shows, and not the whole map that the program read.

## Why a B-tree of lists

Feijoa has no types that a user defines by recursion, so a tree has to be built from lists. We compared these ways.

| Way | Why not, or why |
| --- | --- |
| A sorted list | Kept as the plain implementation. Each operation reads up to the whole list |
| The hash map of `M12.10`, sorted when the order is asked for | Each question about the order costs a sort of the whole map |
| A tree over the digits of the key | Needs an encoding of each kind of key that keeps the order. A client could then not bring its own order |
| A binary tree with a fixed number of levels | The code grows with each level, and a million entries need at least 20 levels |
| Arrays or trees built into the extractor | Would be faster, and adds to what has to be proved or trusted. The factor above does not call for it yet |
| **A B-tree with six levels of lists** | Six levels suffice, because each row has 8 to 16 subtrees. Beyond 7<sup>6</sup> entries for each subtree, the root grows, and it is searched from its start |

The number of levels is fixed when the program is compiled. Up to about a million entries the root has fewer than ten subtrees, and at 100 million it may have 850, so the map is meant for sizes below some ten millions.

**The proof follows a known way.** Mündler and Nipkow [prove B<sup>+</sup>-trees](../bibliography.md#mündler-and-nipkow-2022) by comparing each operation on the tree with the same operation on the list of its entries, "splitting this list at the correct position". Our proofs do the same, level by level. Their tree is refined to arrays with binary search, and its leaves are linked. Ours has neither, and has verified deletion in the program that runs, which their imperative version leaves out.

## How others offer it

| Library | Questions about the order | Its condition |
| --- | --- | --- |
| [Lean's `Std.TreeMap`](../bibliography.md#lean-tree-map) | A function each for the nearest key at least, above, at most and below, and for the least and greatest | The comparison should satisfy laws, which lemmas ask for as instances |
| [Rust's `BTreeMap`](../bibliography.md#rust-b-tree-map) | `range` with two bounds, first and last | An order that changes while the map holds the keys is "a logic error" |
| [Java's `NavigableMap`](../bibliography.md#java-navigable-map) | `lowerEntry`, `floorEntry`, `ceilingEntry`, `higherEntry`, and views between two keys | |
| [Haskell's `Data.Map`](../bibliography.md#haskell-containers) | `lookupGE` and its relatives, and `takeWhileAntitone` for any test that goes down | "The user is responsible for ensuring that" the test goes down |

We take the general form of Haskell's: one operation `first` for any test that goes up with the keys, `last` for one that goes down, and `between` for two. The usual questions are derived from them. Where Haskell leaves the condition to the user, the laws here ask for a proof of it, and the library has the proofs for the usual tests.

## The client written by someone else

Another agent wrote `Leaderboard.fj` from the interface alone. It proved its theorems and never had to look inside an implementation. Its complaints changed the interface's file:

- Nothing said that two maps with the same look-ups give the same first entry or the same range. `first_same`, `last_same` and `between_same` do now.
- `last_is_last` says that a key above the answer is not in the map. The client needed that every key in the map is at or below the answer, which `last_greatest` and `first_least` now say.
- Writing `put D k v m` for an ordered map gives `UNSOLVED_META`, which does not say that `D.toFiniteMap` is needed. The header says so now.

With these the client became shorter. What it asked for and did not get: a law for the total over a range, a range that includes its upper end, a map from a list that adds up the values of equal keys, and named laws for `greatest` and its relatives, which now follow from those of `last` in one step.

## Changed statements

The statements about `all_keys` moved from `Programs.HashMap` to `Programs.AssocList`, because both trees use them: `all_keys`, `all_keys_intro` and `all_keys_at`. They are otherwise the same.

## Stop conditions

| Condition | Measured | Met? |
| --- | --- | --- |
| A client has to look inside an implementation | neither does | no |
| The fast map needs more than a hundred times the time of `Std.TreeMap` | 9 times at 1,000,000 entries | no |
| Library gate time over 10 minutes | 103 s for 221 modules | no |
| Acceptance of a false or mis-stated declaration | none | no |
| The same step failed three times for the same reason | none | no |

## What comes next

By the plan, stages alternate, so the next one is a port from Quince. In [the order for such parts](../design/program-library.md#the-order), checkers of answers from other programs are next.
