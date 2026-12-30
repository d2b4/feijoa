# `M12.10`: finite maps

- **Date:** 2026-12-30. **Commits:** the pull request that adds this report.
- **Replay:** `bash scripts/verify-lib.sh` checks the library, `bash tests/extraction.sh --filter "finite maps"` runs the test, and [run.py](m12-10-finite-maps/run.py) prints the times below.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 11, and issue #649. **Design:** [how the library of programming constructs should be built](../design/program-library.md). **Earlier stage:** [M12.9](m12-9-finite-types-and-sums.md).

## Result

The library has its first data structure for certified programs: a finite map, which a program can write, change, look up and list. No stop condition was met.

- **What was added:** an interface with laws, two implementations, the facts that follow from the laws, and hashes for common keys, in [`lib/Programs/`](../../lib/Programs/FiniteMap.fj). Two client programs and five wrong maps are in [`examples/finite_maps/`](../../examples/finite_maps/README.md).
- **What it makes possible:** a program with accounts, counters, an index or a set of keys seen, with a proof that holds for every implementation of the map. In [a sample of 43 modules](../design/program-library.md#the-problem) from real programs, look-up by a key came first among the missing parts for 7 to 10 of them.
- **How fast it is:** writing and finding 1,000,000 entries takes 0.63 s and 79 MB. The same program over Lean's `Std.HashMap` takes 0.27 s and 65 MB. On the machines of the two reviewers they took 0.98 s and 0.22 s, and 1.58 s and 0.54 s, so the factor is between 2 and 5. The list of entries is slower than either from about a thousand entries on.
- **Size:** 856 lines and 158 declarations in six modules, without blank and comment lines. The clients, the wrong maps and the programs for timing are 371 lines more. Each module checks in 0.2 s or less once its imports are checked.
- **What it assumes:** nothing. No declaration has an axiom.
- **What is not proved:** the running time, and the order in which a map lists its entries.
- **Feijoa changes:** none were needed. **Defects:** nothing false was accepted. Two refusals of something right were found, #647 and #648.

## What the proofs cover

| Property | How it is known |
| --- | --- |
| A look-up after a change gives the changed value at that key and the old one at every other key | Proved for every implementation: `find_alter`, and `find_put_same`, `find_put_other`, `find_drop_same` and `find_drop_other`, which do not mention the test for equal keys |
| The list of entries has exactly the entries of the map, with each key once | Proved: `inlist_entries`, `find_inlist`, `once_entries` |
| A total over the entries does not depend on their order or on the implementation | Proved for every commutative monoid: `map_total_same`. `map_total_alter` says how a change moves the total |
| A poor hash gives no wrong answer | Proved: the laws hold for `hash_map E H` with any function `H` |
| The laws rule out a map that forgets, one that lists nothing, one that lists a key twice, and a test for equal keys that always says no | Proved: `not_forgetful`, `not_single`, `not_silent`, `not_once` and `not_never` in `WrongMaps.fj` |
| Transfers between accounts give the balances of the specification, and their sum never changes | Proved for every map: `ledger_balance` and `ledger_sum` in `Ledger.fj` |
| Removing repeats keeps the same elements, each once | Proved for every map: `elem_distinct` and `no_repeat_distinct` in `Distinct.fj` |
| Removing repeats keeps the order of the first occurrences | Tested against Python, not proved |
| The native programs do what the proofs say | Proved up to `CoreIR`, and [trusted from there](../design/extraction.md). Tested against Python on 300 random inputs by `run.py`, and on 40 by `tests/extraction.sh` |
| The running time grows about in proportion to the number of operations | Measured below. `tests/extraction.sh` gives each program with 100,000 entries 20 s, about a hundred times what it needs, and a map as slow as the list would need minutes. Nothing is proved about time. [ADR-33](../decisions/adr-33-program-cost.md) decides how that will be done |
| Two maps with the same look-ups are equal | Not claimed, and false for both implementations, because the order of the entries shows |

## Times

Native programs compiled with `leanc -O3` on a cloud machine with 4 cores. Each time is the best of three runs of the whole process, printed by `run.py`.

| Program | 1,000 | 10,000 | 100,000 | 1,000,000 |
| --- | ---: | ---: | ---: | ---: |
| Write and find n entries, Lean's `Std.HashMap` | 0.004 s | 0.005 s | 0.024 s | 0.274 s |
| The same, `hash_map` | 0.004 s | 0.011 s | 0.062 s | 0.632 s |
| The same, `list_map_of` | 0.016 s | about 1 s, from 0.196 s for 4,000 | | |
| `ledger_nat`: n transfers between 100 accounts | 0.005 s | 0.015 s | 0.102 s | |
| `distinct_words`: n words of three letters | 0.007 s | 0.024 s | 0.168 s | |
| Write and list n keys, all multiples of 256 | 0.005 s | 0.018 s | 0.185 s | |

The last three rows include reading and printing the lists as JSON.

- **The multiples of 256 are there because the trial failed on them.** The map tried for the design took 11.2 s for 16,000 such keys, because it chose the place from the lowest digits of the key. The hash is now the remainder by the prime 1,048,573, so they spread.
- **The bad case that is left:** keys with the same hash share a place, which is a list. A thousand multiples of 1,048,573 take 0.014 s to write, and the time grows with the square of their number. Someone who chooses the keys can bring this about, so a program that takes keys from strangers needs another hash. `Std.HashMap` spreads by a hash too, and has the same weakness.
- **Beyond a million entries it gets slower with the size.** The tree has about a million places, whatever the map holds, so the lists in the places grow. In the review of #651, 10,000,000 entries took 15.1 s and 505 MB, against 3.8 s and 456 MB for `Std.HashMap`.
- **Where the factor comes from:** the nodes are lists, so a look-up passes up to 15 subtrees in each of five levels, where Lean's map reads one place of an array. We tried other shapes at 1,000,000 entries: four levels of 16 took 2.1 times as long as five, eight levels of 4 took 1.6 times and five of 8 took 4.8 times. Arrays in the extractor would close the rest of the gap. That is [an open question of the design](../design/program-library.md#what-is-open), and this factor alone does not call for it.

## How it differs from the design

[The design](../design/program-library.md#the-design) had an interface `Table`, with a value at every key, and an interface `Dict` for maps, built from a table with a list in each place. The library has one interface, `FiniteMap`.

- **One operation, `alter`, stands for every change at one key,** as `partial_alter` does in [std++](../bibliography.md#std). It takes a function from the old value, if there is one, to the new one. An implementation proves one law about changes, and `put`, `drop` and `update_or` are derived from it.
- **`entries` lists the map.** The design left this open. Two laws make it exact: looking a key up in the list gives what `find` gives, and no key is there twice.
- **The fast map is a tree and not a table built from pairs.** The code for a table doubled with each bit of the key, and eight bits took 5 to 9 s to extract. The tree is built by recursion on the depth, over a structure that holds a type and its operations. Its code grows by the same amount with each level. It extracts in under a second, with a million places in place of 256.
- **The test for equal keys has a structure of its own, `KeyEq`,** because tests for pairs and lists of keys are built from it, and both implementations share it.

## The client written by someone else

Another agent wrote `Ledger.fj` from the interface alone. It proved its theorems and never had to look inside an implementation. Its list of complaints changed the interface's file:

- The totals had no name for "the rest of the map", so the client proved again what `map_total_split` now says.
- It could not branch on `leq`: `nat_leq_dec` proves the right thing, and the extractor refuses it (#648). `nat_leqb` in `Programs.BoolTest` is the test to use.
- Counters and balances want a default for a missing key. `find_or`, `update_or` and `find_or_update` give that.
- It asked which imports a client needs, and what the laws leave open. The header of `FiniteMap.fj` now says both.

With these the client became shorter. Three complaints are left. No operation returns the old value and changes it in one pass. There is no sorted list of entries, which belongs with maps that keep keys in order. And the modules export short names such as `put` and `look`, which can clash with a client's own. A client can name what it imports, as in `import Programs.FiniteMap (FiniteMap, put)`.

## What slowed the work down

- **Two errors that name no cause.** `CANNOT_INFER` for a `trans` in a branch of a `match` (#647), and `UNSOLVED_META` for a `trans` whose middle step is a constant path. In both cases the way round is to state the step separately with its type.
- **A refusal that says little.** The extractor's answer for `nat_leq_dec` names neither the function nor a way round (#648).
- **Variables of a section** have to be named with `include` before a proof can use them, and a recursive call has to pass them again. The error speaks of an unknown name.
- **What went well:** the interface as an argument needed nothing from the language that was missing, every module checks in under a second, and a change to the tree touched no client.

## Stop conditions

| Condition | Measured | Met? |
| --- | --- | --- |
| A client has to look inside an implementation | neither does | no |
| The fast map needs more than a hundred times the time of `Std.HashMap` | 2 to 5 times at 1,000,000 entries, on three machines | no |
| Library gate time over 10 minutes | 99 s for 189 modules, with a build running beside it | no |
| Acceptance of a false or mis-stated declaration | none | no |
| The same step failed three times for the same reason | none | no |

## What comes next

By the plan, stages alternate, so the next one is a port from Quince. The next data structure is a map that keeps its keys in order, whose laws add a sorted list of entries to these.
