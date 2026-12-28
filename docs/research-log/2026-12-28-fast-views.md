# 2026-12-28 — Views of imports are put together more than 50 times faster

- **Question:** can a check put the checked interfaces of its imports together without the list searches that took [150.7 s over the library](2026-12-27-checked-interface-files.md), and still give the view that the proofs are about?
- **Method:** `fastViewOf` finds the number of each name in a hash table, and accepts it only after finding that name at that place in an array. `fastViewOf_eq` proves that it gives what `viewOf` gives. The prototype [CheckAlone.lean](../experiments/object-files/CheckAlone.lean) ran on all 132 library modules again with `fastViewOf`, as one process on the same 4-core cloud worker. One run each.
- **Result:** the same 132 modules pass, and all 132 files are byte for byte those of the first run.

| Putting the view together | `viewOf` | `fastViewOf` |
| --- | ---: | ---: |
| All 132 modules | 150.7 s | 2.8 s |
| Slowest module (`Lib`, 2,741 declarations) | 7.9 s | 0.12 s |

- **The check itself is now the larger part.** Name lookup, the kernel and the matcher took 6.9 s in this run.
