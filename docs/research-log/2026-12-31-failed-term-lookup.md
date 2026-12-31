# 2026-12-31 — Looking Up Failed Terms Was Too Slow (#697)

- **Question:** why did two programs over finite types take 2 and 10 times as long to extract after [#655](https://github.com/d2b4/feijoa/pull/655)?
- **Found by:** timing the repair of [#631](https://github.com/d2b4/feijoa/issues/631) against the `main` before and after #655. Independently, the work on [programs over finite types](../design/finite-types-in-programs.md) met a worse case.
- **Cause:** #655 finds terms that failed before by a hash of the term, the expected type and the types of the variables that these need. Once any term has failed, that hash was computed for every term that the extractor meets. In a search over `Fin 60` these were 27,308 lookups and 35% of all instructions, and most of that was reading the types of variables. In a search over `Fin 14` whose terms share their parts, 9.5 of 13.8 billion instructions went into visiting shared parts again.
- **Change:** a lookup compares the shape of the call first and ends there in most cases. The hash is computed only if a failed term has the same shape, and it leaves out the variables ([design](../design/extraction.md#deeply-nested-programs-617-632-661)).

Processor time to extract, or allocations where the row says so, once each on the same machine:

| Program | Before #655 (`e9f2ba9`) | #655 (`aa4f3c3`) | Now |
| --- | --- | --- | --- |
| a search over all pairs of `Fin 200` | 3.2 s | 6.2 s | 3.3 s |
| the same at 100, millions of allocations | 21.5 | 30.4 | 21.9 |
| `repeated_in 15` of [Library.fj](../experiments/fin-extraction/Library.fj) | 4.2 s | 6.9 s | 3.2 s |
| `repeated_in 19` | 5.4 s | 52.5 s | 5.4 s |
| `repeated_in 29` | 25.8 s | not timed | 25.7 s |

- **The deep chains of #655** are as fast as with it or faster: 160 nested `let`s that are refused take 0.7 s instead of 1.6 s, and 80 levels of functions with two arguments around a sum 17 s instead of 30 s.
- **Why the checks of #655 missed it:** they timed chains of nested calls, whose terms are small, and compared the emitted text of the library, which did not change. No check timed a program with hundreds of variables in scope against the version before. And the bound on the hash was in the size of the term, which counts a shared part each time it is used.
- **What that taught:** after a change to the extractor, compare the time of large programs with the `main` before it, not only the programs that the change is about. A bound in the size of a term says little about a term that shares its parts.
- **A mistake in the repair, found by both reviews of [#702](https://github.com/d2b4/feijoa/pull/702):** the shape of a term was read along one path to its end, for each part of the term, also when nothing had failed. So a chain of 20,000 successors took 2.1 s instead of 0.1 s, and four times as long at twice the length. The first bound that was proved, three steps for each node of the term, allows exactly that: each part of a chain was looked up at the cost of the rest. The path now ends after 64 nodes, and the bound is a constant. The lesson: what counts is the cost of all lookups together, so a function that runs at every part of a term needs a bound that does not grow with the term.
- **Proofs:** `Failed.why?_inTerm` and `Failed.why?_inTerm_of_isSome` say that the two new comparisons never hide a failed term. `Tm.shape_steps_le` bounds the first by a number that does not depend on the term. All depend on `[propext, Quot.sound]` at most.
- **Not ruled out:** a program whose lookups agree in shape and have large shared parts ([#698](https://github.com/d2b4/feijoa/issues/698)). Six further programs made for this showed none: five took as long as before #655, and one took over 60 s with either version.
- **Replay:** `bash tests/boundaries.sh --filter '[#697]'`. On `aa4f3c3` it fails with 30,379,762 allocations, and the second program takes 26 times as long as checking it instead of 3 times. With the shape read to its end, the chain takes 10 to 40 times as long as checking it instead of about as long.
