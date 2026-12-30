# 2026-12-30 — Values That `let` Must Compute Once (#593)

- **Question:** why does an extracted program compute the value of a `let` again at each use?
- **Cause:** three, one in the elaborator and two in the extractor.
- **In the elaborator:** `finishLetIn` substitutes the value when a use is dependent, or when there is only one. `scanVarUsage` took `snd a` and the parts of a pair for dependent uses, also at a pair type that is not dependent. And one use inside a function that is passed on, or in the step of a recursion, may run many times.
- **Change:** the scan looks at the type of the pair, and records whether a use may run many times ([design](../design/elaborator.md#sharing-in-local-let)). `scanVarUsage_count_eq_countVar` and `finishLetIn_shares_size_eq` hold for the new scan.

| Program | Input | Before | After |
| --- | --- | --- | --- |
| twelve `let`s, each using both parts of the pair before it, `extract --run` | 2,001 | 1.7 s | 0.05 s |
| the same | 200,001 | about 100 times as long, not run | 0.26 s |
| the emitted text of the same | | 1.3 MB | 24 KB |

- **In the extractor:** the first repair did not help the [step counter of #596](2026-12-30-program-cost.md), a generated program that calls polymorphic functions which return pairs. The extractor substituted the argument of such a function, and also when it took `fst` or `snd` of a call ([design](../design/extraction.md#arguments-computed-once-593)).

| Step counter of `Robin.robin`, two jobs, `extract --run` | 4 turns | 10 turns | 1,000 turns |
| --- | --- | --- | --- |
| before | 5.9 s | 14 s | |
| with `bnd` written with a `let`, before | 7.9 s | 16 s | |
| the same, with the elaborator repaired | 0.74 s | stopped after 12 s | |
| the same, with the extractor repaired too | 0.08 s | 0.08 s | 0.09 s |

- **A first version of the extractor's repair was exponential in another place.** It lowered `fst p` from `p` and, when that failed, again from the evaluated pair. In a nested sum of rationals it failed at every level, so the time beyond the 1 s for the imports grew three to five times with each term: 1.6 s in all for five terms, 3.9 s for six, over two minutes for nine. `tests/boundaries.sh` found it. The extractor now asks for the type first, and a sum of nine takes 1.3 s and gives the same text.
- **The second version was exponential in a chain of functions that return pairs.** Another thread found it before the change merged. With `p0 n := (succ n, n)` and `p(i+1) n := (snd (pi n), fst (pi n))`, each part of a call lowered the whole call below it, which uses the one below that twice. The extractor now unfolds such a call step by step, and shares an argument that the part uses more than once ([design](../design/extraction.md#arguments-computed-once-593)). Sharing every argument was not enough: it lowered the numerator of each sum of fractions to get the denominator, and a sum of 16 took over two minutes, which `tests/boundaries.sh` found. `tests/extraction.sh` extracts chains of 40 levels.

| `fst` of a chain of 16 levels | Before #593 | Second version | Now |
| --- | --- | --- | --- |
| `(snd (P n), fst (P n))` | 0.05 s | 1.4 s | 0.07 s |
| `(snd (P (mul n n)), fst (P (mul n n)))` | 1.1 s, 941 KB of text | 6.2 s, 24 KB | 0.10 s, 24 KB |
| `let a := mul n n in (add a (snd (P a)), fst (P a))` | 1.4 s, 1.6 MB | 4.4 s, 25 KB | 0.11 s, 24 KB |

- **What this taught:** the tests for sharing had one or two levels. A pass that lowers a term twice in any case needs a test with a chain of that case.
- **`bnd` needs the `let`.** As #596 wrote it, it computes its second part twice, and 10 turns still take over 20 s.
- **Hidden in native programs:** Lean's compiler merges equal calls, so the compiled copy of the first program took 0.03 s at 200,001 before the change. The text still doubled with every `let`. The compiler did not help the second kind: a value used once in a function that runs for 5,000 items took 6.8 s.
- **Effect on `lib/`:** 27 lines of the printed core changed, in 17 of the modules, and the core is 1% smaller. Checking the library takes as long as before (85 s and 87 s, once each).
- **Replay:** [LetSharing.fj](../../examples/surface/LetSharing.fj) and `tests/extraction.sh`.
