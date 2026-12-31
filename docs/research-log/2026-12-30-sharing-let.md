# 2026-12-30 — Values That `let` Must Compute Once (#593)

- **Question:** why does an extracted program compute the value of a `let` again at each use?
- **Cause:** three, one in the elaborator and two in the extractor.
- **In the elaborator:** `finishLetIn` substitutes the value when a use is dependent. `scanVarUsage` took `snd a` and the parts of a pair for dependent uses, also at a pair type that is not dependent. It also substituted a value with one use that can run many times, which [#622](2026-12-30-name-precautions-removed.md) repaired first.
- **Change:** the scan looks at the type of the pair ([design](../design/elaborator.md#sharing-in-local-let)). `scanVarUsage_count_eq_countVar` and `finishLetIn_shares_size_eq` hold for the new scan.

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

- **Where the first attempt fails, the time was exponential too.** A review of the change found it: a chain of functions that pass on a path argument, with a transport along it at the bottom ([#661](https://github.com/d2b4/feijoa/issues/661)). The fault is older than the change. Another thread had written a repair of the same fault for [#617 and #632](../design/finite-types-in-programs.md#remembering-what-failed), which remembers failed terms. Joined with this change it was still slow at 40 levels, for three reasons, found by printing each attempt:
  - It compared a term with its whole context, so a term with other unused variables around it was tried again.
  - A failure found inside a second attempt was forgotten when the error was one that had been remembered.
  - After 1,000 failures it changed to a search that does not keep values shared.
- **Now** ([design](../design/extraction.md#deeply-nested-programs-617-632-661)) the extractor numbers the used variables again before it compares, keeps every failure, and has no second search.

| Chain around a path argument | `main` before this change | The other repair joined with it | Now |
| --- | --- | --- | --- |
| `fst` of `fibstep (P (succ n))`, extracted | 0.06 s at 8 levels, over 20 s at 40 | 14 s at 40 levels | 0.1 s at 40 |
| the whole pair, extracted | 14.7 s at 7 levels | not timed at 40 | 0.1 s at 40, 0.7 s at 160 |
| `fst`, refused | 0.08 s at 8 levels, over 20 s at 40 | over 10 s at 40 levels | 0.1 s at 40, 1.8 s at 160 |
| `fst` of a `let` that uses both parts twice, refused | over 20 s at 20 levels | 6 s at 20 levels | 0.3 s at 40, 3.7 s at 120 |

- **What this taught:** the tests for sharing had one or two levels. A pass that lowers a term twice in any case needs a test with a chain of that case, also where the first attempt fails.
- **A second review found the lookup itself slow.** The first version of it searched by the shape of the first levels of a term, and all calls of a chain have the same shape. The first chain took 0.2 s at 40 levels and 25 s at 160, and the test, which had only 40 levels, was called "linear". The lookup now uses a hash of what is compared. Deeper chains then showed two more faults of the same kind: an error that evaluating cannot repair, such as a chain that is too deep or ends in an unsupported part, was not remembered, and each level doubled the time again. The test now has two depths, both kinds of ending, and a limit on the growth.
- **What that taught:** one depth cannot show how time grows. Measure two before writing a word such as "linear".
- **`bnd` needs the `let`.** As #596 wrote it, it computes its second part twice, and 10 turns still take over 20 s.
- **Hidden in native programs:** Lean's compiler merges equal calls, so the compiled copy of the first program took 0.03 s at 200,001 before the change. The text still doubled with every `let`. The compiler did not help the second kind: a value used once in a function that runs for 5,000 items took 6.8 s.
- **Effect on `lib/`:** 27 lines of the printed core changed, in 17 of the modules, and the core is 1% smaller. Checking the library takes as long as before (85 s and 87 s, once each).
- **Replay:** [LetSharing.fj](../../examples/surface/LetSharing.fj) and `tests/extraction.sh`.
