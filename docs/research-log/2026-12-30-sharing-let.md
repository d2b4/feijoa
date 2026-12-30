# 2026-12-30 — Values That `let` Must Compute Once (#593)

- **Question:** why does an extracted program compute the value of a `let` again at each use?
- **Cause:** the elaborator, not the extractor. `finishLetIn` substitutes the value when a use is dependent, or when there is only one. `scanVarUsage` took `snd a` and the parts of a pair for dependent uses, also at a pair type that is not dependent. And one use inside a function that is passed on, or in the step of a recursion, may run many times.
- **Change:** the scan looks at the type of the pair, and records whether a use may run many times ([design](../design/elaborator.md#sharing-in-local-let)). `scanVarUsage_count_eq_countVar` and `finishLetIn_shares_size_eq` hold for the new scan.

| Program | Input | Before | After |
| --- | --- | --- | --- |
| twelve `let`s, each using both parts of the pair before it, `extract --run` | 2,001 | 1.7 s | 0.05 s |
| the same | 200,001 | about 100 times as long, not run | 0.26 s |
| the emitted text of the same | | 1.3 MB | 24 KB |

- **Hidden in native programs:** Lean's compiler merges equal calls, so the compiled copy of the first program took 0.03 s at 200,001 before the change. The text still doubled with every `let`. The compiler did not help the second kind: a value used once in a function that runs for 5,000 items took 6.8 s.
- **Effect on `lib/`:** 27 lines of the printed core changed, in 17 of the modules, and the core is 1% smaller. Checking the library takes as long as before (85 s and 87 s, once each).
- **Replay:** [LetSharing.fj](../../examples/surface/LetSharing.fj) and `tests/extraction.sh`.
