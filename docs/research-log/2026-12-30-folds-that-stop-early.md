# 2026-12-30 — Folds That Stop Early (#592, #599)

- **Question:** why is an extracted merge of two lists quadratic when its inner recursion is delayed, and exponential when it is not?
- **Cause:** one for both. `natFold` and `listFold` start at the end and compute every recursive result before the step looks at anything. #568 had solved this for folds over `Nat` to functions only.
- **Change:** `listFoldFun`, `natFoldStop` and `listFoldStop` in CoreIR, chosen by the new pass `IRExpr.optDemand` ([design](../design/extraction.md#folds-that-stop-early-592-599)).
- **First attempt:** the base case was still computed before the fold. In the merge it is `cons x (rest nil)`, which visits the rest of the first list, so 20,000 items took 2.6 s and the time was still quadratic. The base case is now a function that runs only if the fold reaches it.
- **Second attempt:** a merge that picks its result through a helper function, or that names the recursive result before it compares, stayed exponential. The test programs of [another trial](https://github.com/d2b4/danblick/pull/129) for the same defect showed it. That trial moves a `let` into the one branch that uses it, and its code and proof for this are now the first part of `optDemand`. Added here: several branches may use the value, through a function that computes it.
- **Third correction:** Lean refused an `if` whose condition begins with a `let`, which the pass can produce. The printer now puts the condition under `id`, as in that trial.
- **Fourth correction, from the review of [#606](https://github.com/d2b4/feijoa/pull/606):** every step kept a function, also one that only passes the recursive result on. A search over 300 million numbers held 7 GB, where the loop on `main` held 9 MB. A step now says that it passes the result on (`FoldStep`), and a fold over numbers keeps at most a million functions ([measurements](../design/extraction.md#folds-that-stop-early-592-599)).
- **Proofs:** all new theorems compile without `sorry`. `IRExpr.eval_optDemand` says that the pass keeps every value.

| Program | Input | Before | After |
| --- | --- | --- | --- |
| merge, written in the usual way | two lists of 10 | 0.010 s | 0.005 s |
| the same | two lists of 12 | 0.072 s | 0.005 s |
| the same | two lists of 20,000 | exponential, not run | 0.03 s |
| the same | two lists of 1,000,000 | exponential, not run | 1.6 s, 883 MB |
| merge with a helper function that picks the result | two lists of 12 | 0.057 s | 0.005 s |
| the same | two lists of 100,000 | exponential, not run | 0.13 s |
| merge with a delayed inner recursion | two lists of 2,000 | 0.23 s | 0.01 s |
| the same | two lists of 20,000 | 7.7 s | 0.04 s |
| insertion sort | 10,000 numbers in order | 2.2 s | 0.01 s |
| the same | 10,000 numbers in reverse order | 1.5 s | 1.0 s |
| insert at the end | a list of 1,000,000 | 0.87 s, 420 MB | 0.88 s, 420 MB |
| the last k below n that 7 divides | n = 10⁶ | 0.015 s | 0.016 s |
| the same | n = 10²⁰ | stopped after 20 s | 0.01 s |

- **Compared with Python:** a loop over the two lists, with reading and printing, takes 0.8 s and 171 MB for two lists of a million, and 0.14 s for 100,000, where the extracted program takes 0.15 s.
- **Stack:** the merge of two lists of a million did not overflow, though its outer recursion is not a tail call. A fold that stops early keeps the steps that wait in a list.
- **Run time:** measured once each on a 4-core cloud worker with `leanc -O3`, with reading and printing the lists. "Before" is the extractor with the changes of #586.
- **Replay:** [ListRecursion.fj](../../examples/surface/ListRecursion.fj) has the usual merge and the search, and `tests/extraction.sh` runs them. The delayed merge is `mergeDNat` of #592.
