# 2026-12-31 — A Gate That Would Have Stopped #655 (ADR-45)

- **Question:** which rule for proved costs would have stopped the slowdown of [#697](https://github.com/d2b4/feijoa/issues/697), which came in with #655 though the gate of ADR-40 was green? The answer is [the rule](../design/checker-cost.md#the-rule).
- **Change:** `tools/CostCoverage.lean` sorts the functions without a bound by their recursion, gives each a fingerprint, and does not take a bound in the size of a term written out. New: `Feijoa/Cost/Stored.lean`, `cost_exceptions.txt`, `cost_phases.txt`.
- **Proofs:** `Tm.size_not_bounded_by_stored`. A pair of twice the same, `k` levels deep, has at most `k + 1` different parts, and `Tm.fold`, the walk that #655 bounded by `5 * size`, takes at least `2 ^ k` steps on it.

## The trial

The new tool ran on the trees before (e9f2ba9) and after (aa4f3c3) #655. These lines are new after it. A list that only shrinks refuses them all:

| Kind | Functions |
| --- | --- |
| Bound in the size written out | `Tm.fold`, `Ty.fold`, `Tm.renumber`, `Ty.renumber`, `usedFrom`, `Tm.waits`, `Tm.args`, `Tm.callee?`, and changed: `Ctx.lookupFastAux` |
| Can double, no bound | `isCheap`, and changed: `lowerTm`, `whnfTm`, `whnfTy` |
| Counts down a number, no bound | `callHead`, `callTy`, `headStep`, `spineTy` |
| Visits each part once, no bound | `diagnosticOfExtractErr`, `timesUsed`, `IRExpr.atEnds`, and changed: `IRExpr.optDemand`, `scanVarUsage` |
| Count written by hand | `Fold.add.steps`, `Fold.tag.steps`, `Fold.var.steps` |

The slowness of #697 was in `Tm.fold`, reached from the hash `problemHash`, and in reading the types of variables, which is `Ctx.lookupFastAux` and `usedFrom`.

The tree before has `Numbered.checkBody`, the function behind #673, among those that can double. In the matcher of #689 it is no longer there.

## What the gate can't see

- **Work repeated by a caller.** A search that forgets an attempt has functions that each look fine. #703 was one: a success of the extractor did not pass on what had failed inside it, so nested parts took exponential time. It was found from the condition that a theorem on the whole search needs, and not from a slow program, and #710 repaired it. That is why each phase needs its own theorem.
- **A new function that is not recursive.** One that folds over its list three deep with `List.foldl` is cubic and passes, with no bound and no line. Its steps count in the bound of a caller, if the caller has one. If the caller is on the list, its fingerprint stays when such a helper changes. The theorem for the phase would catch it.
- **A bound that is true and too large.** The degree is for the reviewers to read.
- **A size under another name.** The tool looks for a recursive function on terms in the assumptions and the right side of a bound. A structure that carries such a number as data would get past it.
