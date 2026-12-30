# Computing Each Value Once in the Checker

**Status:** proposal, 2026-12-30, for [issue 623](https://github.com/d2b4/feijoa/issues/623). [ADR-36](../decisions/adr-36-shared-evaluation.md) adopts it. Nothing is built yet. A trial and a proof on a small model support it ([log](../research-log/2026-12-30-shared-evaluation.md)).

**The recommendation.** The kernel's evaluator should run a term in an environment of delayed values, compute each value at most once, and turn the result back into a term. It gives the same answers as the evaluator we have, so every promise of the checker and the extractor stays as it is. Rocq's kernel and Agda work in this way.

## The problem

The evaluator substitutes. When a function is applied, each use of its parameter becomes a copy of the argument, and each copy is evaluated again. A recursion does the same with its recursive result. If each step uses that result twice, the time doubles with each step:

```text
def nxor (a b : Bool) : Bool :=
  match a with | true => (match b with | true => false | false => true end) | false => b end
def f (n : Nat) : Bool := match n with | zero => true | succ k => nxor (f k) (f k) end
theorem t : Path Bool (f 20) false := <i> false
```

| Program | Size | Now | Trial |
| --- | ---: | ---: | ---: |
| `f` above | 20 | 0.85 s | 0.00 s |
| | 1,000 | over 6 s | 0.00 s |
| | 4,000 | over 6 s | 0.01 s |
| A pair, both parts used in the next step | 20 | 0.00 s | 0.00 s |
| | 200 | over 6 s | 0.00 s |
| | 4,000 | over 6 s | 0.03 s |
| `finite_enumeration_repeats`, the library's search for a repeated value | 15 | 2.1 s, 1.3 GB | 0.0 s, 48 MB |
| | 17 | 5.7 s, 5.4 GB | 0.0 s, 55 MB |
| | 20 | not run | 0.1 s, 72 MB |
| | 40 | not run | 1.2 s, 430 MB |

Processor time of one run each on a 4-core cloud worker. For the search, the 2.0 s that its imports take are subtracted, and that figure varies by about 0.2 s. The first two programs ran with `--fuel 200000`. Lean's kernel checks `f 1000` in under 0.1 s beyond starting up.

This serves anyone who states what a program returns and lets the checker compute it, which is how the library tests its programs. It also serves the extractor, which calls the same evaluator ([ADR-30](../decisions/adr-30-one-evaluator.md)). The defect has been known as [`D10`](kernel.md#implemented-f1f2-strategy) since 2026-11-26. [ADR-21](../decisions.md#adr-21-verified-zero-closure-substitution-and-direct-conversion-dispatch-d17) declined an evaluator of this kind then because of the proofs it needs, and named this kind of growth as the reason to reconsider.

## The design

**Values.** An *environment* gives each variable a delayed value. A *delayed value* has three parts, and each is computed when it is first needed and then kept: the term it stands for, its value with definitions left folded, and its value with definitions unfolded. Lean's `Thunk` does the keeping. A *value* is a term in an environment, applied to delayed arguments.

**The two forms of a value.** The comparison of terms first looks at values with definitions folded. The unfolded form starts from the folded one, and does more only if that is a bare definition. Without this link the work is done once for each form. The first version of the trial did that, and two programs went from linear to quadratic time.

**What runs in the environment:** functions, pairs, paths applied to a point, and the recursors of `Bool`, `Nat`, sums and lists. The eliminators of truncations, quotients and pushouts run there on a point constructor. A recursor gives its step a delayed recursive result. A constructor keeps its arguments as delayed values, so that two uses of a pair share the parts.

**What does not.** All other rules, such as composition, coercion and `Glue`, take the term that the environment stands for, and work as they do now. Work is not shared across them. The [cctt notes](../bibliography.md#cctt) explain why this is hard: these rules substitute for interval variables inside values, and a plain substitution copies all that was shared.

**The result** is a term, the same one that substitution gives. The comparison of terms, the type checker and the extractor therefore do not change.

**The step limit** keeps its meaning. `--fuel` still bounds the depth of the evaluation. The number that a given term needs changes a little ([costs](#costs)).

**What it does not promise:** sharing between two results of the evaluator. The comparison of terms reads a value back at each constructor and evaluates its parts afresh, so comparing two long lists shares nothing between their elements. Nor does it bound the work. A recursion that calls itself on two different arguments still takes exponential time, as it does in any evaluator.

## Why the proofs carry over

The claim that everything rests on is that both evaluators give the same term:

> The new evaluator answers `r` with some amount of fuel exactly when the old one answers `r` with some amount of fuel. With more fuel, the new evaluator gives the same answer.

[`Model.lean`](../experiments/shared-evaluation/Model.lean) proves this for a small language with functions, pairs, numbers with recursion, and definitions that can stay folded. The proof has about 900 lines and uses only the axioms that the kernel allows, `propext` and `Quot.sound`. It has three parts:

1. **What the new evaluator answers, the old one answers.** The invariant is that each delayed value, if it gives an answer, gives one that the old evaluator finds for its term.
2. **What the old one answers, the new one answers.** This is the harder direction, because a delayed value fixes its fuel when it is made and not when it is used. The proof counts the steps of the old evaluation.
3. **More fuel changes no answer.**

From these, the kernel's theorems follow for the new evaluator. Soundness needs only the first part. Completeness says that some amount of fuel is enough, so it needs the second. The old evaluator stays in the code as the description that the proofs speak of, and is no longer run.

**Statements will change.** `BidirDecl` and `BidirSig`, which the completeness theorems are about, are defined with the evaluator. Their meaning stays the same up to the amount of fuel, and the pull request with the code has to prove that, in both directions, as [PR 552](https://github.com/d2b4/feijoa/pull/552) did for its change.

**Not proved yet:** the same for Feijoa's full language. The small one has none of the cubical rules. They work on terms, so each should need one step in each part: evaluate, read back, apply the old rule. That is an expectation and not a result.

## What others do

We read the files linked here, in the parts about keeping results.

| System | How it evaluates | How it shares |
| --- | --- | --- |
| [Rocq's kernel](../bibliography.md#rocq-lazy-reduction) | Terms with delayed substitutions, on a machine with a stack | A result overwrites the delayed term in place ([`Zupdate`](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/cClosure.ml#L185)) |
| [Agda](../bibliography.md#agda-fast-reduction) | A "call-by-need environment machine" ([`Reduce/Fast.hs`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce/Fast.hs)) | Pointers to delayed terms, updated in place |
| [Lean 4's kernel](../bibliography.md#lean-4-kernel-evaluator) | Substitution | [A table](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L721) from each term to its value |
| [Lean4Lean](../bibliography.md#lean4lean), a checker for Lean in Lean | Substitution | The same table, as a `HashMap` |
| [MetaRocq](../bibliography.md#metarocq)'s verified checker | Substitution, on a machine with a stack | We found no sharing in its reduction machine |
| [cctt](../bibliography.md#cctt), cubical | Environments | Its notes say that function application "works fine with either" need or value, and that laziness is essential in systems |
| [smalltt](../bibliography.md#smalltt) | Environments | Definitions are lazy, other arguments are evaluated at once |
| [cooltt](../bibliography.md#cooltt), cubical | Environments, with functions kept as a body and its environment | An argument is a value already |

So the fast checkers either evaluate in an environment or remember results, and the one whose reduction is verified does neither. Our design is Rocq's and Agda's, with two differences. We read the result back as a term at once, because Feijoa's other parts and proofs are about terms. And we do not update memory ourselves: `Thunk` does, and in Lean's logic a `Thunk` is just a function that has not been called.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Do nothing** | Honest programs are stopped. A search over 17 values needs 5.4 GB. |
| **A table of results, as in Lean** | It would keep the evaluator's rules and make the proofs easier: each entry is a fact about the old evaluator. But it needs a fast way to recognize a term. Lean's terms carry their hash and are compared by address first. Feijoa's carry no hash, and without one, reading a term with shared parts takes time in proportion to its size written out, which is exponential when an accumulator is used twice. Adding the hash changes the syntax that all rules and the model use, and comparing addresses is `unsafe` in Lean. The table would also have to pass through every function of the kernel. We did not try it. |
| **Compute the recursive result before the step uses it** | It evaluates results that nobody uses, so a search could no longer stop early. It computes only the outermost constructor, so the program with pairs would still double. It does nothing for functions that use an argument twice. |
| **Evaluate arguments at once everywhere,** as smalltt does for most | The first objection applies here too. Some terms that check today could run out of fuel. |
| **An explicit heap in place of `Thunk`** | It avoids the cost of `Thunk` (below). But values stay until the whole evaluation ends, and the proofs need invariants about the heap. It is the way to go if that cost matters. |
| **A separate evaluator for closed data,** like the one for [numbers](numerals.md) | It handles only the types it was written for, and needs its own proofs. The search uses functions, pairs, sums and truncations together. |
| **A fast evaluator without a proof,** with the present one for the final verdict | Danblick's [note of 2026-12-30](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/extraction/running-proposal.md#leave-the-evaluator-alone-for-now) suggests looking at this first. The final verdict would be as slow as now. |
| **Compare delayed values, not terms** | This would share work across the whole comparison. It changes the comparison and its proofs, about 6,000 lines, on top of the evaluator. It can come later, and this design does not get in its way. |

## Costs

- **Proofs.** The evaluator and its proofs of soundness and monotonicity are about 4,500 lines. The old ones stay, and the new evaluator and its three proofs come on top. The model suggests one to three thousand lines more. That is a guess.
- **Two evaluators in the code.** A new type former needs a rule in the old evaluator, and a line in the new one if it should share.
- **Programs that share nothing get slower.** Building a list of 1,000 elements by appending at its end, and then counting them, takes 0.8 s in place of 0.04 s, and stays quadratic. The number of steps is the same, and each costs up to 20 times more. A fifth of the time goes to `Thunk`, which marks each result for use by several threads. The implementation should bring this down, and report it.
- **The library is not slower.** Its 169 modules take 101 s from source with the trial and 104 s without, with the same output.
- **The step limit falls differently.** With the default of 1,024, `f 1000` runs out of fuel today. With the trial it is accepted, and `f 2000` runs out. In the other direction, `eightyCarried` in [`ClosedNumbers.fj`](../../examples/surface/ClosedNumbers.fj) needs 971 in place of 889, and two unit tests that set a limit of 32 need up to 64. A term close to the limit can thus be refused with `OUT_OF_FUEL` after the change. No module of the library is.
- **Stack.** With `--fuel` raised to 100 million, the trial overflows the stack at a recursion of 1,000,000 steps, which the present evaluator completes. At 300,000 it takes 0.9 s and 1 GB.
- **What we trust.** The program would run Lean's implementation of `Thunk`, in C, which is part of the runtime that we trust already.

## How to build it

1. **Wait for [issue 594](https://github.com/d2b4/feijoa/issues/594).** Its change to the evaluator for numbers touches the files next to this one.
2. **The evaluator and the three proofs,** beside the present one and not yet used.
3. **The switch:** the comparison, the checker and the extractor call it. This pull request has the changed statements, and tests that keep the gain: allocation counts at `N`, `2N` and `4N` for the first two programs and for the search.

The trial is a starting point and no more. It replaces the evaluator with `implemented_by`, which Feijoa forbids because the replacement is not proved.

## What is open

- **The default step limit.** It bounds depth, and depth says little about cost once work is shared. A higher default would let `f 2000` check. We leave it, because it is a separate choice.
- **Sharing in the comparison,** if programs that return long lists or trees turn out slow.
- **Sharing across composition and coercion.** [Issue 517](https://github.com/d2b4/feijoa/issues/517) may need it. This design does not address it.

**What would change the decision:** a rule whose read-back term differs from the one that substitution gives, or proofs for the full language that turn out several times longer than the guess above. The table of results would then be the next thing to try.
