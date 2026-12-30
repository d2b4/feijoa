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
| | 1,000 | over 30 s | 0.00 s |
| | 4,000 | over 30 s | 0.01 s |
| A pair, both parts used in the next step | 20 | 0.00 s | 0.00 s |
| | 1,000 | over 30 s | 0.00 s |
| | 4,000 | over 30 s | 0.01 s |
| A chain of definitions, each using the one before twice | 22 | 2.9 s | 0.00 s |
| | 200 | over 30 s | 0.01 s |
| `finite_enumeration_repeats`, the library's search for a repeated value | 15 | 2.1 s, 1.3 GB | 0.2 s, 48 MB |
| | 17 | 5.7 s, 5.4 GB | 0.0 s, 54 MB |
| | 20 | not run | 0.6 s, 66 MB |
| | 40 | not run | 0.9 s, 330 MB |

Processor time of one run each on a 4-core cloud worker. For the search, the 1.8 s to 2.0 s that its imports take are subtracted, and that figure varies by about 0.5 s. The first two programs ran with `--fuel 200000`. Lean's kernel checks `f 1000` in about 0.2 s beyond starting up, and `f 4000` in 2.4 s ([file](../experiments/shared-evaluation/LeanKernel.lean)).

This serves anyone who states what a program returns and lets the checker compute it, which is how the library tests its programs. It also serves the extractor, which calls the same evaluator ([ADR-30](../decisions/adr-30-one-evaluator.md)). The defect has been known as [`D10`](kernel.md#implemented-f1f2-strategy) since 2026-11-26. [ADR-21](../decisions.md#adr-21-verified-zero-closure-substitution-and-direct-conversion-dispatch-d17) declined an evaluator of this kind then because of the proofs it needs, and named this kind of growth as the reason to reconsider.

## The design

**Values.** An *environment* gives each variable a delayed value. A *delayed value* has two parts, and each is computed when it is first needed and then kept: the term it stands for, and its value. Lean's `Thunk` does the keeping. A *value* is a constructor with delayed arguments, a definition left folded, or a term in an environment, applied to delayed arguments.

**Folded and unfolded definitions.** The comparison of terms first looks at values with definitions folded, and unfolds them only if it must. We adopt *glued evaluation* ([terminology](../terminology.md#glued-evaluation)) for this, from [smalltt](../bibliography.md#smalltt): a definition's value keeps its folded form together with the delayed value that it unfolds to. As in smalltt, only definitions have two forms, and everything else is computed once for both. What differs is the purpose. smalltt uses the folded form to keep the output of its elaborator small, and we use it because Feijoa's comparison asks for it. The first version of the trial computed the two forms separately, and two programs went from linear to quadratic time.

**One value for each definition.** A definition that is not a function has one delayed value, which all its uses share, as in Rocq. Without this, a chain of definitions that each use the one before twice still doubles in time ([issue 636](https://github.com/d2b4/feijoa/issues/636)). A definition uses only earlier ones, so its value can be made from the values of those before it, with no cycle. They are kept in a tree, each part of which is made when it is first needed, so a definition that is not used costs nothing. No value is kept for a function, because unfolding it is no work, nor for a definition at the head of the evaluated term, because that one is needed only once there. The library needs this second exception: nearly every evaluation there that unfolds such a definition unfolds one, and keeping its value made some modules take up to twice as long.

**What runs in the environment:** functions, pairs, paths applied to a point, and the recursors of `Bool`, `Nat`, sums and lists. The eliminators of truncations, quotients and pushouts run there on a point constructor. A recursor gives its step a delayed recursive result. A constructor keeps its arguments as delayed values, so that two uses of a pair share the parts.

**What does not.** All other rules, such as composition, coercion and `Glue`, take the term that the environment stands for, and work as they do now. Work is not shared across them. The [cctt notes](../bibliography.md#cctt) explain why this is hard: these rules substitute for interval variables inside values, and a plain substitution copies all that was shared.

**The result** is a term, the same one that substitution gives. The comparison of terms, the type checker and the extractor therefore do not change.

**The step limit** still bounds the depth of the evaluation, with one difference: the value of each definition gets the full `--fuel`, because its uses share it and may be at different depths. The depth is then bounded by the limit times the number of definitions that use each other in a row. The number that a given term needs changes a little ([costs](#costs)).

**What it does not promise:**

- **A definition with universe parameters** is evaluated again at each use. A chain of 20 such definitions takes 1.4 s with the trial and 0.5 s now. Rocq keeps one value for each choice of levels. We leave this to issue 636.
- **The evaluator for numbers** ([numerals](numerals.md)) stays as it is. A comparison of numbers with a literal on one side runs it first, and it copies the value of a `let` or a definition to each use. 20 `let`s over numbers, each used twice, take 4.3 s and 184 MB now, and no less with the trial. The same `let`s looked at through a truth value take 1.4 s now and 0.00 s with the trial. Issue 636 holds this case too.
- **Sharing between two results of the evaluator.** The comparison of terms reads a value back at each constructor and evaluates its parts afresh, so comparing two long lists shares nothing between their elements.
- **A bound on the work.** A recursion that calls itself on two different arguments still takes exponential time, as it does in any evaluator.

## Why the proofs carry over

The claim that everything rests on is that both evaluators give the same term:

> The new evaluator answers `r` with some amount of fuel exactly when the old one answers `r` with some amount of fuel. With more fuel, the new evaluator gives the same answer.

[`Model.lean`](../experiments/shared-evaluation/Model.lean) proves this for a small language with functions, pairs, numbers with recursion, and definitions that can stay folded. The proof has about 1,000 lines and uses only the axioms that the kernel allows, `propext` and `Quot.sound`. It has three parts:

1. **What the new evaluator answers, the old one answers.** The invariant is that each delayed value, if it gives an answer, gives one that the old evaluator finds for its term.
2. **What the old one answers, the new one answers.** This is the harder direction, because a delayed value fixes its fuel when it is made and not when it is used. The proof counts the steps of the old evaluation.
3. **More fuel changes no answer.**

**Why through the old evaluator.** [McTT](../bibliography.md#mctt) proves an evaluator with environments and readback directly against the typing rules, with a model of semantic values, in about 12,000 lines of Rocq for all of its theory. For Feijoa such a proof would need a semantic model of every rule, the cubical ones included. Feijoa already has its evaluator proved against its rules. Agreement with that one compares two programs, needs no typing, and leaves the proofs that exist as they are. The price is that the old evaluator stays in the code.

From these three facts, the kernel's theorems follow for the new evaluator. Soundness needs only the first part. Completeness says that some amount of fuel is enough, so it needs the second. The old evaluator stays in the code as the description that the proofs speak of, and is no longer run.

**Statements will change.** `BidirDecl` and `BidirSig`, which the completeness theorems are about, are defined with the evaluator. Their meaning stays the same up to the amount of fuel, and the pull request with the code has to prove that, in both directions, as [PR 552](https://github.com/d2b4/feijoa/pull/552) did for its change.

**Not proved yet:** the same for Feijoa's full language, or for the trial as it is now. The model keeps the folded and the unfolded value of every term side by side, and the trial only those of a definition. The model also evaluates a definition at each use. One value for each definition needs the first fact for definitions as well, by induction on their order. The small one has none of the cubical rules. They work on terms, so each should need one step in each part: evaluate, read back, apply the old rule. That is an expectation and not a result.

## What others do

We read the files linked here, in the parts about keeping results.

| System | How it evaluates | How it shares |
| --- | --- | --- |
| [Rocq's kernel](../bibliography.md#rocq-lazy-reduction) | Terms with delayed substitutions, on a machine with a stack | A result overwrites the delayed term in place ([`Zupdate`](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/cClosure.ml#L185)). [A table](https://github.com/rocq-prover/rocq/blob/V9.1.1/kernel/cClosure.ml#L339-L427) keeps one delayed term for each definition and choice of levels, so all uses share its value |
| [Agda](../bibliography.md#agda-fast-reduction) | A "call-by-need environment machine" ([`Reduce/Fast.hs`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce/Fast.hs)) | Pointers to delayed terms, updated in place |
| [Lean 4's kernel](../bibliography.md#lean-4-kernel-evaluator) | Substitution | [A table](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L721) from each term to its value |
| [Lean4Lean](../bibliography.md#lean4lean), a checker for Lean in Lean | Substitution | The same table, as a `HashMap` |
| [McTT](../bibliography.md#mctt), a verified kernel | Environments, with functions kept as a body and its environment, and readback to terms | It evaluates each argument and each recursive result once, before the use |
| [MetaRocq](../bibliography.md#metarocq)'s verified checker | Substitution, on a machine with a stack | We found no sharing in its reduction machine |
| [cctt](../bibliography.md#cctt), cubical | Environments | Its notes say that function application "works fine with either" need or value, and that laziness is essential in systems |
| [smalltt](../bibliography.md#smalltt) | Environments, with glued evaluation | Definitions are lazy, other arguments are evaluated at once |
| [cooltt](../bibliography.md#cooltt), cubical | Environments, with functions kept as a body and its environment | An argument is a value already |

So the fast checkers either evaluate in an environment or remember results. Of the two verified ones, MetaRocq does neither, and McTT evaluates in an environment, which shows that such an evaluator can be verified. McTT computes arguments at once, which we [decline](#alternatives), so its proofs do not cover delayed values. Our design is Rocq's and Agda's, with two differences. We read the result back as a term at once, because Feijoa's other parts and proofs are about terms. And we do not update memory ourselves: `Thunk` does, and in Lean's logic a `Thunk` is just a function that has not been called.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Do nothing** | Honest programs are stopped. A search over 17 values needs 5.4 GB. |
| **A table of results, as in Lean** | It would keep the evaluator's rules and make the proofs easier: each entry is a fact about the old evaluator. But it needs a fast way to recognize a term. Lean's terms carry their hash and are compared by address first. Feijoa's carry no hash, and without one, reading a term with shared parts takes time in proportion to its size written out, which is exponential when an accumulator is used twice. Adding the hash changes the syntax that all rules and the model use, and comparing addresses is `unsafe` in Lean. The table would also have to pass through every function of the kernel. We did not try it. |
| **Evaluate a definition at each use** | It is simpler, and the second version of the trial did it. A chain of 22 definitions, each used twice, takes 5.5 s then, more than now. |
| **Keep the values of definitions for the whole check,** and not for one evaluation | It would share more, and pay for each definition once. But the table would have to pass through every function of the kernel, and a value made under one set of face conditions would be used under another. Where the conditions contradict each other, the old evaluator can give a different term, so the claim that both agree would need an exception. We did not try it. |
| **Compute the recursive result before the step uses it** | It evaluates results that nobody uses, so a search could no longer stop early. It computes only the outermost constructor, so the program with pairs would still double. It does nothing for functions that use an argument twice. |
| **Evaluate arguments at once everywhere,** as McTT does, and smalltt for most | The first objection applies here too. Some terms that check today could run out of fuel. |
| **An explicit heap in place of `Thunk`** | It avoids the [marking](#where-sharing-costs-time) that `Thunk` does. But values stay until the whole evaluation ends, and the proofs need invariants about the heap. It is the way to go if that cost matters. |
| **A separate evaluator for closed data,** like the one for [numbers](numerals.md) | It handles only the types it was written for, and needs its own proofs. The search uses functions, pairs, sums and truncations together. |
| **A fast evaluator without a proof,** with the present one for the final verdict | Danblick's [note of 2026-12-30](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/extraction/running-proposal.md#leave-the-evaluator-alone-for-now) suggests looking at this first. The final verdict would be as slow as now. |
| **Compare delayed values, not terms** | This would share work across the whole comparison. It changes the comparison and its proofs, about 6,000 lines, on top of the evaluator. It can come later, and this design does not get in its way. |

## Costs

- **Proofs.** The evaluator and its proofs of soundness and monotonicity are about 4,500 lines. The old ones stay, and the new evaluator and its three proofs come on top. The model suggests one to three thousand lines more. That is a guess.
- **Two evaluators in the code.** A new type former needs a rule in the old evaluator, and a line in the new one if it should share.
- **Programs that share nothing get slower,** by up to 8 times in our tests ([below](#where-sharing-costs-time)).
- **The library takes about the same time.** Its 169 modules, from source and side by side, took 86 s with the trial and 85 s without, and in a second run 85 s and 84 s. The output is the same.
- **The step limit falls differently.** With the default of 1,024, `f 1000` runs out of fuel today. With the trial it is accepted, and `f 2000` runs out. In the other direction, `eightyCarried` in [`ClosedNumbers.fj`](../../examples/surface/ClosedNumbers.fj) needs 969 in place of 889, and two unit tests that set a limit of 32 need up to 64. A term close to the limit can thus be refused with `OUT_OF_FUEL` after the change. No module of the library is.
- **Memory for long recursions.** With `--fuel` raised to 100 million, `f 1000000` takes 1.1 s and 1.7 GB. The first trial overflowed the stack there.
- **What we trust.** The program would run Lean's implementation of `Thunk`, in C, which is part of the runtime that we trust already.

## Where sharing costs time

| Program, nothing used twice | Now | First trial | Trial |
| --- | ---: | ---: | ---: |
| Append 1,000 elements at the end of a list, one by one, and count them | 0.04 s | 0.83 s | 0.34 s |
| The same with 4,000 | 0.86 s | 16.3 s | 6.5 s |
| 100,000 steps, a truth value carried along | 0.11 s | 0.45 s | 0.38 s |
| 100,000 steps, the recursive result used once | 0.06 s | 0.25 s | 0.16 s |
| Two calls on different arguments, 17 deep | 0.33 s | 0.18 s | 0.09 s |

Processor time, the best of three runs, with the first trial measured on an earlier occasion. The number of steps is the same in all columns, and appending is quadratic in all of them.

**Where the time goes.** To keep a result, a step has to make objects that a plain substitution does not make. By the checker's own count (`--stats`), a step of appending makes 13 objects, and 4 with the present evaluator. Each `Thunk` that is run also marks its result, and all that the result holds, for use by several threads. Counting the references to a marked object takes slower, atomic instructions from then on. With the marking switched off in the compiled program, as an experiment, appending took 0.19 s in place of 0.32 s, and 3.3 s in place of 5.8 s. So about 40% of the time is the marking, and most of the rest is making and freeing the objects.

**What we could avoid.** The first trial made 29 objects a step, and it marked terms that it had not computed. The trial in the patch now makes a constructor's value directly, puts the unfolding of a definition in its value, passes the context as one object, and runs no `Thunk` where the environment is empty. It takes 40% to 85% of the first one's time on the programs above.

**Sharing only what is used more than once** would help little here. In `cons h (app t ys)`, the recursive result is written once. But it goes into a list cell, and whoever takes the cell apart twice uses it twice. Leaving that unshared is the doubling again, in the program with pairs for example. One occurrence is enough only where the step needs the result at once, as in `not (f k)`, which costs 2.7 times and not 8. Reading each step for that adds a rule to the proofs, so we leave it as a later improvement. We did not try it.

**Which real terms are slower.** Few, and by little. Checking all modules of the library again, one at a time and without elaborating them, takes 19.8 s in place of 18.2 s. Single modules take between half as long and 1.7 times as long. The largest loss that we found is 0.4 s on 0.6 s (`Numbers.CutsAdd`), and the largest gain is 0.5 s of 1.0 s (`Foundations.Circle`). The slow case is a proof by computation that takes a list or number apart one constructor at a time over many steps. The comparison then starts again from a term at each constructor. [Comparing delayed values](#alternatives) would remove those restarts.

**What is left** needs either an [explicit heap](#alternatives), which keeps every value until the end, or a kept value without the marking, which Lean does not offer.

## How to build it

1. **Wait for [issue 594](https://github.com/d2b4/feijoa/issues/594).** Its change to the evaluator for numbers touches the files next to this one.
2. **The evaluator and the three proofs,** beside the present one and not yet used.
3. **The switch:** the comparison, the checker and the extractor call it. This pull request has the changed statements, and tests that keep the gain: allocation counts at `N`, `2N` and `4N` for the first two programs and for the search.

The trial is a starting point and no more. It replaces the evaluator with `implemented_by`, which Feijoa forbids because the replacement is not proved.

## What is open

- **The default step limit.** It bounds depth, and depth says little about cost once work is shared. A higher default would let `f 2000` check. We leave it, because it is a separate choice.
- **The other cases of [issue 636](https://github.com/d2b4/feijoa/issues/636):** definitions with universe parameters, and the evaluator for numbers. The second could evaluate in the same environments. [PR 626](https://github.com/d2b4/feijoa/pull/626) is changing it now, so that comes after.
- **Sharing in the comparison,** if programs that return long lists or trees turn out slow.
- **Sharing across composition and coercion.** A recursion that carries a pair along a path between types at each step still takes exponential time, as now: 4 s at 24 steps and over 20 s at 30, with both evaluators ([program](../research-log/2026-12-30-shared-evaluation.md)). [Issue 517](https://github.com/d2b4/feijoa/issues/517) may need it. This design does not address it.

**What would change the decision:** a rule whose read-back term differs from the one that substitution gives, or proofs for the full language that turn out several times longer than the guess above. The table of results would then be the next thing to try.
