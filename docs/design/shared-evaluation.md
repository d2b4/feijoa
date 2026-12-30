# Computing Each Value Once in the Checker

**Status:** proposal, 2026-12-30, for [issue 623](https://github.com/d2b4/feijoa/issues/623). [ADR-36](../decisions/adr-36-shared-evaluation.md) adopts it. Nothing is built yet. A trial and a proof on a small model support it ([log](../research-log/2026-12-30-shared-evaluation.md)).

**The recommendation.** The kernel's evaluator should run a term in an environment, keep each value that it computes in a table, and turn the result back into a term. It gives the same answers as the evaluator we have, so every promise of the checker and the extractor stays as it is. Rocq's kernel and Agda work in this way. It needs no more steps than today, so the step limit bounds the depth as it does now.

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
| A chain of definitions, each using the one before twice | 22 | 3.4 s | 0.00 s |
| | 200 | over 30 s | 0.00 s |
| `finite_enumeration_repeats`, the library's search for a repeated value | 15 | 2.1 s, 1.3 GB | 0.0 s, 46 MB |
| | 17 | 5.9 s, 5.4 GB | 0.0 s, 46 MB |
| | 40 | not run | 0.5 s, 214 MB |
| | 60 | not run | 2.9 s, 844 MB |

Processor time of one run each on a 4-core cloud worker. For the search, the 1.7 s to 1.8 s that its imports take are subtracted, and that figure varies by about 0.3 s. It ran at the default step limit. The first two programs ran with `--fuel 200000`. Lean's kernel checks `f 1000` in about 0.2 s beyond starting up, and `f 4000` in 2.4 s ([file](../experiments/shared-evaluation/LeanKernel.lean)).

This serves anyone who states what a program returns and lets the checker compute it, which is how the library tests its programs. It also serves the extractor, which calls the same evaluator ([ADR-30](../decisions/adr-30-one-evaluator.md)). The defect has been known as [`D10`](kernel.md#implemented-f1f2-strategy) since 2026-11-26. [ADR-21](../decisions.md#adr-21-verified-zero-closure-substitution-and-direct-conversion-dispatch-d17) declined an evaluator of this kind then because of the proofs it needs, and named this kind of growth as the reason to reconsider.

## The design

**Values.** An *environment* gives each variable an argument. An argument is the number of a *cell* in a table, which the evaluator takes and returns at each step. A cell holds a term in its environment. When the value is first needed, the evaluator computes it and writes it into the cell, and later uses read it there. A *value* is a constructor with arguments, a definition left folded, or a term in an environment, applied to arguments.

**Folded and unfolded definitions.** The comparison of terms first looks at values with definitions folded, and unfolds them only if it must. A cell keeps the folded value, and unfolding starts from it. This is *glued evaluation* ([terminology](../terminology.md#glued-evaluation)) in the form that Feijoa needs. In [smalltt](../bibliography.md#smalltt), the folded form serves to keep the output of the elaborator small. The first version of the trial computed the two forms separately, and two programs went from linear to quadratic time.

**One value for each definition.** The table also keeps the value of each definition that was unfolded, one for each choice of universe levels, as in Rocq. Without this, a chain of definitions that each use the one before twice still doubles in time ([issue 636](https://github.com/d2b4/feijoa/issues/636)).

**Dropping cells.** Without more, the table would keep a cell for each step until the evaluation ends, and a loop of a few seconds would need gigabytes. So the evaluator drops cells when it has evaluated a part: the condition of a `match`, a cell or a definition. The rest of the evaluation refers only to cells from before and to the result. If the result has no arguments, such as `true` or a number, all cells made on the way can go. If it has arguments, a *collection* follows them, moves the cells that are still needed to the front, and drops the others. It runs only when at least half of those cells are new since the last one, so that it costs a fixed share of the steps that made them. When a cell from before gets a value that refers to a new cell, the cells made so far stay until a larger part ends. The systems [below](#what-others-do) need none of this, because the memory manager of their own language sees which values are in use. Lean's does not see it through the numbers of cells.

**What runs in the environment:** functions, pairs, paths applied to a point, and the recursors of `Bool`, `Nat`, sums and lists. The eliminators of truncations, quotients and pushouts run there on a point constructor. A recursor gives its step a cell for the recursive result. A constructor keeps its arguments as cells, so that two uses of a pair share the parts.

**What does not.** All other rules, such as composition, coercion and `Glue`, take the term that the environment stands for, and work as they do now. Work is not shared across them. The [cctt notes](../bibliography.md#cctt) explain why this is hard: these rules substitute for interval variables inside values, and a plain substitution copies all that was shared.

**The result** is a term, the same one that substitution gives. The comparison of terms, the type checker and the extractor therefore do not change.

**The step limit** bounds the depth of the evaluation, as now. A cell is evaluated with the fuel that is left where it is first used, just as substitution would evaluate the term there. A cell that has its value costs no fuel. So whatever checks today needs no more `--fuel`, and a program that goes too deep ends with `OUT_OF_FUEL`. This is [proved](#why-the-proofs-carry-over) for the small model, and holds in all our tests.

The first three versions of the trial used Lean's `Thunk` in place of the table, and lost this. A `Thunk` fixes its fuel when it is made, so one can force another at full fuel, and so on. This program then overflows the stack at the default limit, with 24 for `n`:

```text
def neg (b : Bool) : Bool := match b with | true => false | false => true end
def h (n : Nat) : Bool -> Bool :=
  match n with | zero => fun x => neg x | succ k => fun x => h k (h k x) end
theorem t : Path Bool (h 24 true) true := <i> true
```

Now and with the table, it runs out of fuel in 0.00 s. The review of this proposal found the problem with a chain of 5,000 definitions, which the table also ends with `OUT_OF_FUEL`.

**What it does not promise:**

- **The evaluator for numbers** ([numerals](numerals.md)) stays as it is. A comparison of numbers with a literal on one side runs it first, and it copies the value of a `let` or a definition to each use. 20 `let`s over numbers, each used twice, take 3.5 s and 182 MB now, and no less with the trial. The same `let`s looked at through a truth value take 1.5 s now and 0.00 s with the trial. Issue 636 holds this case too.
- **As little memory as now.** Values that a later step may use stay, and today's evaluator keeps none ([costs](#costs)).
- **Diagnostics at a raised step limit.** With `--fuel` in the millions, a deep recursion overflows the stack today ([issue 640](https://github.com/d2b4/feijoa/issues/640)), and it still will, somewhat earlier ([costs](#costs)).
- **Sharing between two results of the evaluator.** The comparison of terms reads a value back at each constructor and evaluates its parts afresh, so comparing two long lists shares nothing between their elements.
- **A bound on the work.** A recursion that calls itself on two different arguments still takes exponential time, as it does in any evaluator.

## Why the proofs carry over

The claim that everything rests on is that both evaluators give the same term:

> What the old evaluator answers with some amount of fuel, the new one answers with the same amount. What the new one answers, the old one answers with some amount. With more fuel, the new evaluator gives the same answer.

[`Model.lean`](../experiments/shared-evaluation/Model.lean) proves this for a small language with functions, pairs, numbers with recursion, and definitions that can stay folded. The evaluator there has the table of this design, with the values of definitions in it, and may drop cells. The file has about 1,150 lines and uses only the axioms that the kernel allows, `propext` and `Quot.sound`. The proof has three parts:

1. **What the new evaluator answers, the old one answers.** The invariant is about the table: each cell stands for a term, and if it has a value, the old evaluator finds that value for the term. A step may add cells and values, and never changes which term a cell stands for.
2. **What the old one answers, the new one answers with the same fuel.** This goes by induction on the fuel, and uses the first part.
3. **More fuel changes no answer.**

**Dropping cells does not change this.** The model leaves open how cells are dropped. After each evaluation of a part, a function may change the table and the result. The three facts hold for every such function that is *fair*: if the result was right before, it is right after. `fair_of_moved` proves that a function is fair if it keeps what the result, the kept cells and the definitions refer to, leaves the cells from before in place, and moves the others in any way. What remains for the code is to prove this for its own collection.

**Why through the old evaluator.** [McTT](../bibliography.md#mctt) proves an evaluator with environments and readback directly against the typing rules, with a model of semantic values, in about 12,000 lines of Rocq for all of its theory. For Feijoa such a proof would need a semantic model of every rule, the cubical ones included. Feijoa already has its evaluator proved against its rules. Agreement with that one compares two programs, needs no typing, and leaves the proofs that exist as they are. The price is that the old evaluator stays in the code.

From these three facts, the kernel's theorems follow for the new evaluator. Soundness needs only the first part, and completeness needs the second. The old evaluator stays in the code as the description that the proofs speak of, and is no longer run.

**Statements will change.** `BidirDecl` and `BidirSig`, which the completeness theorems are about, are defined with the evaluator. Their meaning stays the same, and the pull request with the code has to prove that, in both directions, as [PR 552](https://github.com/d2b4/feijoa/pull/552) did for its change.

**Not proved yet:** the same for Feijoa's full language, or for the trial. The model has none of the cubical rules. They work on terms, so each should need one step in each part: evaluate, read back, apply the old rule. The model also stores with each cell the term that it stands for, and the trial computes that term when it is needed. That the trial's collection is fair is not proved. These are expectations and not results.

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

So the fast checkers either evaluate in an environment or remember results. Of the two verified ones, MetaRocq does neither, and McTT evaluates in an environment, which shows that such an evaluator can be verified. McTT computes arguments at once, which we [decline](#alternatives), so its proofs do not cover arguments that wait. Our design is Rocq's and Agda's, with two differences. We read the result back as a term at once, because Feijoa's other parts and proofs are about terms. And where they overwrite a delayed term in memory, we pass a table along, which Lean's logic can speak of. Lean updates an array in place when nothing else refers to it, so writing to a cell does not copy the table.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Do nothing** | Honest programs are stopped. A search over 17 values needs 5.4 GB. |
| **A table of results, as in Lean** | It would keep the evaluator's rules and make the proofs easier: each entry is a fact about the old evaluator. But it needs a fast way to recognize a term. Lean's terms carry their hash and are compared by address first. Feijoa's carry no hash, and without one, reading a term with shared parts takes time in proportion to its size written out, which is exponential when an accumulator is used twice. Adding the hash changes the syntax that all rules and the model use, and comparing addresses is `unsafe` in Lean. The table would also have to pass through every function of the kernel. We did not try it. |
| **Lean's `Thunk` in place of the table** | The code and its proofs need no table, and a value goes when nothing refers to it. But fuel would no longer bound the [depth](#the-design). A limit on how many definitions may be under way inside one another would not repair this, because the program with `h` has only one. A bound that a `Thunk` knows when it is made has to allow for arguments inside arguments. The ones that we found, on paper, refuse programs that check today. `Thunk` is also slower: it marks its result, and all that the result holds, for use by several threads. Appending to a list then took 8 times as long as now, and 5 times with the table. |
| **Keep every cell until the evaluation ends** | It is simpler, and the fourth version of the trial did it. Memory then grows with the number of steps, by about 270 MB for each second. |
| **Drop cells only after results without arguments** | It needs no moving, so the numbers of cells stay and the proof is shorter. It is enough for the loop over truth values, and does nothing for the one over sums: 3.7 GB. Decisions in the library are sums. |
| **Evaluate a definition at each use** | It is simpler, and the second version of the trial did it. A chain of 22 definitions, each used twice, takes 5.5 s then, more than now. |
| **Keep the values of definitions for the whole check,** and not for one evaluation | It would share more, and pay for each definition once. But the table would have to pass through every function of the kernel, and a value made under one set of face conditions would be used under another. Where the conditions contradict each other, the old evaluator can give a different term, so the claim that both agree would need an exception. We did not try it. |
| **Compute the recursive result before the step uses it** | It evaluates results that nobody uses, so a search could no longer stop early. It computes only the outermost constructor, so the program with pairs would still double. It does nothing for functions that use an argument twice. |
| **Evaluate arguments at once everywhere,** as McTT does, and smalltt for most | The first objection applies here too. Some terms that check today could run out of fuel. |
| **A separate evaluator for closed data,** like the one for [numbers](numerals.md) | It handles only the types it was written for, and needs its own proofs. The search uses functions, pairs, sums and truncations together. |
| **A fast evaluator without a proof,** with the present one for the final verdict | The final verdict would be as slow as now. |
| **Compare values in the environment, not terms** | This would share work across the whole comparison. It changes the comparison and its proofs, about 6,000 lines, on top of the evaluator. It can come later, and this design does not get in its way. |

## Costs

- **Proofs.** The evaluator and its proofs of soundness and monotonicity are about 4,500 lines. The old ones stay, and the new evaluator and its three proofs come on top. The model suggests one to three thousand lines more. That is a guess.
- **Two evaluators in the code.** A new type former needs a rule in the old evaluator, and a line in the new one if it should share.
- **Programs that share nothing get slower,** by up to 5 times in our tests ([below](#where-sharing-costs-time)).
- **The library takes about the same time.** Its 169 modules, from source and side by side, took 90 s with the trial and 85 s without, and in a second run 82 s and 86 s. The output is the same.
- **Memory follows what is in use, not the number of steps.** A loop that checks a property of every number below 4,000 takes 22 MB, and 19 MB today. The same loop with sums in place of truth values takes 36 MB. Without dropping cells, both took over 3.6 GB. A recursion 100,000 deep takes 197 MB in place of 124 MB. The search among 60 values takes 844 MB: its largest evaluation ends with 2.6 million cells, and a collection had found 2.2 million of them in use.
- **More proofs for the collection.** `fair_of_moved` took 100 lines in the model. The collection of the trial has about 150 lines of code, and its proof comes on top.
- **The stack at a raised step limit.** Each step takes more of it. With `--fuel` at 100 million, a recursion 600,000 deep checks and one 700,000 deep overflows the stack. Today 1,000,000 checks and 1,400,000 overflows. A fix of issue 640 has to use the new number.

## Where sharing costs time

| Program, nothing used twice | Now | Trial with `Thunk` | Trial |
| --- | ---: | ---: | ---: |
| Append 1,000 elements at the end of a list, one by one, and count them | 0.04 s | 0.34 s | 0.16 s |
| The same with 4,000 | 0.80 s | 6.5 s | 3.8 s |
| 100,000 steps, a truth value carried along | 0.10 s | 0.38 s | 0.12 s |
| 100,000 steps, the recursive result used once | 0.06 s | 0.16 s | 0.12 s |
| Two calls on different arguments, 17 deep | 0.28 s | 0.09 s | 0.09 s |
| A property of every number below 4,000 | 7.6 s | not run | 15.4 s |

Processor time, the best of three runs. The last row is one run. The version with `Thunk` was measured on an earlier occasion. The number of steps is the same in all columns. Appending and the last row are quadratic in all of them.

**Where the time goes.** To keep a result, a step has to make objects that a plain substitution does not make. By the checker's own count (`--stats`), a step of appending makes 26 objects, and 4 with the present evaluator. Dropping cells accounts for 10 of the 26. Before we added that, about half of the trial's instructions in this program made and freed objects.

**Sharing only what is used more than once** would help little here. In `cons h (app t ys)`, the recursive result is written once. But it goes into a list cell, and whoever takes that apart twice uses it twice. Leaving it unshared is the doubling again, in the program with pairs for example. One occurrence is enough only where the step needs the result at once, as in `not (f k)`, which costs 2 times and not 5. Reading each step for that adds a rule to the proofs, so we leave it as a later improvement. We did not try it.

**Which real terms are slower.** Few, and by little. Checking all modules of the library again, one at a time and without elaborating them, takes 21.1 s in place of 22.0 s. The largest loss that we found is 0.2 s on 1.3 s (`Numbers.CutsMinMax`), and the largest gain is 0.6 s of 0.9 s (`Foundations.Circle`). The slow case is a proof by computation that takes a list or number apart one constructor at a time over many steps. The comparison then starts again from a term at each constructor. [Comparing values in the environment](#alternatives) would remove those restarts.

## How to build it

1. **Wait for [issue 594](https://github.com/d2b4/feijoa/issues/594).** Its change to the evaluator for numbers touches the files next to this one.
2. **The evaluator and the three proofs,** beside the present one and not yet used.
3. **The switch:** the comparison, the checker and the extractor call it. This pull request has the changed statements, and tests that keep the gain: allocation counts at `N`, `2N` and `4N` for the first two programs and for the search.

The trial is a starting point and no more. It replaces the evaluator with `implemented_by`, which Feijoa forbids because the replacement is not proved.

## What is open

- **The default step limit.** It bounds depth, and depth says little about cost once work is shared. `f 1000` runs out of fuel at the default, now and with the trial, though it takes 0.00 s with a higher limit. We leave the default, because it is a separate choice.
- **The other case of [issue 636](https://github.com/d2b4/feijoa/issues/636),** the evaluator for numbers. It could evaluate in the same environments. [PR 626](https://github.com/d2b4/feijoa/pull/626) is changing it now, so that comes after.
- **Sharing in the comparison,** if programs that return long lists or trees turn out slow.
- **Sharing across composition and coercion.** A recursion that carries a pair along a path between types at each step still takes exponential time, as now: 3 s at 24 steps and 60 s at 30, with both evaluators ([program](../research-log/2026-12-30-shared-evaluation.md)). [Issue 517](https://github.com/d2b4/feijoa/issues/517) may need it. This design does not address it.

**What would change the decision:** a rule whose read-back term differs from the one that substitution gives, or proofs for the full language that turn out several times longer than the guess above. The table of results would then be the next thing to try.
