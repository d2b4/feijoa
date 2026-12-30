# Extracted Programs Should Compute a Recursive Result Only Where They Use It

**Status:** proposal, 2026-12-30. [ADR-35](../decisions/adr-35-recursion-on-demand.md) adopts it. Nothing in Feijoa has changed yet. A [trial](https://github.com/d2b4/danblick/blob/43ae60114bf7d5e54fa3c86dd0d71bf70a4c44a9/y2026/m12/d27/feijoa_foundations/extraction/on-demand-trial/README.md) outside this repository has the code, the proof and the measurements.

**The recommendation.** Add one pass, `optDemand`, to the extractor after `optCase` and `optNat`. It makes a recursion ask for its recursive result inside the branches that use it, instead of computing the result first. It is proved to keep the value of every program, so the extraction theorems keep their statements.

## The problem

A recursion in Feijoa is a fold, and the extractor runs a fold from the end back to the start. So the recursive result is ready before the step looks at anything. A step that uses the result in only some branches pays for it in all of them:

- **A merge of two sorted lists,** as textbooks write it, recurses in two branches of a comparison and takes one. The extracted program computes both. It takes over 5 s for two lists of 2,000.
- **Inserting into a sorted list, and looking up a key,** go on to the end of the list after they have finished.
- **A recursion on a list whose result is a function** visits the whole list at each call ([#592](https://github.com/d2b4/feijoa/issues/592)). Authors who know of the first problem repair a merge with a dummy argument. Then it is quadratic for this reason.

By our [yardstick for speed](quality-goals.md) these are defects. The [library of programming constructs](../vision.md) would meet them early, since operations on data structures are such recursions. Three parts of the extractor already repair special cases, each added after a slowdown was found: `optCase` for a result that is never used, and the closed forms and `natFoldFun` for [folds over `Nat`](extraction.md#folds-over-nat-568).

## The design

`optDemand` goes through the program from the inside out and does three things.

1. **A fold whose step can finish without the recursive result, in at least one branch, becomes a function of a dummy argument that runs from the start.** Each branch that needs the result calls for it once and names it. A branch that does not need it makes no call. Folds over numbers use the present `natFoldFun`. Folds over lists need its counterpart, a new construct `listFoldFun`.
2. **A fold over a list whose value is a function, and whose step is written as a `fun`, becomes `listFoldFun`,** as `optNat` already does for numbers.
3. **A `let` moves into the one branch that uses it,** if exactly one place asks for the value and some branch does without it. The same holds for the argument of a function that is written out. So `orb a b` computes `b` only when `a` is false, and a merge that picks its result through a helper function is repaired too.

**What it never does.** It never copies code, because a value moves only to a single place, and a recursive result is a call. It never moves a value into a `fun` or into the step of a fold, which may run many times.

**Which folds stay loops.** If every branch needs the result, the fold is unchanged. It then uses no stack and is the better program.

**What it promises.** The value of every expression stays the same in every environment (`eval_optDemand`). It does not promise speed or stack use, because no theorem of Feijoa speaks of either.

**What it leaves as it is:**

- A `let` that several places ask for, while another branch does without it, is still computed first. Moving it would copy code.
- A fold over a list whose value is a function but whose step is not written as a `fun` runs from the end, unless a branch skips the result. Such a step may compute something once for all calls.
- A value named with `let` that the extractor computes again at each use, such as a pair, or a list built before a loop and used inside it ([#593](https://github.com/d2b4/feijoa/issues/593)). The copies are made before `CoreIR`. That issue's example took 0.25 s with and without the pass.
- Slow algorithms, such as division by counting ([#586](https://github.com/d2b4/feijoa/issues/586)).

## What the trial shows

The trial patched `main` at `1322fb8`. Times are native, the fastest of three, on one 4-core machine. All answers that finished agree.

| Program | Size | Before | With the pass |
| --- | --- | ---: | ---: |
| Merge, textbook version, and two other ways of writing it | 2,000 each | over 5 s | 0.007 to 0.008 s |
| Merge with a dummy argument (#592) | 2,000 each | 0.099 s | 0.007 s |
| Insertion sort of a sorted list | 4,000 | 0.384 s | 0.009 s |
| 4,000 questions whether an item is in a list, answered near the front | 4,000 | 0.733 s | 0.006 s |
| The same | 16,000 | 2.970 s | 0.010 s |
| Counting down to a stop that comes last | 10 million | 0.136 s, 12 MB | 0.327 s, 466 MB |
| The same | 30 million | 0.392 s | stack overflow |

- **It can be proved.** Lean accepts `eval_optDemand` with `propext` and `Quot.sound` only, and `extract_sound` with its statement and axioms unchanged. `extraction_test` and `extraction_library_test` pass. The other tests were not run.
- **It is common.** Of 30 definitions in Danblick's [first certified programs](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/programs/first-drafts.md) that had an eager fold left after extraction, 19 lose at least one. In `examples/` it is 2 of 26. A few more did not finish in ten seconds. `lib/` was not counted.
- **The first version was not enough.** A fresh agent wrote programs to break it, and found a merge that stayed exponential and loops that became recursions for nothing. Point 3 above, and the rule on which folds stay loops, come from that.

## The costs

- **Stack.** The present loop needs none. A recursion that does work after its call now needs some for each step. Native programs overflowed between ten and thirty million steps. `feijoa extract --run` overflowed between one and three million. A plain search, which does no work after its call, still finished there at three million, with ten times the memory, and overflowed at ten million. #568 accepted the same cost for some folds over numbers.
- **Time and memory where little is saved.** If only the last step can do without the result, the pass saves one call and slows all the others. The count in the table took 2.4 times as long and forty times the memory.
- **Code.** About 480 lines, half of them proof. Each new construct of `CoreIR` will need a case in the pass, and `listFoldFun` needs one in every pass there is.
- **The emitted text.** Lean refused some programs of the trial until the printer put the condition of an `if` under `id`. No proof covers that, so the tests have to compile such programs.
- **Proved costs.** [#596](https://github.com/d2b4/feijoa/pull/596) proposes to prove bounds on the steps of the extracted program. The pass changes those steps, so it should come before such bounds are collected.

**Why the exchange is right.** The present loop fails at about twenty items when it goes wrong. Recursion on demand fails at millions, and a larger stack for `--run` would move that limit.

## What other systems do

We compare them on one thing: when is a recursive result computed, if the step uses it in only some branches?

| System | When it is computed | How, and what we take from it |
| --- | --- | --- |
| [Lean](../bibliography.md#lean-recursive-definitions) | Where the author wrote the call | It compiles the recursive definition and not the recursor, which it makes only for the kernel. Not open to us: Feijoa's theorem starts from the checked core term, which has only folds |
| Rocq | Where the author wrote the call. A definition by `nat_rect` or `list_rect`, extracted to OCaml, should compute it before the step, as Feijoa does. Both are our inference from the language, not tested | Recursion and case analysis are separate constructs in its core. The same reason rules it out |
| [Epigram](../bibliography.md#brady-2005) | When it is used | Its programs also reach the compiler as eliminators. The target is lazy. We adapt the idea and keep a strict target |
| [AnTT](../bibliography.md#antt-evaluator) | When it is used | A cubical prover whose core has eliminators and no other recursion, so the closest to ours. Its evaluator puts each recursive result off until something asks. That is trusted code. Our pass does the same before the program is printed, with a proof |
| [Mathlib](../bibliography.md#mathlib-compile_inductive) | Not checked. Its documentation says only that base cases are computed first | It compiles recursors directly, to work around Lean's refusal. It is a separate command, and its generated code is trusted. We take nothing from it |

**The theory says that a loop alone is not enough.** Colson showed in 1991 that no primitive recursive algorithm finds the smaller of two numbers in a number of steps close to that number, and with Fredholm in 1998 that Gödel's System T, evaluated call by value, cannot either. `CoreIR` without `natFoldFun` is close to that language. We read this in [Crolard and others](../bibliography.md#crolard-et-al-2005) and could not get the originals. [Downen and Ariola](../bibliography.md#downen-and-ariola-2021) explain what helps: a recursion that starts at the top and can stop.

**Moving a `let` into a branch is an old idea.** [Peyton Jones, Partain and Santos](../bibliography.md#peyton-jones-partain-and-santos-1996) call it floating inwards. They also never move a binding into a function. [PureCake](../bibliography.md#kanabar-et-al-2023) had to treat programs that may not end. Every `CoreIR` program ends, so our proof needs no such care. Lean's own compiler has such a pass, [`floatLetIn`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Compiler/LCNF/FloatLetIn.lean), but a loop hides the recursive call from it.

We found no published account of this pass for eliminators and a strict target. The search was brief.

## Alternatives

| Alternative | Why not |
| --- | --- |
| Do nothing, and tell authors to add a dummy argument | Each author has to know. An agent that does not ships an exponential program, and the merge with a dummy argument is still quadratic |
| Change only the runtime: write the loop as a plain recursion, and let Lean's compiler move the call into its branch | A few lines and a short proof. When a reviewer tried it, it repaired the textbook merge (0.070 s) and not the one that names its result first. That program was not kept, so repeat the test before relying on it. Speed would rest on what Lean's compiler happens to do, and every fold would lose its loop. Take this if the pass proves too costly to keep |
| Delay every recursive result, with Lean's `Thunk` or as AnTT does | It covers more cases, such as a value that several branches use. A simple version pays for a delayed value at each step of every fold, and AnTT avoids part of that by more analysis. Not measured here |
| Keep the loop and let it stop early | It suits a search. It does not help a merge, which chooses between two recursions |
| Extend `optNat` to lists only, which is all that #592 asks for | It repairs the merge with the dummy argument. The textbook merge stays exponential |

## What to build, in order

1. The pass and its proof, from the trial's patch.
2. Tests in `tests/extraction.sh` that compile and run the four merges at 2,000 items, an insertion that stops early, and a deep recursion at a size that must not overflow.
3. In [extraction.md](extraction.md), the new construct and the pass, and in this page the final measurements. Then close #592.

## What is open

- **Do real programs need their result at nearly every step, for millions of steps?** We know of none. One that people use and that overflows would change this decision. The first thing to try then is a larger stack, and next a rule that keeps such folds as loops.
- **How does the pass act on `lib/`?** Untested beyond the extraction tests.
- **Does it slow extraction down for a large program?** Not measured.
