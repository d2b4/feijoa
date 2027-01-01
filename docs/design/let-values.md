# When the Kernel Has to See the Value of a `let`

**Status:** proposal, 2026-12-31. [ADR-43](../decisions/adr-43-let-values.md) adopts it. Of the three steps [below](#what-to-build), half of the first is built, and [#680](https://github.com/d2b4/feijoa/issues/680) stays open until all three are.

**The question.** Core has no `let`. If a type depends on `x`, the elaborator turns `let x := e in body` into `body` with `e` written at each use of `x`. Where each `let` of a chain uses the one before it twice, core doubles with each `let`. How should the elaborator keep core small?

**The answer in short:** if copying `e` would add more than a fixed number of nodes, the elaborator gives `e` a name. It adds a definition `f.x` in front of `f`, whose parameters are the variables in scope, and writes `f.x` applied to them at each use. The kernel already unfolds definitions, so its rules and its proofs stay as they are. Each `let` then adds at most a fixed number of nodes, which is the form of bound that [ADR-41](../decisions/adr-41-checker-cost.md) asks of a step that builds a term.

## The problem

[`chain.py`](../experiments/let-values/chain.py) writes the chain of the issue. Time and memory of `feijoa check` on 2027-01-01, with the repair of #721 on top of `7e4701c`, the middle one of three runs:

| Values in the chain | Written as | Time | Memory |
| ---: | --- | ---: | ---: |
| 14 | `let` | 0.7 s | 100 MB |
| 16 | `let` | 3.3 s | 327 MB |
| 18 | `let` | 15 s | 1,175 MB |
| 18 | definitions | 0.01 s | 18 MB |
| 200 | definitions | 0.01 s | 17 MB |
| 2,000 | definitions | 0.15 s | 34 MB |

At `60b7086`, where this proposal was first measured, the `let`s took 0.20 s, 0.80 s and 3.4 s. The matcher of pull request [#689](https://github.com/d2b4/feijoa/pull/689) made this chain slower ([#754](https://github.com/d2b4/feijoa/issues/754)).

The rows with definitions are what this proposal would generate, written by hand. In them the kernel also has to unfold the last value once. A chain of `let`s in which it has to do that takes the same time as the first three rows.

**In the library** the elaborator substitutes 1,854 `let`s, 1,252 of them with two or more uses. The copies add 960,000 nodes, counted with every shared part written out, before substitutions further out copy them again.

| Nodes that the copies of one `let` add | `let`s | Declarations | Nodes added |
| --- | ---: | ---: | ---: |
| more than 100 | 563 | 248 | 933,000 |
| more than 1,000 | 118 | 49 | 794,000 |
| more than 10,000 | 20 | 13 | 480,000 |

**These copies cost the library little time today,** because they share their memory and object files write a repeated part once. In `Hierarchy.ConstructiveOrderedField` we named the largest value of `lt_meet` by hand. The body of its outermost `let` fell from 61,918 nodes to 5,032, and checking the file with its imports took 1.3 to 1.5 s before and after. So the reason to act is the chain, which any author or tactic can write, and the missing theorem: today no polynomial bounds the core of a declaration in the size of its source.

## The design

1. **The elaborator decides at the end of a declaration,** when no metavariable is left. Of the 118 `let`s above that add more than 1,000 nodes, 87 still have one when their own body is done, and a definition cannot have one. Until then a `let` stays in the elaborated term as a marked β-redex.
2. **It goes from the outermost `let` inwards:** first the value of a `let`, then the `let`, then its body. So a value that is copied or named holds no undecided `let`, and mentions none that was copied or named. For each `let` it takes the first of these that applies:
   - **Share,** as now, if no type depends on `x`: the redex stays, and the extracted program computes `e` once.
   - **Copy,** as now, if the copies add at most `C` nodes. `C` is a constant in the code, and 1,000 is a first guess. Most `let`s stay as they are.
   - **Name.** Let `Γ` be the variables that `e` and its type mention, and the variables that their types mention. The new definition is `f.x := fun Γ => e`, with the universe parameters of `f`, and each use becomes `f.x` applied to `Γ`.
3. **A `let` under a path variable is copied,** whatever its size, because a definition cannot take a dimension as a parameter. In the library that is 1 of the 1,252 `let`s with two or more uses, and its copies add 92 nodes.
4. **Users do not see the definition.** Its name cannot be written in a source file. Goals and errors print `x`. The count of checked declarations and the list of assumptions leave it out, and it is part of the interface of a module only if the body of `f` is.
5. **The matcher checks it.** For a named `let` it compares the value in the source with the body of `f.x` once, and accepts at a use of `x` only `f.x` applied to the same variables. Its theorem says, as now, that the core of `f` is a translation of the source of `f`.
6. **The theorem.** In a declaration without tactics and without a `let` under a path variable, the core that this pass returns has at most `n * (2 * g + 1) + C * k` nodes, together with the new definitions. Here `n` is the size before the pass, `g` the greatest number of variables in scope, and `k` the number of `let`s. The parameter types of the new definitions need a term of their own, which the proof has to find.

**What it does not promise.** The extracted program computes a named value once for each use, as it does with copies. A chain of `let`s under a path variable still doubles. And a small core does not make every comparison fast: [#677](https://github.com/d2b4/feijoa/issues/677) is about the comparison of unfolded definitions.

## What others do

| System | A `let` in the kernel | When a value needs a name |
| --- | --- | --- |
| [Lean 4](../bibliography.md#lean-4-auxiliary-definitions) | A term former. The kernel puts the variable into the context with its value, and unfolds it on demand | `Closure.lean` makes an auxiliary definition of an open term. It takes the free variables as parameters, and keeps a `let` inside for those whose value the types need. `AbstractNestedProofs.lean` does so for each proof inside a definition |
| [Rocq](../bibliography.md#rocq-typing-of-a-let) | A term former, `LetIn`, with a value in the context | Not needed for a `let` |
| [Agda](../bibliography.md#agda-let-and-where) | None. A `let` is substituted, and the manual warns that it "cannot be used to introduce sharing" | The author writes `where`, whose definitions belong to the module and not to the term |

So Feijoa works like Agda today. We adopt the auxiliary definitions of Lean and `where`, and let the elaborator decide on them, because the author cannot see how large core gets. Lean expands every `let` before it abstracts a proof, because a separate check of which values are needed was a bottleneck in a benchmark, as the file says. Our order from the outside in has the same effect without the growth, because a large value has a name by then.

## Alternatives

| Alternative | Why not |
| --- | --- |
| **Do nothing.** An author can write the definitions by hand | The file is correct, and nothing tells the author why it is slow. ADR-41 asks for a polynomial bound |
| **A `let` in core, with values in the context,** as in Lean and Rocq | It gives the same bound, also under path variables, and is the most common answer. In Feijoa each judgment, the model, the kernel, their proofs, the matcher and the extractor would have to know a context with values. 73 files with 86,600 lines name `idRec`, one built-in eliminator, which shows how many places a term former reaches. A new form of context reaches more. The library would gain it for one `let` of 1,252 |
| **Keep the redex, with a rule that types it by its substituted body** | The rule is easy to justify in the model. But the kernel would have to substitute to check it, and a chain would double there, unless its context has values after all |
| **Always share, and never copy** | Tried: with every such `let` shared, the kernel refuses 108 of the 235 modules, because it does not see values that it needs. In the 127 others checking takes the same time, 4.7 and 4.8 s, and the object files of the core of all modules are 2% larger |
| **Share if the elaborator never looked at the value** | Lean has such tracking. It would mend the chain of the issue, and not one in which one comparison needs the value. Our elaborator leaves some comparisons to the kernel, and does not hear if the kernel refuses, so a mistake in the tracking would refuse a correct file |
| **Numbers for shared parts of core,** so that a copy costs one node | Object files do this on disk. In memory each function that walks a term would need a table to profit, and a bound of its own |
| **Refuse a declaration that grows too large** | It turns a slow success into a refusal of a correct file |

## The costs

- Core is no longer one definition for each one of the source. The object files, the interfaces and the commands that list declarations have to know which ones the elaborator added.
- The matcher gets a case, and its theorems a premise about the added definitions. The [specification](specification.md) promises for the matcher that "the proposed core has the same declarations as the source, in the same order". The second step changes that row, and with it a promise to users, so its pull request has to show the change under the rules for the specification.
- An edit that moves a `let` across the limit `C` changes the form of core, and with it the text of goals that print it.
- The elaborator keeps `let`s in its terms longer. That could change what the unifier sees. For the `let`s with an open metavariable it changed nothing in the library and the examples.

## What to build

1. The decision at the end of the declaration, with today's rule. The check is that the core of the library stays the same. **Half built** (2026-12-31, [#721](https://github.com/d2b4/feijoa/issues/721)): a `let` whose body still has a metavariable stays as a marked redex, and is copied at the end (`openLet` and `ETm.closeLets`; [elaborator](elaborator.md#62-local-let-bindings-without-changing-core-syntax)). The core of the library is the same, byte for byte. A `let` around a kept one is decided on its body without the kept one, as it was before (`finishLetIn_shares_closed`): the first version asked about the body with it, and refused a correct program whose outer variable reached a type only through the inner one. [`random_lets.py`](../experiments/let-values/random_lets.py) compares two builds on such programs. What is left is to choose there, and to hold back the other `let`s too.
2. Names, the limit `C` and the case in the matcher, with the chains of `chain.py` as a test of growth. `C` is chosen by trying values on the library.
3. The theorem on the size.

The rest waits for the repair of [#681](https://github.com/d2b4/feijoa/issues/681) (the elaborator), which changes the same functions.

## What is open, and what would change this

- **The rest of the first step.** If the core of the library changes when the elaborator decides later about every `let`, and the changes cannot be explained, a `let` in core looks better than it does here.
- **Path variables.** If declarations turn up whose `let`s under a path variable grow, definitions cannot help, and a `let` in core can.
- **Programs.** If a program needs a named value many times, the extractor should compute it once. A `let` in core would give that, and so would a pass in the extractor that finds equal calls.

## How we measured

The numbers for the library come from a program that prints, at each substitution, the number of uses, the size of the value and of the body, and the number of path variables in scope, for all of `lib/` at `60b7086` with the changes for #603, #620, #629 and #660, which do not touch the choice. "Always share" is the same program without the test that looks for dependent uses, run on each of the 235 modules with the interfaces of the normal build. We did not keep the two programs. For `lt_meet` we moved the value `xy` into a theorem in front of it.
