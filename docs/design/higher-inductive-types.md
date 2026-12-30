# How Feijoa Should Provide Higher Inductive Types

**Status:** proposal, 2026-12-30. Dan asked for it that day. Its recommendations were adopted the same day, in [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md), which says who decided. Built-in suspensions have been removed since. The rest of this page is as it was before the decision, except that the examples now use pushouts.

**The decision.** A higher inductive type is a type given by points and paths between them. Feijoa has five built in: the circle, suspensions, propositional truncations, set quotients and pushouts. Should it keep the built-in suspension, define suspensions from pushouts, or let authors declare such types?

**The recommendation:**

1. **Remove the built-in suspension** and define suspensions from pushouts in the library.
2. **Do not build a way to declare types now.** A small version adds no new types, only exact equations. A full version adds types that no planned work needs yet, and would be a much larger project.
3. **Before adding any further built-in type of points and paths, try the graph quotient,** one type that could replace both the circle and pushouts.

Only the first needs an answer now. It does not get in the way of the others. Together they suggest an answer to part of the [specification's first open question](specification.md#open-questions), which built-in types are essential: the mathematics in Quince uses suspensions, pushouts and the circle, and of these three only pushouts have to be built in.

## The problem

**Each built-in type is expensive.** Its rules appear in the syntax, the rules, the kernel, the model, the elaborator, the matcher and extraction, and in the proofs about each. The Lean lines added when each type came in, front end included ([counts and commits](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/programs/user-defined-types.md)):

| Type | Lines added |
| --- | ---: |
| Suspensions | 9,340 |
| Truncations | 7,527 |
| Pushouts | 16,424 |
| Quotients | 22,896 |

Each later change to the kernel pays again. Suspensions and pushouts also overlap, because a suspension is a pushout.

**Authors cannot add a type.** Other cubical systems let them. This proposal serves the libraries, which need these types, and whoever changes the kernel.

## Why being cubical is not enough

A cubical theory answers the mathematical questions: what a path constructor is, how a function computes on it, and how such a type supports composition and coercion. Feijoa's five types follow those answers. What it lacks is the general form of them.

**What a general mechanism could reuse:**

- `coeHit`, the one form for coercion that suspensions, truncations, quotients, pushouts and `Id` share, and `fhcom`, the one form for composites that stay as values
- the pattern of the rules, which is the same for these types: composition becomes `fhcom` after coercion, and an eliminator passes through `fhcom`
- the way each type is built in the model, as the smallest relation closed under its constructors, `fhcom` and evaluation

**What is missing:**

| Part | What it has today | What a declaration would need |
| --- | --- | --- |
| Signature | Definitions, theorems and axioms (`DeclKind`). There are no inductive declarations, not even for ordinary data. | A fourth kind, with the conditions under which a declaration is allowed |
| Rules | An eliminator written out for each type | Types of the branches computed from the declaration, with proofs that they respect each kind of substitution |
| Kernel | A case for each type, proved sound and complete | Code and proofs over lists of constructors, arguments and boundaries |
| Model | A relation and a set of closure proofs for each type | One relation for every allowed declaration. This is the hardest part, and for each type so far the model was the largest. |
| Elaborator and matcher | `match` for a fixed list of types, except quotients and pushouts | Syntax for declarations, `match` for any of them, and rules that tie both to the author's text |
| Extraction | A case for each type | A run-time form for any declared data |

Cubical Agda and redtt need the general form of the rules too, but we know of no proof that either checker is correct. In Feijoa the proofs are most of the work.

## What other systems do

We read the papers and the source files at the commits linked here.

| System | How these types are provided | Coercion along a meridian |
| --- | --- | --- |
| [Cubical Agda](../bibliography.md#cubical-agda) | Authors declare them. | [Corrected at the ends](https://github.com/agda/agda/blob/153f16c/src/full/Agda/TypeChecking/Rules/Data.hs#L1249) for every path constructor, so not exact |
| [redtt](../bibliography.md#redtt) | Authors declare them. | [Corrected](https://github.com/RedPRL/redtt/blob/ae76658/src/core/Val.ml#L496), in the same way |
| [cubicaltt](../bibliography.md#cubicaltt) | Authors declare them. | [Exact](https://github.com/mortberg/cubicaltt/blob/9baa6f2/Eval.hs#L473): the constructor stays, and only its arguments move |
| [Cavallo and Harper](../bibliography.md#cavallo-and-harper-2019) | A general scheme for Cartesian cubical type theory, Feijoa's family | Corrected (§6.3) |
| [Coquand, Huber and Mörtberg](../bibliography.md#coquand-huber-and-mörtberg-2018) | One type at a time. A general scheme is left to later work (§3.4). | Exact for suspensions, corrected for pushouts (§3.3) |
| [cooltt](../bibliography.md#cooltt) | The circle only, built in | |
| [Coq-HoTT](../bibliography.md#coq-hott), not cubical | For types without recursion, only the [graph quotient](https://github.com/HoTT/Coq-HoTT/blob/8716247/theories/Colimits/GraphQuotient.v): "We use graph quotients to build up all our other non-recursive HITs". The circle, pushouts and suspensions are defined from it. | |
| [Lean 2 HoTT](../bibliography.md#van-doorn-von-raumer-and-buchholtz-2017), not cubical | Two types: graph quotients and truncations. Pushouts, suspensions and the circle are defined. | |

Three things follow.

**There are two established answers.** Cubical systems mostly let authors declare types. The two libraries on other systems start from a few general types and define the rest. Feijoa does neither: it builds in several special types by hand. In the table only Coquand, Huber and Mörtberg have rules for suspensions beside pushouts, and theirs is a paper that works through examples.

**The exact equation that Feijoa would lose is not one that a declared type usually has.** The built-in suspension has its own form of coercion, `coeSusp`, which takes a meridian to a meridian exactly. (The general `coe` does not, not even on a pole. It leaves an `fhcom` around the result, for built-in suspensions and for pushouts.) The same type declared in Cubical Agda does not: Agda [refuses the proof by reflexivity](../research-log/2026-12-30-higher-inductive-types.md). Cavallo and Harper's rule has the same correction. Coquand, Huber and Mörtberg explain that a simpler rule works for types with simple endpoints (§3.4), so a scheme could keep the equation, at the price of a second rule.

**We found no machine-checked proof of a general scheme for a cubical theory.** We searched on 2026-12-28 ([record](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/programs/user-defined-types.md#newer-work)). Feijoa would have to be the first. The nearest evidence on cost is Loquat's scheme for ordinary inductive types, without paths or cubes: about 17,800 lines of Rocq so far, and not finished.

## How small could a general mechanism be?

What a declaration may contain decides the cost:

| Allowed | Covers | Compared with today |
| --- | --- | --- |
| **A. Points and paths,** with no argument from the type being declared | The circle, suspensions, pushouts, coequalizers | **No new types.** Pushouts already define all of these ([van Doorn](../bibliography.md#van-doorn-2018), Lemma 2.2.8). The gain is that functions compute exactly on more of the paths. |
| **B. Squares as well** | The torus and similar types | No new types either (van Doorn §3.2), but the constructions are long, and equations that would be exact become paths. |
| **C. Arguments from the type itself, no paths** | Trees, syntax and other data | New for programs. It is a [separate open question](../vision.md#open-questions). |
| **D. Arguments from the type itself, and paths of any dimension** | Truncations at any level, and everything above | New types in practice. This is Cavallo and Harper's scheme without indexes. |

So a mechanism that covers just suspensions and pushouts is version A, and Feijoa already has its types.

**Version A does not need declarations.** One built-in type is enough: the *graph quotient*, with a type `P` of points, a type `E` of edges, two maps `s` and `t` from `E` to `P`, a point for each `p : P`, and a path from `s e` to `t e` for each `e : E`. The circle has one point and one edge, a suspension two points and an edge for each element, and a pushout the points `A + B` with an edge for each element of `C`.

We tried this in Cubical Agda, where the graph quotient can be declared. For the circle, suspensions and pushouts defined this way, functions compute exactly on every point and every path, also into a type that varies. The other way round is worse: a graph quotient defined from Feijoa's pushouts computes exactly on points, and Feijoa refuses the equation on a path.

For the circle, the graph quotient loses nothing of this kind. In Agda a circle declared as its own type has one that the circle as a graph quotient lacks: coercion along a constant line leaves `loop` alone exactly. Feijoa's built-in circle does not have that equation ([test](../research-log/2026-12-30-higher-inductive-types.md)), because a composite in it along a constant line stays an `fhcom` ([rule sheet](rule-sheet.md)).

## The options

| | Option | For | Against |
| --- | --- | --- | --- |
| 1 | **Keep everything** | No work. `coeSusp` stays exact and fast on a meridian. | At least 3,000 lines, and a case in every later change, for a type that `lib/` does not use and will not: its README [prescribes suspensions as pushouts](../../lib/README.md#layout-and-names), as in Quince. |
| 2 | **Remove the suspension, use pushouts** (recommended) | Removes those lines. The recursor stays exact. It is what the libraries above and Quince do. | See the costs below. |
| 3 | **One graph quotient for the circle, suspensions and pushouts** | One type in place of three. New types such as coequalizers get exact equations. Two libraries work this way. | It must be built and proved before anything can go. Its path constructor is as hard as the pushout's, so we expect a cost like the pushout's, against at least 10,800 lines freed. |
| 4 | **Declarations without recursion** (A, or A and B) | Authors write constructors by name. | All the machinery for declarations, for types that Feijoa can already define. |
| 5 | **Declarations with recursion and paths** (D) | The usual cubical answer. It could replace the circle, suspensions, truncations and pushouts, and set quotients too if it allows squares. | The largest change to the rules, the kernel and the model since they were written, with no checked proof to follow. We have no reliable estimate. |

The figures for freed lines are [measured estimates](how-it-works.md#what-could-go), and the one cut tried so far freed less than its estimate.

**Why option 2 before option 3.** Removing the suspension is work that option 3 would need anyway, and it pays back by itself. Library files would then import one definition of the suspension, and only that definition would change if a graph quotient came later.

**Why not option 5 now.** It pays if authors need types that Feijoa cannot express, or if many more would have to be built in. Quince shows what the library will ask for. By a text search at `2646818`, 32 of its 3,566 files import its suspension, which is a pushout, 24 import pushouts directly, 8 the circle, 7 coequalizers, and one the torus. All of these can be defined from what Feijoa has. About 17 files use truncations at levels above sets, or at every level, and Feijoa has no built-in type for those. Rijke built them from pushouts, as Cavallo and Harper report, but they call such definitions "unwieldy for computational purposes" (§9). That is the likeliest reason to come back to option 5.

In Quince every equation for a function on such a path holds only up to a path, because Rocq has no exact one. So its proofs do not rely on the equations that options 1 and 3 would add.

## What option 2 would do

**The definition**, which the library already prescribes:

```text
def Sus.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)
```

The poles are `inlP tt` and `inrP tt`, and the meridian of `a` is `glueP a i`.

**What stays exact,** checked again for this proposal: functions on both poles and on a meridian, and coercion on a pole, with `coePushout` in place of `coeSusp`. **What becomes a path:** that coercion on a meridian. The path has a one-line proof. The general `coe` is exact on neither, before or after.

**What goes from the language:** `Susp`, `north`, `south`, `merid`, `suspRec`, `coeSusp` and the code `cSusp`. `lib/` uses none of them. Four example files did, and have been rewritten. Only the equivalence between the two suspensions in `Pushout.fj` still used them, and it went with the built-in type.

**The costs:**

- **`match` does not work on pushouts.** A function on a suspension would use `pushoutRec`, or the library's own recursor. Adding pushouts to `match` would help every pushout, and does not depend on this decision.
- **Coercion is slower.** Eight coercions in a row along a meridian took 0.41 s against 0.03 s ([trial](../research-log/2026-12-29-deleting-unused-proofs.md#suspensions-as-pushouts)).
- **One proof gets longer,** of the 59 declarations in `Suspension.fj` and `Hopf.fj`. All 59 check when rewritten, the Hopf fibration among them.
- **Three theorems about the model lose their subject:** that the poles of `Susp Empty` differ, and two that say the surface of the sphere is not constant. They have to be proved again for pushouts, or go. The second fact is also a theorem inside Feijoa (`surfMerid_ne_refl` in `Hopf.fj`), and that one survives the rewriting. We would prove the three again if the existing proofs for pushouts carry over, and otherwise say in the pull request what is lost.

**The order of work:**

1. Wait for [core with numbered variables](../decisions/adr-31-numbered-core-variables.md), which rewrites many of the same files.
2. Move the examples and the tests to the definition, and prove the three theorems for pushouts.
3. Remove the type in one pull request, with an ADR, the specification, the rule sheet, the grammar and the guide, and the review of changed statements.

Reverting the last pull request brings the type back, as long as later work on the kernel has not moved on.

## What would change this

- **For keeping the suspension:** a planned proof that needs `coeSusp` to be exact on meridians, or a program slowed down by it. The rewritten examples show neither.
- **For the graph quotient (option 3):** library work with coequalizers or colimits in which the missing exact equation costs proofs, or a proposal to add one more built-in type of this kind. The first step would be a trial outside the main code that writes the rules and the model relation, and compares their length with the pushout's.
- **For declarations (option 5):** a library stage that needs truncations above sets, two or more types with recursive path constructors, or a published checked proof of a scheme. If authors are to declare ordinary data first (version C), that design should leave room for path constructors. [The study of user-defined types](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/feijoa_foundations/programs/user-defined-types.md) explains why the two kinds need different rules for composition.

**What we do not know:** how many lines removing the suspension really frees, what a graph quotient would cost in the model, and whether the winding numbers in `Circle.fj` would still compute at the same speed with a derived circle. We have not tried any of the three.

**How this was checked.** The [log entry](../research-log/2026-12-30-higher-inductive-types.md) lists the tests in Feijoa and Agda and how to run them.
