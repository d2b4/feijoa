# Running Programs over Finite Types

**Status:** proposal, 2026-12-30. [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) adopts it. The extractor has not changed yet, and [what to build](#what-to-build) gives the order.

**The question.** `Fin n`, the type with `n` elements, is the usual index type for sums, tuples and searches. How should the extractor run a program over it, so that `n` can be an input and the program is about as fast as an ordinary loop?

**The recommendation:**

1. **An element of `Fin n` runs as its number,** counted from 0. The extractor recognizes the type by its definition, so authors change nothing.
2. **Values that no program can look at are left out:** types, elements of `Empty`, and proofs whose type is computed by recursion.
3. **Three passes over the extracted program** turn a recursion over `Fin n` into a loop.
4. **An error says what could repair it,** so that a refusal takes no longer than a success.

In a trial, a sum over `Fin n` takes the time of an ordinary loop at 100,000, and searches for a repeated value take 4 to 8 times an ordinary program's time at 10,000. Today the extractor refuses all of them.

## The problem

The library defines the type by recursion on `n`, as [Coq-HoTT](../bibliography.md#coq-hott) does:

```text
def Fin (n : Nat) : U 0 :=
  match n with | zero => Empty | succ k => Sum (Fin k) Unit end
```

A sum over `Fin n` also recurses on `n`, and passes a function on `Fin k` to the next step. Programs like it fail in three ways:

- **If `n` is an input, the program is refused** with `LIVE_CUBICAL_OP` ([#589](https://github.com/d2b4/feijoa/issues/589)).
- **If `n` is written in the source, extraction writes out every step** ([#615](https://github.com/d2b4/feijoa/issues/615)). A sum of ones over `Fin 1000` becomes 22 million characters. A search through 30 elements took 24 s to extract.
- **A refusal can take exponential time** ([#617](https://github.com/d2b4/feijoa/issues/617)). Each further `let` in the refused program doubles it.

**The first two have one cause.** The extractor has to know, for each value, which run-time type it has. `Fin k` with an unknown `k` is a recursion that cannot compute, so the extractor has no type for it. With a number in the source it falls back to computing the recursion, step by step, until no unknown `k` is left. With an input it cannot. We tested this: the same recursion with a function on `Nat` in place of `Fin k` extracts at constant size in both cases. The same recursion with a family that is stuck, but is `Nat` in both cases, is refused.

The third has its own cause, described [below](#errors-that-say-what-could-repair-them).

Authors now write a second program over `Nat` and prove that it agrees with the first. The [port of finite sums](https://github.com/d2b4/feijoa/issues/585) had to do this.

## The design

### An element of `Fin n` is a number

The extractor treats a type as `Fin i` when it is the recursion above, applied to any `i`. It looks at the definition and not at the name, so an author's own copy counts too. `Sum` must have the smaller type on the left. A type written `Sum Unit (Fin k)` is not recognized and stays refused. It would number the elements in the other order.

| In the source | In the program |
| --- | --- |
| `inl x : Fin (succ k)` | the number of `x` |
| `inr tt : Fin (succ k)` | `k` |
| a case split on `x : Fin (succ k)` | if `x` is `k`, the second case, otherwise the first with `x` unchanged |

So passing from `Fin k` to `Fin (succ k)` costs nothing. This is also the numbering of the library's `fin_nat`, and of `Fin.castSucc` and `Fin.last` in [Lean](../bibliography.md#lean-4-finite-numbers).

### Values that no program looks at

- **An element of `Empty`** never exists when a program without assumptions runs. The case `n = 0` of most functions on `Fin n` eliminates one. It becomes a default value of the result's type. Today it is refused with `UNSUPPORTED_EMPTY_TYPE`.
- **A type passed as an argument** has no use at run time and is dropped. If the general form of a function and its use at one type then disagree about what a value looks like, the extractor evaluates the function's body as it does today.
- **A proof whose type is a recursion** in which every case is `Empty`, `Unit` or again such a type, such as `leq n m`, is dropped. With this, programs over `FinNat n`, the library's pairs of a number and a proof, also run with `n` as an input.

### Three passes over the extracted program

The number alone does not give a fast program. The recursion for a sum builds a new function at each step, `fun x => c (inl x)`, and the last step calls through all of them. Without the passes, a sum over 10,000 elements takes 0.22 s where a loop takes 0.004 s, and the search over 10,000 does not finish in 6 s.

1. **Simplify.** `fun x => c x` becomes `c`, now that `inl x` is `x`.
2. **Take out arguments that never change.** A recursion that passes the same function to every step becomes a function of the remaining arguments, which is a loop. This is the [static argument transformation](../terminology.md#static-argument-transformation).
3. **Start a fold where it is first needed.** An equality test on numbers is a recursion that returns a function. When the number it waits for is known, it becomes a comparison.

### Errors that say what could repair them

When the extractor cannot translate `let x := a in b`, it tries again with `a` put in for `x`, because that sometimes helps. If `b` contains another `let`, that one tries twice as well, and so on.

Instead, an error lists the variables whose value could have helped, and whether a missing type was the reason. The second attempt is made only when `x` is one of them or a type was missing. A program with 16 steps is then refused in 0.01 s instead of 3.24 s.

### What does not change

- **What an entry may be.** The type of the extracted definition itself follows today's rules. A definition whose own type is `Fin n` with `n` an input stays refused. One with `Fin 3` in its own type keeps its JSON form, so callers see no change. A definition with an input of type `Empty` stays refused.
- **Programs with assumptions.** If the file, or one that it imports, declares an `axiom`, the extractor works as today. The number for an element of `Fin n` is right only if `Empty` has no elements, and an axiom could give it one. Nothing in the library declares one. The trial does not have this check yet.
- **Other stuck types.** A type computed by recursion that is neither `Fin i` nor a proof stays refused.
- **The theorems about extraction** keep their statements.

It promises no speed for programs in general. A program that counts up from 0 to find its element, as the library's `fin_nat` does, does that work at each use.

## What we tried

The [trial](../experiments/fin-extraction/trial.patch) changes the extractor of [PR 606](https://github.com/d2b4/feijoa/pull/606) by about 650 lines, without proofs. "Before" is that pull request. The [programs](../experiments/fin-extraction/Fin.fj) and the [script](../experiments/fin-extraction/measure.py) are here, and the [research log](../research-log/2026-12-30-finite-types-in-programs.md) says how to repeat it.

**Extraction:**

| Program | Before | Trial |
| --- | --- | --- |
| A sum of ones over `Fin 1000` | 1.23 s, 22,145,442 characters | 0.01 s, 45 characters |
| The same with `n` as an input | refused | 0.01 s, 65 characters |
| A search for a repeated value in a sequence of 20, with the library's functions | 5.2 s | 2.3 s, nearly all for the imports |
| The same with `n` as an input | refused | 2.3 s |
| A program with 16 steps that is refused | 3.24 s | 0.01 s |

**Running,** compiled with `leanc -O3`:

| Program | Size | An ordinary loop | Trial | Trial without the passes |
| --- | ---: | ---: | ---: | ---: |
| Sum of squares over `Fin n` | 10,000 | 0.004 s | 0.004 s | 0.224 s |
| | 100,000 | 0.004 s | 0.005 s | over 6 s |
| Search for a repeated value, in `Nat` | 1,000 | 0.006 s | 0.013 s | 3.6 s |
| | 10,000 | 0.205 s | 0.833 s | over 6 s |
| Search for a repeated value, in `Fin (succ n)` | 1,000 | 0.007 s | 0.024 s | 5.0 s |
| | 10,000 | 0.248 s | 1.904 s | over 6 s |

Lean itself, given the same recursive type and the same sum, takes 0.51 s at 10,000. With its own `Fin` and the same recursion it takes 0.17 s. Neither finishes 100,000 in 6 s.

**Other programs keep their results.** We extracted 562 definitions of the library and the examples with both versions. Both refuse 441. Of the others, 63 give the same program and 57 another one. On every input that we tried, 55 of the 57 gave equal values. The other two, `Examples.ListOps.flattenNat` and `nat_div_mod`, were not compared. One definition is newly accepted, `NatClient.exfalso`, whose input has type `Empty`. The final version must refuse it, as said above. None is newly refused. Left out were 645 library definitions, which are only reachable through files that take over a second to check.

**The library's own search is still slow with `n` as an input:** 0.01 s at 100 and 2.1 s at 1,000. `fin_nat` and `finnat_to_fin` count up from 0 for each element. Versions that start from `n` take one step, and `ofNat` in the trial's programs is one.

## Why it can be proved

The trial has no proofs. This is the plan, with the part that we doubted already checked.

Extraction is [proved correct](extraction.md) with a relation between a term and its run-time value. The new case says that a term of type `Fin n` is related to `v` when `v < n` and the term equals the `v`-th element of `Fin n`. That raises two questions about the types:

- **Can one type be `Fin 3` and `Fin 5`?** Then `v < n` would mean nothing. No, in a file without assumptions: [`index_unique`](../experiments/fin-extraction/Types.lean) proves in Lean that if `Fin n` and `Fin m` are equal types, then `n = m`.
- **Can `Fin 0` have an element?** No, by `no_element` in the same file.

Both rest on Feijoa's consistency theorem and on Lean's `propext` and `Quot.sound`, the axioms that extraction's theorems use already.

**So the proofs of extraction would import the model of the rules.** Today they do not, and the [layout of the code](../organization.md#codebase-layout-and-dependency-direction) says so. The reason given there is that the command line and the server stay independent of the model. The import would be in proof files only, and the extractor's own code would not depend on it. Building the proofs then waits for the model.

Each of the passes needs a theorem that it keeps the value of a program, like the existing `eval_optNat`. The change to errors needs none, because the theorems are about successful extraction.

**Untested:** how long these proofs are. The existing ones for a new run-time type are the best guide.

## What other systems do

We compare them on what this design changes: how an element of a finite type runs, how the system knows, and what happens to a type that is stuck on a recursion.

| System | An element of `Fin n` | How the system knows | A type stuck on a recursion |
| --- | --- | --- | --- |
| [Idris 2](../bibliography.md#idris-2-finite-types) | An integer | By the shape of the declaration: two constructors, one with no run-time argument and one with exactly one | Not needed for `Fin`, which is declared |
| [Lean](../bibliography.md#lean-4-finite-numbers) | An integer | `Fin n` is a structure of a number and a proof, and a structure with one run-time field runs as that field | An untyped value, `anyExpr` |
| [Rocq](../bibliography.md#rocq-extraction-of-stuck-types) with [MathComp](../bibliography.md#mathcomp-ordinals) | A number | `ordinal` is a pair of a number and a proof, and the proof is dropped | An unknown type, with unchecked casts (`Obj.magic`) |
| [Agda](../bibliography.md#agda-finite-types) | A chain of constructors | Only the built-in natural numbers become integers | Not looked into |
| [Allais](../bibliography.md#allais-2023) | A number | Reports that two published analyses find it, and also defines such a type by hand as a number with an erased proof | Not treated |
| [Theocharis and Brady](../bibliography.md#theocharis-and-brady-2025) | A number, for example | The author declares the representation and proves that it fits | Not treated |
| **This design** | A number | By the shape of the recursive definition | Refused, except for `Fin i` and proofs |

**So the number is the usual answer,** and we adopt it. We differ in how the system knows, because our type is a recursive function and not a declaration. Every system above that gets a number does it for a declared type. We found none that recognizes one computed by recursion, and Lean's compiler, given exactly our type, runs chains of constructors.

**The second pass is known too.** [Santos](../bibliography.md#santos-1995) studied it for Haskell and found that it "does not seem to improve many programs" there. Here it matters more, because each unchanged function argument would otherwise become a chain of calls.

## The alternatives

| Alternative | For | Against |
| --- | --- | --- |
| **Do nothing.** Authors write a second program over `Nat` | Free, and works today | Each program needs a twin and a proof that the two agree. Changing the first breaks the second. |
| **Compute faster at extraction,** with shared results | Would shorten the wait for `Fin 1000` | The program still grows with `n`, and `n` as an input stays refused |
| **An untyped run-time value for every stuck type,** as in Lean and Rocq | Accepts any family computed by recursion, not only `Fin` | An element stays a chain of `n` constructors, so using it takes `n` steps: 0.51 s for Lean's sum at 10,000. Every value in `CoreIR` has a type, and the proofs use it, so both would need redoing. It can still be added later for other families. |
| **Number the elements as Idris does,** the constructor without an argument being 0 | The number does not depend on `n`, so the proof needs no `index_unique` | In our type that constructor is the last element of `Fin (succ k)`. `inl` would add 1, so the functions `fun x => c (inl x)` would not simplify, and the chain of calls stays. |
| **Define `Fin n` in the library as a number and a proof,** as in Lean and MathComp | The extractor needs only to drop the proof. Most used elsewhere. | The 19 ported files of finite types and sums use that `Fin (succ n)` *is* `Fin n + 1`, by computation. With a pair it is only equivalent, and those proofs would be rewritten. Authors' own recursive types would stay refused. `FinNat n` is there for those who want the pair, and this design makes it run. |
| **A built-in `Fin`** | The extractor and the checker could both be fast | New rules in the kernel, the model and their proofs, for a type that is definable |
| **Representations declared by the author,** as Theocharis and Brady propose | Covers other types, such as vectors | New syntax, and a proof from each author, before the first sum runs. This design does not stand in its way. |
| **The number without the passes** | Half of the code | It misses the goal. The table above has the times. |

## The costs

- **About 650 more lines in the extractor,** and their proofs. The passes are about 370 of them.
- **A special case for one type.** The recognizer has to follow if the library's definition changes. A test with the library's `Fin` will fail then.
- **Proofs of extraction wait for the model,** as said above. A change to the model rebuilds them.
- **Errors change.** Some programs that were refused with one code get another, or are accepted.
- **Programs change.** Of 120 definitions that both versions extracted, 57 got another program. Bounds proved on the [steps of extracted programs](program-cost.md) would have to be proved again. There are none in the library yet.

## What to build

After [PR 606](https://github.com/d2b4/feijoa/pull/606), which changes the same files. Each step is a pull request with its proofs.

1. **Errors that say what could repair them.** Fixes #617.
2. **Leave out types, elements of `Empty` and proofs computed by recursion.**
3. **An element of `Fin n` as a number.** Fixes #589, and the size in #615. [extraction.md](extraction.md) and the layout of the code change here.
4. **The three passes,** with a test that a sum and two searches stay near an ordinary program at 1,000 and 10,000.
5. **Library functions that start from `n`,** so that its own search is fast.

**The checker is slow on these programs too.** Deciding `repeated_in 17` by computation took 12 s and 11 GB. That has another cause, in the kernel: it computes a recursive result again at each use ([#623](https://github.com/d2b4/feijoa/issues/623)). It needs its own proposal.

## What is open

- **The length of the proofs.** If step 3 needs much more than an existing run-time type did, defining the library's `Fin` as a pair becomes the better choice, since it needs only step 2.
- **Other families computed by recursion,** such as vectors as nested pairs. They stay refused. If authors ask for them, the untyped value is the first candidate.
- **Entries whose own type is `Fin n` with `n` an input.** The program would have to check that the number it is given is below `n`.
- **Whether the passes slow any program down.** We compared results for the 57 changed programs, and not their times.
