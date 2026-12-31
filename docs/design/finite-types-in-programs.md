# Running Programs over Finite Types

**Status:** proposal, 2026-12-30. [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) adopts it. Steps 1 to 3 of [what to build](#what-to-build) are built. "Today" on this page means before step 1.

**The question.** `Fin n`, the type with `n` elements, is the usual index type for sums, tuples and searches. How should the extractor run a program over it, so that `n` can be an input and the program is about as fast as an ordinary loop?

**The recommendation:**

1. **An element of `Fin n` runs as its number,** counted from 0. The extractor recognizes the type by its definition, so authors change nothing.
2. **Values that no program can look at are left out:** types, elements of `Empty`, and proofs whose type is computed by recursion.
3. **Three passes over the extracted program** turn a recursion over `Fin n` into a loop.
4. **The extractor remembers what it could not translate,** so that deeply nested programs are extracted or refused soon.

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
- **Deeply nested programs take exponential time,** both to refuse ([#617](https://github.com/d2b4/feijoa/issues/617)) and to extract ([#632](https://github.com/d2b4/feijoa/issues/632)). Each further level of calls multiplies it by two to four.

**The first two have one cause.** The extractor has to know, for each value, which run-time type it has. `Fin k` with an unknown `k` is a recursion that cannot compute, so the extractor has no type for it. With a number in the source it falls back to computing the recursion, step by step, until no unknown `k` is left. With an input it cannot. We tested this: the same recursion with a function on `Nat` in place of `Fin k` extracts at constant size in both cases. The same recursion with a family that is stuck, but is `Nat` in both cases, is refused.

The third has its own cause, described [below](#remembering-what-failed).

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

- **An element of `Empty`** never exists when a program without assumptions runs. The case `n = 0` of most functions on `Fin n` eliminates one. It becomes a default value of the result's type. Today it is refused with `UNSUPPORTED_EMPTY_TYPE`. This replaces the [recommendation of #410](extraction.md#empty-refutations-and-decisions-410) to keep refusing it:
  - That section names what would change it: a library entry that needs the case. Every library function by recursion on `Fin n` does, for `n = 0`.
  - It gives two reasons for the refusal. An axiom could give `Empty` an element, also where `--allow-erased-assumptions` accepts the axiom. Here a file with an axiom [keeps the refusal](#what-does-not-change). And the proof needs the model's consistency, which the proofs will [import](#why-it-can-be-proved).
  - It leaves to the sponsor whether the theorems about extraction may get consistency as a hypothesis. They get none, because consistency is a theorem, so that question does not arise.
- **A type passed as an argument** has no use at run time. The extractor unfolds such a function and puts the type in, as it does today. Only a recursion or a case split on an unknown value cannot be unfolded. Its type arguments are dropped, and so are the elements of these types. An earlier version of this page wanted this for every function on types. We built that and limited it: each such function was translated twice, which took 9 s in place of 0.7 s for programs with the library's hash map ([log](../research-log/2026-12-31-parts-left-out.md#the-type-has-to-be-known-first)).
- **A proof whose type is a recursion** in which every case is `Empty`, `Unit` or again such a type, such as `leq n m`, is not computed. The program holds the unit value for it. With this, programs over `FinNat n`, the library's pairs of a number and a proof, also run with `n` as an input.

### Three passes over the extracted program

The number alone does not give a fast program. The recursion for a sum builds a new function at each step, `fun x => c (inl x)`, and the last step calls through all of them. Without the passes, a sum over 10,000 elements takes 0.22 s where a loop takes 0.004 s, and the search over 10,000 does not finish in 6 s.

1. **Simplify.** `fun x => c x` becomes `c`, now that `inl x` is `x`.
2. **Take out arguments that never change.** A recursion that passes the same function to every step becomes a function of the remaining arguments, which is a loop. This is the [static argument transformation](../terminology.md#static-argument-transformation).
3. **Start a fold where it is first needed.** An equality test on numbers is a recursion that returns a function. When the number it waits for is known, it becomes a comparison.

### Remembering what failed

When the extractor cannot translate a call `f a`, it tries again with `f` replaced by its definition. When it cannot translate `let x := a in b`, it tries again with `a` put in for `x`. Both help often. But if `f` calls `g` and `g` calls `h`, each of them is tried twice or more for each attempt at the function around it. A chain of 12 plain functions that passes a 3 on to a sum over `Fin n` takes 18 s to extract, and a chain around a call that cannot be extracted takes over 20 s to refuse.

So the extractor keeps a list of what it could not translate, and does not try it again:

- **A function whose body failed** fails wherever it is used for an unknown argument.
- **A term that failed** fails again wherever its variables have the same types.
- **A body that is stuck on an unknown argument** stays stuck when another unknown value is put in. So then there is no second attempt.

**The order changes too.** The value of a `let`, or an argument of a call, is now translated after the body, because it is not needed if the body has to be evaluated with it. So some programs are extracted that are refused today. In `let n := bad 3 in fins n`, `bad` cannot be translated, and `fins` is a sum over `Fin n` that needs a known `n`. Today `bad 3` is translated first, and the program is refused. With the new order the body is evaluated with `bad 3` in place of `n`, which is a sum of 4 terms, and nothing is left of `bad`. The result is right for the reason that covers every `let` whose value is put in: the body with the value in place of the variable is equal to the `let`. If the program itself needs the value, as in `let n := bad 3 in add (fins n) n`, it is still refused.

These extra programs are a side effect, and we do not promise them. Once an element of `Fin n` is a number, `fins` is translated for an unknown `n`. The program then needs the value of `bad 3`, and is refused as today.

**No program is refused because of a count.** The first attempt is the one that keeps values shared, as today.

This is [built](extraction.md#deeply-nested-programs-617-632-661). The trial compared a term together with its whole context, and so missed most failures where each level passes a changed argument on, such as `succ n`. After 1,000 failures it started over with a second way to search. The version that was built compares only the variables that the term uses, and needs no second way. The times [below](#what-we-tried) are those of the trial.

### What does not change

- **What an entry may be.** The type of the extracted definition itself follows today's rules. A definition whose own type is `Fin n` with `n` an input stays refused. One with `Fin 3` in its own type keeps its JSON form, so callers see no change. A definition with an input of type `Empty` is extracted, and the program warns that nobody can supply that input, as for any other proof. An earlier version of this page wanted it refused. But today such a definition is refused only if it takes a value from the element, so that rule would have refused definitions that extract today.
- **Programs with assumptions.** If the file, or one that it imports, declares an `axiom`, an element of `Fin n` gets no number, and a value taken from an element of `Empty` is refused as today. The number, and the default value that a program gets in place of such an element, are right only if `Empty` has no elements, and an axiom could give it one. Leaving out types and proofs does not need that, so it happens in every file. Nothing in the library declares an axiom. The trial does not have this check yet.
- **Other stuck types.** A type computed by recursion that is neither `Fin i` nor a proof stays refused.

**The theorems about extraction keep their text.** They are stated with a relation between a term and its run-time value. Inside a program, a proof whose type is a recursion and an element of `Fin n` each get a case of their own. The theorems exclude both cases (`EShape.hasProof`, `EShape.hasFin`), because no entry has a type of the first kind, and one whose own type mentions `Fin n` is run in the old way. So what is promised about a program stays the same. An earlier version of this page expected that steps 2 and 3 change it.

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

The trial repaired refusals in another way, by recording in each error which variables' values could help. That was too narrow: it left the chain of 12 functions at over 20 s. The [list](#remembering-what-failed) was tried after it, and separately. These are the times for 6, 12 and 24 levels:

| Program | Extract: today at 6 and 12 | Extract: with the list at 12 and 24 | Refuse: today at 6 and 12 | Refuse: with the list at 12 and 24 |
| --- | --- | --- | --- | --- |
| Functions that pass `n` on | 0.27 s, over 20 s | 0.01 s, 0.02 s | 0.11 s, over 20 s | 0.02 s, 0.02 s |
| Functions that pass `succ n` on | 15.41 s, over 20 s | 0.04 s, 0.17 s | 6.45 s, over 20 s | 0.05 s, 0.16 s |
| The same with two arguments | over 20 s, over 20 s | 0.11 s, 0.93 s | over 20 s, over 20 s | 0.07 s, 0.89 s |
| Calls inside arguments | 0.03 s, 0.68 s | 0.02 s, 0.02 s | 0.04 s, 0.32 s | 0.02 s, 0.02 s |
| Nested `let`s | 3.90 s, over 20 s | 0.03 s, 0.06 s | 1.90 s, over 20 s | 0.03 s, 0.05 s |
| Nested `let`s, each used twice | 0.20 s, over 20 s | 0.15 s, over 20 s | 0.13 s, over 20 s | 0.02 s, 0.03 s |
| Functions that return pairs | 0.01 s, 0.02 s | 0.02 s, 0.03 s | 0.02 s, 0.02 s | 0.02 s, 0.02 s |

Each time is the longest over two or three functions at the center. Calls inside arguments take over 20 s today at 24 levels. The one program that is still slow is explained under the [costs](#the-costs).

In the library and the examples, the list and the new order change no result. Of 1,497 definitions, both versions refuse the same 1,246, with the same error codes, and give the same program for the other 251.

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

**Other programs keep their results.** We gave 1,382 definitions of the library and the examples to both versions. Both refuse 1,131. They give the same program for 136 of the others, and another one for 107. Of those 107, 98 gave equal values on every input that we tried, and 9 were not run, because no input of the script fits them. Eight definitions change sides:

- Seven are newly accepted. Six are functions about divisors, such as `nat_divides_l_gcd`. The seventh is `NatClient.exfalso`, whose input has type `Empty`. The final version accepts it too.
- One is newly refused, `Hierarchy.Fin.contr_fin1`, because its own type mentions `Fin 1`. The trial does not yet keep the JSON form of such types, and the final version must.

Left out were 689 definitions that are only reachable through files that take over 0.6 s to check.

**The library's own search is still slow with `n` as an input:** 0.01 s at 100 and 2.1 s at 1,000. `fin_nat` and `finnat_to_fin` count up from 0 for each element. Versions that start from `n` take one step, and `ofNat` in the trial's programs is one.

## Why it can be proved

The trial has no proofs. This is the plan, with the part that we doubted already checked.

Extraction is [proved correct](extraction.md) with a relation between a term and its run-time value. The new case says that a term of type `Fin n` is related to `v` when `v < n` and the term equals the `v`-th element of `Fin n`. That raises two questions about the types:

- **Can one type be `Fin 3` and `Fin 5`?** Then `v < n` would mean nothing. No, in a file without assumptions: [`index_unique`](../experiments/fin-extraction/Types.lean) proves in Lean that if `Fin n` and `Fin m` are equal types, then `n = m`.
- **Can `Fin 0` have an element?** No, by `no_element` in the same file.

Both rest on Feijoa's consistency theorem and on Lean's `propext` and `Quot.sound`, the axioms that extraction's theorems use already.

**So the proofs of extraction would import the model of the rules.** Today they do not, and the [layout of the code](../organization.md#codebase-layout-and-dependency-direction) says so. The reason given there is that the command line and the server stay independent of the model. The import would be in proof files only, and the extractor's own code would not depend on it. Building the proofs then waits for the model.

Each of the passes needs a theorem that it keeps the value of a program, like the existing `eval_optNat`. The list of failures needs little: it can only turn an attempt into an error, and the theorems are about successful extraction. The new order of translation gives new successes, so it needs more. Each of them translates the body with the value in place of the variable, which is a case that the theorem has already, and that case does not use a translation of the value. We have written the proof for both, on top of the open fix for [#593](https://github.com/d2b4/feijoa/issues/593), and the text of the theorems stays the same.

The proofs are now written, and [the costs](#the-costs) say how long they are.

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

**Remembering the results of a search is common.** Lean keeps a table of the problems that its search for an instance has met, so that it solves each of them [once](../bibliography.md#selsam-ullrich-and-de-moura-2020). That paper gives the same reason: a chain of diamonds takes exponential time without it. We keep only failures, because a success is used at once. Lean also [stops looking](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/SynthInstance.lean) after `synthInstance.maxHeartbeats` allocations, and says so. Since [ADR-42](../decisions/adr-42-extraction-search.md) our search stops too, after 1,000 failures that it could not remember.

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
| **For nested programs: record what could help** in each error, and try again only then | The trial did this. It needs no list. | Too narrow, as said above, and each case left out is a program that takes exponential time |
| **For nested programs: give up after a number of failed attempts** | A few lines, and every refusal is soon | It refuses working programs. With a limit of 1,000, an earlier version of this proposal, six plain functions that pass a 3 on to a sum over `Fin n` were refused. Today they are extracted in 0.04 s. |
| **For nested programs: translate a `let` with its value at hand,** and look the value up only where evaluation is stuck | One attempt for each term, so nothing to remember | The proofs relate a body to its translation for every value of the variable. They would all have to be redone for a variable with a known value. This is the way to go if the list turns out to be too little. |
| **The number without the passes** | Half of the code | It misses the goal. The table above has the times. |

## The costs

- **About 650 more lines in the extractor** for `Fin n`, and their proofs. The passes are about 370 of them.
- **Long proofs.** Step 3 as built adds about 1,300 lines, 750 of them proofs. The suspension type, the last run-time type that was removed, took about 40. We had said that much longer proofs would speak for defining the library's `Fin` as a pair, so we weighed it again and kept the number. The proofs are written, and they are a cost of the extractor alone. The pair would move the cost to authors, for the reasons in the [table](#the-alternatives): proofs about `Fin (succ n)` that hold by computation would need a step, and an author's own copy of the type would stay refused.
- **A special case for one type.** The recognizer has to follow if the library's definition changes. A test with the library's `Fin` will fail then.
- **Proofs of extraction wait for the model,** as said above. A change to the model rebuilds them.
- **About 270 more lines for the list.** Comparing terms with the list takes time too, but only in programs in which an attempt failed.
- **Some time still doubles with each level.** Take nested `let`s whose values are each used twice, as in `let y := sub x x in`, around a type that depends on the last one. With the list, 12 levels take 0.15 s, 16 take 0.9 s and 20 take 9 s. The extracted program is short. In samples of the call stack, the time goes to the evaluator that the extractor shares with the checker. The copies are made where a value that is used twice is put in. The evaluator that computes each argument once ([ADR-36](../decisions/adr-36-shared-evaluation.md)), in use since 2026-12-31, does not repair this case. It takes about twice as long for it: 10.1 s in place of 5.5 s for 20 levels, both on the same machine. [#636](https://github.com/d2b4/feijoa/issues/636) holds it. Today these programs take over 20 s at 12 levels, so the list does not cause it.
- **Errors change.** Some programs that were refused with one code get another, or are accepted.
- **Programs change.** Of 243 definitions that both versions extracted, 107 got another program. Bounds proved on the [steps of extracted programs](program-cost.md) would have to be proved again. There are none in the library yet.

## What to build

After [PR 606](https://github.com/d2b4/feijoa/pull/606), which changes the same files. Each step is a pull request with its proofs.

1. **The list of what failed.** Fixes #617 and #632. Done, with [#593](extraction.md#arguments-computed-once-593).
2. **Leave out types, elements of `Empty` and proofs computed by recursion.** Done ([how](extraction.md#types-and-proofs-by-recursion-are-left-out-adr-35)). `extraction.md` also has the new rules for [`Empty`](extraction.md#empty-refutations-and-decisions-410).
3. **An element of `Fin n` as a number.** Fixes #589, and the size in #615. Done ([how](extraction.md#an-element-of-fin-n-is-a-number-adr-35)).
4. **The three passes,** with a test that a sum and two searches stay near an ordinary program at 1,000 and 10,000.
5. **Library functions that start from `n`,** so that its own search is fast.

**The checker is slow on these programs too.** Deciding `repeated_in 17` by computation took 12 s and 11 GB. That has another cause, in the kernel: it computed a recursive result again at each use. That is repaired ([#623](https://github.com/d2b4/feijoa/issues/623), [ADR-36](../decisions/adr-36-shared-evaluation.md)).

## What is open

- **Other families computed by recursion,** such as vectors as nested pairs. They stay refused. If authors ask for them, the untyped value is the first candidate.
- **Entries whose own type is `Fin n` with `n` an input.** The program would have to check that the number it is given is below `n`.
- **A general rule for proofs.** We have no proof that it is sound to leave out any type with at most one element. The proofs that step 2 leaves out are a small case of that.
- **Whether the passes slow any program down.** We compared results for the changed programs, and not their times.
