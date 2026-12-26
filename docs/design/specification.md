# Feijoa's Abstract Specification

**Status:** draft. The owner has not confirmed it. The goals below are taken from the documents they cite. The promises and invariants are a summary of commitments recorded elsewhere in this repository. Where the intent is unclear, this document asks a [question](#open-questions) and states no requirement.

Feijoa tells a reader whether a proof establishes the statement its author wrote, and it runs the programs it has checked. This document says what that requires, in terms that a different implementation could also satisfy. Read it before you make a design decision, and settle the decision in these terms before you open the code.

What follows is what must hold. The [capability map](../capability-map.md) says how much of it holds today and how that is known.

## Goals

The [vision](../vision.md) describes Feijoa as a standalone theorem prover and verified program extractor for homotopy type theory. Its reason for building one is that no existing system combines univalence that computes, a checker verified by machine, and verified compilation to native code. It divides the work into [four projects](../vision.md#goal-clarity-separating-four-stacked-projects):

1. A checker, proved correct, that accepts a file only if every theorem in it has a derivation of the statement its author wrote, from the assumptions it reports.
2. A model of the logic, built in Lean, that shows the logic is consistent and that closed terms of data types have the values they should.
3. An extractor, proved correct, that turns checked definitions into programs that can be run, including definitions that compute through univalence.
4. An interactive prover that is practical to use, with inference, tactics, a server and a broad library of mathematics.

The first three made up version 1, and the fourth was planned to follow it. The vision's long-term goal for the mathematics is a library that could eventually take over the formalization in Quince, a sibling project in another proof assistant. The plan describes the library's aim differently (question 8).

The vision names two kinds of users. People who review or write proofs should be able to trust a file from its statements, its definitions and its assumption report. Agents need repeatable results and errors they can act on. On 2026-12-25 the owner added that Feijoa is meant to be written mainly by agents (question 9).

When choosing what to do next, the [plan](../../PLAN.md#immediate-next-step) puts the library, the extraction of checked mathematics, and defects that honest input can reach ahead of other work.

## Concepts

| Concept | Meaning |
| --- | --- |
| **Declaration** | A name, a statement (its type) and usually a body. A *definition* has a body that other declarations may compute with, unless it is marked opaque. A *theorem* has a body that only shows that the statement holds. An *axiom* has no body. |
| **Source** | The text an author wrote: a file and everything it imports. |
| **Core** | A small, fully explicit language in which nothing is left to infer. |
| **Rules** | They define which core statements are derivable, and Feijoa has no other definition of truth. |
| **Model** | A mathematical interpretation of the rules, used to show that they are consistent. |
| **Acceptance** | The verdict that every declaration in a source is complete and derivable. |
| **Assumptions of a result** | Every axiom it depends on, directly or through anything it uses. |
| **Observable data** | Values that can cross the boundary to the outside world: unit, booleans, natural numbers, pairs, sums and lists of these. |

## Components and their promises

The elaborator turns source into core, the kernel checks core against the rules, and the extractor turns checked definitions into programs:

```mermaid
flowchart LR
    Source --> Parser --> Elaborator -->|proposed core| Matcher --> Kernel -->|checked core| Extractor --> Program
    Parser --> Matcher
    Rules -. define what is derivable .-> Kernel
    Model -. shows consistent .-> Rules
```

| Component | Promises to the others | Does not promise |
| --- | --- | --- |
| **Rules** | Every core term has one fixed meaning, and paths, equivalences and transport compute. | That derivability is easy to decide. |
| **Model** | The rules prove no contradiction, and a closed term of observable type has exactly one value. Both hold when no axiom appears in the checked files. | Anything about a particular source file. It plays no part in checking one. |
| **Parser** | The author's text and everything it imports, read as the grammar says, with nothing skipped. | That the source makes sense. |
| **Elaborator** | A proposal: explicit core for a source that leaves things out. Tactics, inference and search all live here. | That the proposal is right. Nothing may rely on it. |
| **Matcher** | The proposed core says what the source says: the same declarations, in the same order, with the same statements and the same definitions. | That a theorem's proof, or an opaque definition's body, follows the author's text. For those, it matches only the statement. |
| **Kernel** | Whatever it accepts is derivable by the rules, and the assumptions it lists omit none. | To accept everything derivable. It reports running out of resources separately from finding the input wrong. |
| **Extractor** | The program it produces returns the value the definition has, for every valid input. | To handle every definition. It refuses what it cannot run faithfully. |
| **Agent session** | The same verdicts as a fresh check, only sooner, with the open goals and located errors that an agent needs next. | Any verdict of its own. |
| **Library** | Checked mathematics that other work can build on. | Anything that a gate may rely on. The elaborator's tactics may use its lemmas. |

Only the parser, the matcher and the kernel decide acceptance, and this document calls them the gates. New notation has to be parsed and matched, so it makes the gates larger. Inference, tactics and search belong in the elaborator, where a mistake should lead to a rejection and never to a false acceptance.

## Invariants

A change should keep all of these. If a change seems to need one of them relaxed, that is a question for the owner.

1. **Sound.** If Feijoa accepts a source, every declaration in it is derivable by the rules.
2. **Faithful.** A verdict is about the text the author wrote. Feijoa may infer a term that the source leaves out, and the reader can always see what it inferred.
3. **Honest about assumptions.** The assumptions reported for a result include every axiom it depends on. The report may list too many but must never leave one out.
4. **Complete files only.** Feijoa never accepts a source that has a hole or a missing import, or whose check exhausted a limit.
5. **One verdict.** Every route that reports acceptance agrees with a fresh check of the same source. Feijoa never calls a result checked if it was obtained by skipping the check.
6. **Convenience never changes the logic.** A new notation, tactic or search method changes neither the rules nor the kernel.
7. **Names do not matter.** Renaming a bound variable never changes a verdict or a result.
8. **Programs agree with definitions.** Running a program returns the value that its definition has. If the definition's inputs include a proof that the program cannot check, the program says so.
9. **Refuse rather than approximate.** A component that cannot keep its promise for some input reports that and stops.
10. **Claims match evidence.** Feijoa's own documents keep apart what is proved, what is tested and what is trusted.

### Where the present system falls short

- **Faithful (2).** When a source reads a field of a record, the matcher can accept a field of the same name from a different record type with the same layout, so an elaborator mistake could pass ([#154](https://github.com/d2b4/feijoa/issues/154)). A reader can print the explicit core and read it.
- **Programs agree with definitions (8).** The proof reaches as far as an intermediate program, which Feijoa can run itself. Anyone who runs a standalone native program must also trust the printer, the compiler and the operating system ([extraction](extraction.md)).

## What may be trusted

Every guarantee rests on some things that Feijoa does not check: the proof assistant that verifies and compiles Feijoa, the machine, the local files, the small program that reads those files and reports the verdict, and the definitions themselves. Those definitions are the rules, which should follow the published theory, the grammar, and what it means for core to match a source. Trusting a further axiom of the proof assistant would lengthen this list, and that is the owner's decision ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)). Shortening the list is worth doing where the value to the product justifies the work.

## Out of scope

- **Defence against forged files.** Feijoa trusts local files. A defect matters when honest input, corruption or a bug can cause it ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **User-defined inductive types.** The built-in types are a fixed list. The [vision](../vision.md#explicit-non-goals-for-version-1) deferred general schemas until the core was finished, and none is scheduled.
- **Programs with effects, or proofs about their running time.** Extracted programs are pure functions on observable data.
- **Running every checked definition.** Some cubical computations have no executable form, and the extractor refuses them.

How fast checking and programs must be is a quality goal, and this specification does not set it.

## Using this for a decision

Answer these questions before reading code:

1. Which goal does the change serve? If none, what is the reason for making it?
2. Which component's promise does it change? If it changes none, the change is internal, and any simpler implementation that keeps the promises is better.
3. Can it live in the elaborator or the library instead of in a gate?
4. Which invariants could it break, and what would show that it does not break them?
5. What could be deleted if the change were made, or if the feature it supports were dropped?

A part of Feijoa that serves no promise here is either a candidate for deletion or a sign that this document is missing something. Say which it is.

## Open questions

These are points where the goals do not settle what Feijoa needs, or where a recorded goal may no longer be wanted. Until the owner answers, leave the present behaviour as it is: neither extend it nor delete it.

1. **Is the explicit core also a language for authors?** Version 1 set out to give authors such a language, before the more convenient one existed. The gates need core as a data structure, and a reader needs to see it. If people may also write files in it, that makes a second language to maintain. In return it gives an independent recheck of what the elaborator produced.
2. **Which built-in types are essential?** The library is built on functions, pairs, sums, numbers, paths, universes, truncations and quotients. The circle, suspensions and pushouts appear only in examples and tests, although version 1's scope names the circle. Are they wanted for later mathematics, or to show what the theory can do?
3. **Are two notions of equality needed?** Paths are the primary one. There is also a second identity type, whose eliminator computes strictly, and one small part of the library uses it.
4. **Should a source determine everything that is inferred?** Today only typing constrains a term that the author left out, and where typing leaves a choice open, the matcher accepts any choice ([#225](https://github.com/d2b4/feijoa/issues/225)). Requiring more would catch more elaborator mistakes but make the matcher larger.
5. **Is a standalone native program the product, or is running inside Feijoa enough?** Version 1's target is a native program. A program run inside Feijoa asks its user to trust less. A native program can be shipped and used without Feijoa.
6. **Does anyone need to skip checking?** The disk cache saves time only in a mode that accepts stored results without checking them. The agent session already reuses work and skips no check.
7. **How much must Feijoa prove about not rejecting valid input?** Soundness needs no such proof. Agents need rejections they can act on, but tests might serve them as well as proofs do.
8. **What is the library for?** The [vision](../vision.md#long-term-library-vision-converging-with-quince) says the library should be able to take over the formalization in Quince eventually. The [plan](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review) says Quince stays the source of truth, and the port measures whether porting more is worth its cost. The answer decides how much convenience for authors is worth building.
9. **Do agents come before people as authors?** The vision was written for both. If agents come first, that may change what is worth building, such as notation that mainly saves typing.

## Related documents

[Vision](../vision.md) gives the reasons for the project. The [rule sheet](rule-sheet.md) states the rules exactly. [Correctness](correctness.md) and [extraction](extraction.md) state the theorems behind the invariants. The [system architecture](README.md) leads to the design of each component.

**When to change this document:** change it when a goal, promise, invariant or boundary changes, which the owner decides. A new feature, or a refactor that keeps the promises, leaves it alone. It names no modules, sizes or theorems, so that it stays true while the code changes.
