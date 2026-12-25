# Feijoa's Abstract Specification

**Status:** draft for the owner's review, 2026-12-25. A requirement here restates a commitment already recorded in this repository, except the third purpose, which follows the owner's statement of 2026-12-25 that agents will be Feijoa's main authors. Where the intent is unclear, it is a [question](#open-questions), not a requirement.

Feijoa tells a reader whether a proof establishes the statement its author wrote, and it runs the programs it has checked. This document says what that requires, in terms that a different implementation could also satisfy. Read it before a design decision, and settle the decision in these terms before opening the code.

It says what must hold. The [capability map](../capability-map.md) says how much holds today and how it is known.

## Purpose

1. **Trust without reading proofs.** A reader who understands the statements and definitions in a file, and sees which assumptions each result uses, needs to read nothing else to rely on it.
2. **Mathematics that computes.** Equality is a path, equivalent types are equal, and moving a value along such an equality is a computation. These are rules of the logic, not axioms, so a proof that uses them can still run.
3. **Authors who are mostly agents.** An agent writes, checks and repairs proofs in a loop, so every answer must be quick to obtain and exact enough to act on. People mainly read statements.

## Concepts

| Concept | Meaning |
| --- | --- |
| **Declaration** | A name, a statement (its type) and usually a body. A *definition* has a body that others may compute with, unless it is marked opaque. A *theorem* has a body that only shows the statement holds. An *axiom* has no body. |
| **Source** | The text an author wrote: a file and everything it imports. |
| **Core** | A small, fully explicit language in which nothing is left to infer. |
| **Rules** | The definition of which core statements are derivable. They are the only definition of truth in Feijoa. |
| **Model** | A mathematical interpretation of the rules, used to show that they are consistent. |
| **Acceptance** | The verdict that every declaration in a source is complete and derivable. |
| **Assumptions of a result** | Every axiom it depends on, directly or through anything it uses. |
| **Observable data** | Values that can cross the boundary to the outside world: unit, booleans, natural numbers, pairs, sums and lists of these. |

## Components and their promises

Source becomes core, core is checked against the rules, and checked definitions can be run:

```mermaid
flowchart LR
    Source --> Parser --> Elaborator -->|proposed core| Matcher --> Kernel -->|checked core| Extractor --> Program
    Parser --> Matcher
    Rules -. define what is derivable .-> Kernel
    Model -. shows consistent .-> Rules
```

| Component | Promises to the others | Does not promise |
| --- | --- | --- |
| **Rules** | A fixed meaning for every core term. Paths, equivalences and transport compute. | That derivability is easy to decide. |
| **Model** | The rules prove no contradiction, and a closed term of observable type has exactly one value. Both hold when no axiom appears in the checked files. | Anything about a particular source file. It plays no part in checking one. |
| **Parser** | The author's text and everything it imports, understood as the grammar says, with nothing skipped. | That the source makes sense. |
| **Elaborator** | A proposal: explicit core for a source that leaves things out. Tactics, inference and search all live here. | That the proposal is right. Nothing may rely on it. |
| **Matcher** | The proposed core says what the source says: the same declarations, in the same order, with the same statements and the same definitions. | That a theorem's proof, or an opaque definition's body, follows the author's text. There only the statement is matched. |
| **Kernel** | Whatever it accepts is derivable by the rules, and the assumptions it lists omit none. | To accept everything derivable. It says "ran out of resources" separately from "wrong". |
| **Extractor** | The program it produces returns the value the definition has, for every valid input. | To handle every definition. It refuses what it cannot run faithfully. |
| **Agent session** | The same verdicts as a fresh check, sooner, plus the open goals and located errors an agent needs next. | Any verdict of its own. |
| **Library** | Checked mathematics that other work can build on. | Anything that the components above may depend on. |

The parser, the matcher and the kernel are the only gates to acceptance. New notation has to be parsed and matched, so it costs the gates something. Inference, tactics and search belong in the elaborator, where a mistake should cause a rejection and never a false acceptance.

## Invariants

A change that breaks one of these is wrong, whatever else it improves.

1. **Sound.** Acceptance implies that every declaration is derivable by the rules.
2. **Faithful.** Acceptance is about the text the author wrote. A term that the source leaves out may be inferred, and the reader can always see what was inferred.
3. **Honest about assumptions.** A result's reported assumptions include every axiom it depends on. Listing too many is allowed; omitting one is not.
4. **Complete files only.** A source with a hole, a missing import or an exhausted limit is never accepted.
5. **One verdict.** Every route that reports acceptance agrees with a fresh check of the same source. A result obtained by skipping the check is never called checked.
6. **Convenience never changes the logic.** A new notation, tactic or search method changes neither the rules nor the kernel.
7. **Names do not matter.** Renaming a bound variable never changes a verdict or a result.
8. **Programs agree with definitions.** A run returns the value the definition has. If a definition's inputs include a proof that the program cannot check, the program says so.
9. **Refuse rather than approximate.** When a component cannot keep its promise for an input, it reports that and stops.
10. **Claims match evidence.** Feijoa's own documents separate what is proved, what is tested and what is trusted.

### Where the present system falls short

- **Faithful (2).** The matcher does not fully determine inferred terms. Where typing leaves a choice open, it accepts any choice, so an elaborator mistake could pass ([#154](https://github.com/d2b4/feijoa/issues/154), [#225](https://github.com/d2b4/feijoa/issues/225)). The explicit core can be printed and read.
- **Programs agree with definitions (8).** This is proved up to an intermediate program that Feijoa can run itself. A standalone native program also trusts the printer, the compiler and the operating system ([extraction](extraction.md)).

## What may be trusted

Every guarantee rests on some things that Feijoa does not check: the proof assistant that verifies Feijoa and compiles it, the machine, the local files, and the faithful transcription of the rules from the published theory. Adding an axiom of the proof assistant to this list is an owner decision ([ADR-05](../decisions.md#adr-05-lean-axiom-policy)). Shrinking the list is worth doing where its value to the product justifies the work.

## Out of scope

- **Defence against forged files.** Local files are trusted. Defects matter when honest input, corruption or a bug can cause them ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **User-defined inductive types.** The built-in types are a fixed list. The [vision](../vision.md#explicit-non-goals-for-version-1) deferred general schemas until the core was finished, and none is scheduled.
- **Programs with effects, or proofs about their running time.** Extracted programs are pure functions on observable data.
- **Running every checked definition.** Some cubical computations have no executable form, and the extractor refuses them.

How fast checking and programs must be is a quality goal, not part of this specification.

## Using this for a decision

Answer these before reading code:

1. Which purpose does the change serve? If none, do not make it.
2. Which component's promise changes? If none does, the change is internal, and any simpler implementation that keeps the promises is better.
3. Can it live in the elaborator or the library instead of a gate?
4. Which invariants could it break, and what would show that it does not?
5. What could be deleted if the change were made, or if the feature it supports were dropped?

A part that serves no promise here is a candidate for deletion, or it shows that this document is missing something. Say which.

## Open questions

The present system does each of these, and no stated purpose clearly requires it. Until the owner answers, treat them as current behaviour: do not extend them, and do not delete them.

1. **Is the explicit core also a language for authors?** The gates need core as a data structure, and a reader needs to see it. Letting people write files in it is a second language to maintain. Its value is an independent recheck of what the elaborator produced.
2. **Which built-in types are essential?** Functions, pairs, sums, numbers, paths, universes, truncations and quotients carry the library. The circle, suspensions and pushouts appear only in examples and tests. If they exist to show what the theory can do, that is a fifth purpose to state.
3. **Are two notions of equality needed?** Paths are the primary one. A second identity type, whose eliminator computes strictly, is used by one small part of the library.
4. **Should a source determine everything that is inferred?** Today only typing constrains it. Requiring more closes the gap under invariant 2 but makes the matcher larger.
5. **Is a standalone native program the product, or is running inside Feijoa enough?** Running inside trusts less. A native program can be shipped and used without Feijoa.
6. **Does anyone need to skip checking?** The disk cache saves time only in a mode that accepts stored results unchecked. The agent session already reuses work without skipping any.
7. **How much must Feijoa prove about not rejecting valid input?** Soundness needs none of it. Agents need useful rejections, but tests might serve them as well as proofs do.
8. **What is the library for?** The [vision](../vision.md#long-term-library-vision-converging-with-quince) says it should eventually take over Quince's formalization. The [plan](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review) says Quince stays the source of truth and the port measures whether more is worth its cost. The answer decides how much authoring convenience is worth building.

## Related documents

[Vision](../vision.md) gives the reasons for the project. The [rule sheet](rule-sheet.md) states the rules exactly. [Correctness](correctness.md) and [extraction](extraction.md) state the theorems behind the invariants. The [system architecture](README.md) routes to the design of each component.

**When to change this document:** when a purpose, promise, invariant or boundary changes, which is an owner decision. A new feature or a refactor that keeps the promises does not touch it. It names no modules, sizes or theorems, so that it stays true while the code changes.
