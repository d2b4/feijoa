# Vision

Feijoa is two things:

- **A certified theorem prover** for homotopy type theory. The checker is itself proved correct, in Lean 4.
- **A framework for building certified programs**, meaning programs that come with a machine-checked proof that they do what their specification says.

It is part of an experiment to find out how far certified programming can go. Agents write most of the code. Feijoa develops together with the libraries that agents build in it: libraries of mathematical theorems, and libraries of certified programming constructs. What those libraries need should shape the prover, and what the prover can do shapes what the libraries attempt.

Feijoa should also take its correct place in the history of its field and in what is already known. It adopts established ideas and names instead of reinventing them, and it cites the work it builds on. The [bibliography](bibliography.md) lists that work, and [terminology](terminology.md) matches Feijoa's names to it.

This document says what Feijoa is for. [PLAN.md](../PLAN.md) says what is being worked on, the [capability map](capability-map.md) says what works today, and the [design documents](design/README.md) say how it works.

## Why homotopy type theory

In homotopy type theory, two types that are equivalent are equal, a principle called univalence. A theorem or a function about one representation of some data can then be carried over to an equivalent one, instead of being written again. A function carried over this way usually converts its data each time it runs. In the one case measured, chosen because conversion dominates it, binary addition carried over to unary numbers took over 100 times as long as plain unary addition ([experiment 6](experiments/poc6-ua-extract.md)). So far it looks better to write a program directly and to use univalence only in its proof. The theory also has quotients and function extensionality, which ordinary mathematics uses constantly.

Feijoa uses the Cartesian cubical version of the theory ([Angiuli et al.](bibliography.md#angiuli-et-al-2021)), in which these principles are not axioms. They compute, so a definition that uses them can still be run.

## Why build a new system

We know of no other system that combines the three properties this needs (searched on 2026-12-27):

| System | Univalence computes | The checker is proved correct | Programs are extracted with a proof |
| --- | --- | --- | --- |
| Lean 4 | No, its built-in equality contradicts univalence | A separate checker is proved consistent ([con-leche](bibliography.md#con-leche)). A proof of agreement with Lean's rules is partial ([Lean4Lean](bibliography.md#lean4lean)) | In part: [Peregrine](bibliography.md#peregrine) has a verified middle end, and its Lean input side is partially verified |
| Rocq with Coq-HoTT | No, univalence is an axiom | Partly ([MetaRocq](bibliography.md#metarocq), which does not handle η) | Only programs without axioms, so none that uses univalence ([Forster et al.](bibliography.md#forster-sozeau-and-tabareau-2024)) |
| [Cubical Agda](bibliography.md#cubical-agda) | Yes | No | No. A variant that erases univalence has a partial proof on paper ([Abel et al.](bibliography.md#abel-danielsson-and-vezzosi-2021)) |
| Feijoa | Yes | Yes. As with con-leche, the Lean compiler that builds the checker is trusted ([correctness](design/correctness.md#remaining-trusted-computing-base-tcb)) | To an intermediate program, for the programs that the extractor accepts |

Feijoa's extraction proof is about the extractor that people run, not about a model of it. It covers every program that the extractor accepts, with inputs and outputs built from natural numbers, Booleans, the unit type, pairs, sums and lists. Such a program may use univalence in its proof, or run a transport that the extractor can evaluate while it compiles. The proof ends at an intermediate program, which Feijoa can run itself. A standalone native program also relies on a printer and a compiler that are not proved correct ([extraction](design/extraction.md)).

## The parts

The prover and the program framework share the same parts:

- **The checker** accepts a file only if every theorem in it has a derivation of the statement its author wrote, from the assumptions it reports.
- **The model** is a mathematical interpretation of the logic, built in Lean, which shows that the logic is consistent.
- **The extractor** turns checked definitions into programs that can be run.
- **The proof tools** help an agent write a proof: inference, tactics, located errors, and a server that rechecks quickly after a change. They are not trusted, because the checker verifies what they produce.
- **The libraries** are where the experiment happens.

## The libraries

**Mathematics.** The library in [`lib/`](../lib/README.md) should eventually replace Quince, a library of homotopy type theory in Rocq. Most of Quince has not been ported. Until Feijoa's library takes over, Quince stays the source of truth, and each ported file names the Quince file and commit it came from.

**Certified programming constructs.** This library is for people and agents who develop their own certified programs. It holds what their programs can reuse:

- data structures and algorithms, each with a proof of what it does
- facts about such structures and algorithms, for users' own proofs
- general constructs and proof techniques that apply to users' programs

Example programs show how to use these, and test whether they are any good. A collection of finished programs is not the aim. It has two data structures so far, [finite maps](experiments/m12-10-finite-maps.md) and [maps that keep their keys in order](experiments/m12-12-ordered-maps.md). Feijoa also has examples of extracted programs, and the arithmetic in `lib/` can be extracted.

## Who writes and who reads

Agents write most Feijoa code. They need the same result every time, errors they can act on, and fast checking.

People read the definitions, the statements and the reported assumptions to decide whether to trust a result. They should not have to read the proofs. When agents write the proofs, the main risk is a correct proof of the wrong statement, so Feijoa has to keep statements easy to find and faithful to the source.

## Working principles

1. **Say what is proved and what is trusted.** Every claim about Feijoa's correctness names the theorem behind it and what that theorem leaves out. [Correctness](design/correctness.md) and [extraction](design/extraction.md) hold the details.
2. **Keep the assumptions few.** Feijoa's own proofs use as few of Lean's axioms as they can ([ADR-05](decisions.md#adr-05-lean-axiom-policy)).
3. **Test before a large commitment.** A risky design is tried in a small [experiment](pocs.md) before it enters the main code.
4. **Treat decisions as open to evidence.** The [decision records](decisions.md) give the reasons for each one and what would change it.

## Not goals

- **Security against forged files.** Feijoa trusts the files on the local disk ([ADR-23](decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](decisions/adr-26-no-editor-features.md)).

## Open questions

These are not settled, and no work should assume an answer.

1. **What should come first in the library of programming constructs?** [The libraries](#the-libraries) says what belongs in it, and [ADR-34](decisions/adr-34-program-library.md) gives a first order, which later evidence may change.
2. **Should authors be able to define their own inductive types?** Version 1 left this out, and authors choose from a fixed list of built-in types. Programs often need their own trees and syntax. One balanced tree was built without them, with a fixed number of levels and rows of lists ([how](experiments/m12-12-ordered-maps.md#why-a-b-tree-of-lists)). Trees of any depth and syntax remain.
3. **How far should certified programs cover effects?** Input and output, without a new language feature: a program is a state machine that asks questions, run by a short loop whose calls to the system are tested and not proved ([proposal](design/programs-with-effects.md), 2026-12-31). Nothing is built yet, and crashes, time and many clients stay open. Running time is no longer part of this question: Dan asked on 2026-12-30 for a way to prove the efficiency of programs that also applies to users' own, and [a design](design/program-cost.md) says how. None of that is built yet either.
4. **What result would show how far certified programming can go?** The experiment has no stated measure yet.

## Where this came from

Dan stated what Feijoa is, its place in the experiment and its relation to the libraries on 2026-12-26, and decided the same day that the library should eventually replace Quince. Dan added the goal of building on existing work, and placing Feijoa correctly within it, on the same day. On 2026-12-30 Dan said what the library of programming constructs should hold, and that examples serve it; the wording here is an agent's. On 2026-12-25 Dan said that agents are Feijoa's main authors. The rest is drawn from the repository's records.

The [previous version](https://github.com/d2b4/feijoa/blob/9863d65/docs/vision.md) of this document set the scope of version 1, which is finished.
