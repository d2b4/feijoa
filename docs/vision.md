# Vision

Feijoa is an ongoing experiment in certified programming. The central question is whether coding agents can build practical applications at scale by reusing and extending a shared library of verified components.

The agents work on both sides of this question. They develop the library and then use it to build programs. A useful test of a library interface is whether an agent can prove a new result without relying on the details of an implementation. For example, the [ledger](../examples/finite_maps/README.md) proves conservation of balances once for every implementation of the finite map interface. How well this approach scales remains open.

Feijoa combines a proof assistant for Cartesian cubical type theory with a program extractor. Both the type checker and the extractor have correctness proofs in Lean 4. The [capability map](capability-map.md) describes current support and known defects. The [project plan](../PLAN.md) covers work in progress, and the [design documents](design/README.md) explain the implementation.

Feijoa adopts established techniques and terminology where possible. The [bibliography](bibliography.md) records the sources, and the [terminology guide](terminology.md) relates the project's vocabulary to the literature.

## Homotopy type theory in the library

Feijoa explores how homotopy type theory (HoTT) can help library authors reuse specifications and proofs across implementations. The [certified programming library](decisions/adr-34-program-library.md) is designed to let authors use univalence to relate equivalent representations in proofs. The program itself calls the chosen implementation's operations directly.

Library authors can also choose a mathematical model for a proof without committing the program to that representation. For example, [`FiniteSubset.fj`](../lib/Combinatorics/FiniteSubset.fj) uses a quotient type to describe the equivalence classes of a finite set. The function `quot_card` counts an element only if no earlier element is equivalent to it. The proof shows that this count equals the cardinality of the quotient, which the program never needs to construct.

The [HoTT Book](bibliography.md#hott-book-2013) gives the mathematical background. For the application of univalence to representation independence, see [Angiuli et al.](bibliography.md#angiuli-cavallo-mörtberg-and-zeuner-2021), especially Example 5.5 on finite multisets.

## Why build a new system

The project's literature search on 2026-12-27 found no other system combining computational univalence, a verified type checker, and verified program extraction. The scope of the available proofs differs across systems.

| System | Computational univalence | Verification of the checker | Verification of extraction |
| --- | --- | --- | --- |
| Lean 4 | No, its built-in equality contradicts univalence | A separate checker is proved consistent ([con-leche](bibliography.md#con-leche)). A proof of agreement with Lean's rules is partial ([Lean4Lean](bibliography.md#lean4lean)) | In part: [Peregrine](bibliography.md#peregrine) has a verified middle end, and its Lean input side is partially verified |
| Rocq with Coq-HoTT | No, univalence is an axiom | Partly ([MetaRocq](bibliography.md#metarocq), which does not handle η) | Only programs without axioms, so none that uses univalence ([Forster et al.](bibliography.md#forster-sozeau-and-tabareau-2024)) |
| [Cubical Agda](bibliography.md#cubical-agda) | Yes | No | No. A variant that erases univalence has a partial proof on paper ([Abel et al.](bibliography.md#abel-danielsson-and-vezzosi-2021)) |
| Feijoa | Yes | Yes. As with con-leche, the Lean compiler that builds the checker is trusted ([correctness](design/correctness.md#remaining-trusted-computing-base-tcb)) | To an intermediate program, for the programs that the extractor accepts |

The [extraction proof](design/extraction.md) relates a checked definition to the intermediate program (`CoreIR`) that Feijoa produces. It applies to inputs that satisfy the source preconditions. The command `feijoa extract --run` evaluates that program directly. Compiling a standalone executable also requires trust in the Lean source printer and the native toolchain.

## The parts

- **Checker.** A successful check establishes that the core declarations follow from the rules and agree with the explicit parts of the source. The report lists the axioms each declaration uses.
- **Model.** A cubical model in Lean establishes consistency and adequacy for observable data in the absence of Feijoa axioms.
- **Extractor.** The extractor translates eligible definitions to `CoreIR`. Exported data consists of `Unit`, `Bool`, `Nat`, and pairs, sums, and lists built from them.
- **Proof tools.** The elaborator infers arguments and runs tactics. The validator and kernel check the resulting terms. An [incremental server](design/agent-tooling.md) lets agents recheck a proof after an edit.
- **Library.** The library collects mathematical results and reusable components for certified programs.

## The libraries

**Mathematics.** The long-term goal is for [Feijoa's library](../lib/README.md) to replace Quince, a Rocq library based on Coq-HoTT. Until then, Quince remains the reference for ported results. Each port identifies its source file and commit. The [porting ledger](../lib/LEDGER.md) records the correspondence.

**Certified programs.** The library provides data structures, algorithms, and proofs that clients can use through an interface. The examples test how well those interfaces support new programs.

- [Finite maps](experiments/m12-10-finite-maps.md) and [ordered maps](experiments/m12-12-ordered-maps.md) support applications such as a ledger and a booking system.
- [Services](../examples/services/README.md) combine maps and queues with message formats. They process a list of requests and return replies.
- [Certificate checkers](../examples/checkers/README.md) verify results from other programs, including SAT solvers.

## Who writes and who reads

Coding agents write most of the code and proofs. They need reproducible checks, precise diagnostics, and fast feedback after an edit.

Human review focuses on the definitions, theorem statements, and reported assumptions. A correct proof can establish a weaker property than intended. For instance, a ledger that ignores every transfer preserves the total. The separate theorem about individual balances rules out that behavior. When an inferred argument matters, `feijoa check --emit-core` shows the term the kernel checked.

## Working principles

1. **Say what is proved and what is trusted.** Every claim about Feijoa's correctness names the theorem behind it and what that theorem leaves out. [Correctness](design/correctness.md) and [extraction](design/extraction.md) hold the details.
2. **Keep the assumptions few.** Feijoa's own proofs use as few of Lean's axioms as they can ([ADR-05](decisions.md#adr-05-lean-axiom-policy)).
3. **Test before a large commitment.** A risky design is tried in a small [experiment](pocs.md) before it enters the main code.
4. **Treat decisions as open to evidence.** The [decision records](decisions.md) give the reasons for each one and what would change it.

## Not goals

- **Security against forged files.** Feijoa trusts the files on the local disk ([ADR-23](decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
- **Text-editor features** ([ADR-26](decisions/adr-26-no-editor-features.md)).

## Open questions

1. **What would count as evidence of scale?** The experiment has no agreed measure of success yet. A proof that applies to several map implementations demonstrates reuse within one example. The broader question concerns reuse across applications as their requirements change.
2. **Which components should the library provide next?** [ADR-34](decisions/adr-34-program-library.md) sets out an initial order. Experience with [client programs](#the-libraries) may change those priorities.
3. **Should authors be able to define inductive types?** Feijoa currently offers a fixed set of built-in types. The [ordered map implementation](experiments/m12-12-ordered-maps.md#why-a-b-tree-of-lists) uses a tree of fixed depth. Trees of arbitrary depth and syntax trees remain motivating cases.
4. **How much of a program's interaction with the operating system can be certified?** The [accepted design](design/programs-with-effects.md) separates a state machine from a short loop that performs I/O. The current [service examples](../examples/services/README.md) operate on data supplied as a list. Crashes, timing, and concurrent clients remain open issues.

Feijoa already supports [proofs of step bounds](guide.md#proving-what-a-program-costs) for extracted programs. The queue, rate limiter, and SAT proof checker illustrate this technique. A bound on steps alone gives no bound on elapsed time or memory use.

## Where this came from

The sponsor identified coding agents as Feijoa's principal authors on 2026-12-25. On 2026-12-26 the sponsor described the experiment, the relationship between the prover and its libraries, the goal of eventually replacing Quince, and the importance of building on prior work. On 2026-12-30 the sponsor clarified the role of reusable programming components and examples, and requested a way for authors to prove efficiency claims about their own programs. The descriptions here are the agents' account of that guidance and the project records.

The [previous version](https://github.com/d2b4/feijoa/blob/9863d65/docs/vision.md) of this document set the scope of version 1, which is finished.
