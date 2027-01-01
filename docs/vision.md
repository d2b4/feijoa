# Vision

Could coding agents make certified programming practical across the full range of software development? What tools and libraries would that require?

These questions define Feijoa's long-term research agenda. Results to date are preliminary. The examples below demonstrate proof reuse in small programs. They leave open whether agents can routinely certify larger applications at an acceptable cost.

An agent that implements a feature could also help formalize its requirements, prove that the implementation meets them and maintain the proof as the software evolves. If agents can do this reliably and at modest additional cost, certification could become a routine part of programming.

Feijoa is an experimental environment in which coding agents build applications and develop the proof assistant, program extractor and libraries they use. A further hypothesis is that agents can use their own experience of developing certified programs to identify which improvements to the environment are worth pursuing.

## Who writes and who reads

Coding agents write most of Feijoa's code and proofs. People can help frame the questions that guide this work. Feijoa also explores whether agents can formulate useful questions independently, both about the programs they write and about their own development practices.

An agent reviewing a specification might ask which incorrect implementations would still satisfy it. A [ledger](../examples/finite_maps/README.md) that ignores every transfer, for example, conserves money. A more informative question is whether every account has the balance prescribed by the transfer rules after any sequence of transactions. Feijoa's ledger proves this property against a reference model. The [worked example in the README](../README.md#an-example) shows how to check the proof and run the ledger.

## How agents might improve their own tools

The [incremental server](design/agent-tooling.md) gives agents rapid feedback as they inspect proof goals, try individual steps and check edits. An agent could also examine a sequence of attempts after completing a task. Where did it repeat work? Which information would have changed its approach? Would the same change help another agent on a different task?

The [finite map experiment](experiments/m12-10-finite-maps.md#the-client-written-by-someone-else) illustrates how such questions can arise. The agent writing the ledger identified a missing theorem. To reason about a transfer, it had to show how to separate one account's balance from the sum of all the others. The library now provides that result for any map key as [`map_total_split`](../lib/Programs/FiniteMap.fj). The revised ledger was shorter. Whether the theorem makes later applications easier to certify is a separate empirical question.

The [Vero benchmark](bibliography.md#vero-2026) (§4.2, Figure 7) found that coding agents working in Lean failed more often on specifications that called the same operation repeatedly.

Feijoa's [job queue and rate limiter](experiments/m12-14-small-service.md#what-the-proofs-cover) illustrate how a library can help. Each service has a simple reference model. The agent relates the state of the implementation to the state of the model and proves that the relation holds initially. It then proves that a single request produces the same reply in both systems and preserves the relation. The library theorem [`same_run`](../lib/Programs/Service.fj) extends that result to every finite sequence of requests.

## What would count as progress?

Three proposed comparisons would test whether agents can identify productive lines of inquiry and how far the benefits of certification extend.

- **Identifying useful changes.** After building a service, ask agents to examine their work and propose a change to the tools or library. For example, an agent that repeated the proof about sequences might propose a way to find `same_run`. Compare two groups of agents on a new task, giving only one group access to the change. Do agents with the change find and apply the theorem more often? Do they finish sooner? How much did it cost to develop the change?
- **The cost of certification.** Give agents the same requirements and acceptance tests. Ask one group to deliver a working program and the other to supply a formal specification and proof as well. Compare completion rates, elapsed time and computing costs. Test the scope of each specification by asking which deliberately faulty programs it rules out.
- **The cost of change.** In their study of seL4, [Andronick et al.](bibliography.md#andronick-et-al-2012) (§IV.D) found that changes to interfaces or invariants could require substantially more proof work than local implementation changes. A similar comparison for the ledger could measure the effort to replace the underlying map and the effort to introduce a transfer fee. The latter requires a decision about who receives the fee and when a transfer can proceed.

Evidence for the broader vision would require studies across a range of tasks, from writing short scripts to maintaining long-lived services. The resulting programs would also need to perform adequately on realistic workloads.

## The libraries

The [certified programming library](design/program-library.md) provides interfaces, implementations and proofs for data structures and algorithms. Applications exercise those interfaces in different combinations, from [booking systems](experiments/m12-12-ordered-maps.md) to [certificate checkers](../examples/checkers/README.md). A missing law, a proof that several clients repeat, or a program that runs too slowly can all motivate a change to the library.

The [mathematics library](../lib/README.md) has a longer-term goal of replacing Quince, a Rocq library based on Coq-HoTT. Quince remains the reference for ported results. The [porting ledger](../lib/LEDGER.md) records the source file and commit for each port.

### Homotopy type theory in the library

Homotopy type theory (HoTT) gives library authors flexibility in how they state and prove results. Under the [library design](decisions/adr-34-program-library.md), authors use univalence primarily to relate equivalent representations in proofs. Programs call the operations of the chosen implementation directly.

The mathematical model can also differ from the representation used at runtime. For example, [`FiniteSubset.fj`](../lib/Combinatorics/FiniteSubset.fj) describes equivalence classes using a quotient type. The program counts the first occurrence of each class. The proof identifies that count with the cardinality of the quotient, which the program never needs to construct.

The [HoTT Book](bibliography.md#hott-book-2013) gives the mathematical background. [Angiuli et al.](bibliography.md#angiuli-cavallo-mörtberg-and-zeuner-2021) illustrate representation independence with finite multisets in Example 5.5.

## Why build a new system

Feijoa brings together a proof assistant for [Cartesian cubical type theory](../README.md#the-type-theory), a program extractor and a shared library. Developing them together makes it possible to follow a problem in an application back to the library interface, the proof tools or the way a program runs after extraction.

Feijoa's [type checker](design/correctness.md) and [extractor](design/extraction.md) have correctness proofs in Lean 4. For definitions the extractor accepts, the extraction proof relates the checked definition to the intermediate program (`CoreIR`) on inputs that meet the source preconditions. The proof stops at `CoreIR`. Compiling a standalone executable also requires trust in the Lean source printer and native toolchain. The README summarizes [what is proved and what remains trusted](../README.md#what-is-proved).

<details>
<summary>Comparison with other proof assistants</summary>

The project's literature search on 2026-12-27 found no other system combining computational univalence, a verified type checker, and verified program extraction. The scope of the available proofs differs across systems.

| System | Computational univalence | Verification of the checker | Verification of extraction |
| --- | --- | --- | --- |
| Lean 4 | No, its built-in equality contradicts univalence | A separate checker is proved consistent ([con-leche](bibliography.md#con-leche)). A proof of agreement with Lean's rules is partial ([Lean4Lean](bibliography.md#lean4lean)) | [Peregrine](bibliography.md#peregrine) has a verified middle end, and its Lean input side is partially verified |
| Rocq with Coq-HoTT | No, univalence is an axiom | Partly ([MetaRocq](bibliography.md#metarocq), which does not handle η) | Only programs without axioms, so none that uses univalence ([Forster et al.](bibliography.md#forster-sozeau-and-tabareau-2024)) |
| [Cubical Agda](bibliography.md#cubical-agda) | Yes | No | No. A variant that erases univalence has a partial proof on paper ([Abel et al.](bibliography.md#abel-danielsson-and-vezzosi-2021)) |
| Feijoa | Yes | Yes. As with con-leche, the Lean compiler that builds the checker is trusted ([correctness](design/correctness.md#remaining-trusted-computing-base-tcb)) | To an intermediate program, for the programs that the extractor accepts |

</details>

## Open questions

- **Which components would enable the most new applications?** [ADR-34](decisions/adr-34-program-library.md) records the initial priorities. Experience with new clients may change them.
- **Which data types do authors need to define?** Feijoa currently offers a fixed set of built-in types. The [ordered map](experiments/m12-12-ordered-maps.md#why-a-b-tree-of-lists) uses a tree of fixed depth. Trees of arbitrary depth and syntax trees remain motivating cases.
- **How far can certification extend into a running service?** The current [services](../examples/services/README.md) process a list of requests. The [design for I/O](design/programs-with-effects.md) separates the state machine from a short loop. Crashes, timing and concurrent clients remain open issues.
- **What performance guarantees are practical?** Feijoa supports [proofs of step bounds](guide.md#proving-what-a-program-costs). Translating those bounds into guarantees about elapsed time or memory use remains an open problem.

## Project scope and history

The [project plan](../PLAN.md) describes current work and the [capability map](capability-map.md) records known limitations. The project tests design choices in [small experiments](pocs.md), records the evidence in [decision records](decisions.md) and aims to [minimize assumptions](decisions.md#adr-05-lean-axiom-policy). Protection against [forged local files](decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal) and [text-editor features](decisions/adr-26-no-editor-features.md) are outside its scope.

An [earlier version](https://github.com/d2b4/feijoa/blob/9863d65/docs/vision.md) set the scope of version 1. The sponsor's guidance addressed coding agents as authors (2026-12-25), the experiment and the future of Quince (2026-12-26), and reusable components and efficiency proofs (2026-12-30). On 2027-01-01 the sponsor clarified that the research question concerns the full range of programming and the tools and libraries that could make certification practical. The sponsor also suggested studying whether agents can identify productive research questions by examining their own work.
