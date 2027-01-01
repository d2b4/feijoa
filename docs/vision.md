# Vision

Feijoa investigates whether coding agents can build and maintain practical certified programs at scale.

A coding agent can write a program, attempt to prove that it meets a specification, and use feedback from a proof assistant to revise the implementation or the proof. Once the proof checks, another agent can rely on the theorem without reconstructing the argument. The specification and its assumptions remain open to review.

In this ongoing experiment, agents develop a shared library of verified components and use it to build applications. The working hypothesis is that the effort invested in one application can reduce the cost of certifying the next. The first examples demonstrate proof reuse on a small scale. Its effect on the cost of development remains an open question.

## How one program can help the next

In the [finite map experiment](experiments/m12-10-finite-maps.md#the-client-written-by-someone-else), an agent wrote a ledger against a map interface developed by another agent. To prove that transfers conserve money, the agent needed to separate one account's balance from the sum of all the others. The argument generalizes to any map key. It now appears in the library as [`map_total_split`](../lib/Programs/FiniteMap.fj).

A library can also capture a recurring pattern of reasoning. In the [Vero benchmark](bibliography.md#vero-2026) (§4.2, Figure 7), coding agents working in Lean failed more often on specifications that called the same operation repeatedly.

Feijoa's [job queue and rate limiter](experiments/m12-14-small-service.md#what-the-proofs-cover) illustrate one way to address this difficulty. Each service has a simple reference model. For each service, the author defines a relation between the two states and proves that it holds initially. The remaining task is to show that each request produces the same reply in both systems and preserves the relation. The library theorem [`same_run`](../lib/Programs/Service.fj) extends that result to every finite sequence of requests.

## What would count as progress?

One experiment would ask independent agents to implement and verify a third service against a common specification. One group would have the library's proofs about sequences. The other would have only the underlying definitions. How often could each group finish within the same time budget? Could agents with access to the theorem find and apply it without a hint?

Maintenance poses a different test. In their study of seL4, [Andronick et al.](bibliography.md#andronick-et-al-2012) (§IV.D) found that changes to interfaces or invariants could require substantially more proof work than local changes to an implementation. Two changes to the ledger illustrate the distinction.

- **Replace the map.** The existing proofs apply to any implementation that satisfies the interface. An agent should be able to change the representation without revisiting the argument about transfers.
- **Introduce a transfer fee.** The specification must say who receives the fee and when a transfer can proceed. Which proofs still apply, which need revision, and how much of that work can another agent carry out?

These proposed tests would need to extend to larger applications. A useful evaluation would track the human guidance required, the time spent on proof repair and the performance of the resulting programs on realistic workloads.

## Who writes and who reads

Coding agents write most of the code and proofs. The [incremental server](design/agent-tooling.md) gives an agent rapid feedback as it edits a definition or tries a proof. The checker verifies the resulting terms and reports the axioms each theorem depends on.

Human review focuses on whether the definitions, assumptions and theorem statements capture the intended behavior. A ledger that ignores every transfer conserves money. A second [ledger theorem](../examples/finite_maps/README.md), `ledger_balance`, requires the balance of every account to agree with the reference model. The model itself still needs review, especially when the rules for a transfer change.

## The libraries

The [certified programming library](design/program-library.md) provides interfaces, implementations and proofs for data structures and algorithms. Applications exercise those interfaces in different combinations, from [booking systems](experiments/m12-12-ordered-maps.md) to [certificate checkers](../examples/checkers/README.md). A missing law, a proof that several clients repeat, or a program that runs too slowly can all motivate a change to the library.

The [mathematics library](../lib/README.md) has a longer-term goal of replacing Quince, a Rocq library based on Coq-HoTT. Quince remains the reference for ported results. The [porting ledger](../lib/LEDGER.md) records the source file and commit for each port.

### Homotopy type theory in the library

Homotopy type theory (HoTT) gives library authors flexibility in how they state and prove results. Under the [library design](decisions/adr-34-program-library.md), authors use univalence primarily to relate equivalent representations in proofs. Programs call the operations of the chosen implementation directly.

The mathematical model can also differ from the representation used at runtime. For example, [`FiniteSubset.fj`](../lib/Combinatorics/FiniteSubset.fj) describes equivalence classes using a quotient type. The program counts the first occurrence of each class. The proof identifies that count with the cardinality of the quotient, which the program never needs to construct.

The [HoTT Book](bibliography.md#hott-book-2013) gives the mathematical background. [Angiuli et al.](bibliography.md#angiuli-cavallo-mörtberg-and-zeuner-2021) illustrate representation independence with finite multisets in Example 5.5.

## Why build a new system

Feijoa brings together a proof assistant for Cartesian cubical type theory, a program extractor and a shared library. Developing them together makes it possible to follow a problem in an application back to the library interface, the proof tools or the way a program runs after extraction.

Feijoa's [type checker](design/correctness.md) and [extractor](design/extraction.md) have correctness proofs in Lean 4. For definitions the extractor accepts, the extraction proof relates the checked definition to the intermediate program (`CoreIR`) on inputs that meet the source preconditions. The proof stops at `CoreIR`. Compiling a standalone executable also requires trust in the Lean source printer and native toolchain.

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

An [earlier version](https://github.com/d2b4/feijoa/blob/9863d65/docs/vision.md) set the scope of version 1. The current direction reflects the sponsor's guidance on coding agents as authors (2026-12-25), the experiment and the future of Quince (2026-12-26), and reusable components and efficiency proofs (2026-12-30).
