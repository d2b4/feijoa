# Vision

Could coding agents make certified programming practical across the full range of software development? What tools and libraries would that require?

An agent that implements a feature could also help formalize its requirements, prove that the implementation meets them and maintain the proof as the software evolves. If agents can do this reliably and at modest additional cost, certification could become a routine part of programming.

Feijoa is an experimental environment for studying this possibility. Agents build applications using a proof assistant, a program extractor and a shared library of verified components. The difficulties they encounter guide the development of all three. The examples so far are small. How far the approach extends to larger systems and other kinds of software remains open.

## Who writes and who reads

Coding agents write most of Feijoa's code and proofs. The [incremental server](design/agent-tooling.md) lets an agent inspect a proof goal, try a step and check the result after each edit. The checker reports the axioms each theorem depends on.

The checker can establish that a proof is valid. Judging whether the specification captures the intended behavior requires an understanding of the application. For example, a [ledger](../examples/finite_maps/README.md) that ignores every transfer conserves money. Feijoa's ledger also has a proof that each account balance agrees with a reference model. Human review can then focus on the rules for transfers in that model and the assumptions behind the proof.

## What agents need from the environment

The [Vero benchmark](bibliography.md#vero-2026) (§4.2, Figure 7) found that coding agents working in Lean failed more often on specifications that called the same operation repeatedly.

Feijoa's [job queue and rate limiter](experiments/m12-14-small-service.md#what-the-proofs-cover) illustrate how a library can help. Each service has a simple reference model. The agent relates the state of the implementation to the state of the model and proves that the relation holds initially. It then proves that a single request produces the same reply in both systems and preserves the relation. The library theorem [`same_run`](../lib/Programs/Service.fj) extends that result to every finite sequence of requests.

When an agent repeats a proof like this from first principles, the cause matters. Is a general theorem missing? Could the agent find it? Did the checker's diagnostics explain why an attempt to apply it failed? The answers help distinguish a gap in the library from a problem with the tools.

The [finite map experiment](experiments/m12-10-finite-maps.md#the-client-written-by-someone-else) exposed a gap in the library. An agent writing the ledger needed to separate one account's balance from the sum of all the others. The argument applies to any map key. A fact the agent first proved for the ledger is now available to every client of the map interface as [`map_total_split`](../lib/Programs/FiniteMap.fj).

## What would count as progress?

A useful test is whether agents can extend the range of programs they certify while keeping the cost of development and review manageable. Three comparisons could help distinguish the contributions of the agent, the tools and the library.

- **The cost of certification.** Give agents the same requirements and acceptance tests. Ask one group to deliver a working program and the other to supply a formal specification and proof as well. Compare completion rates, computing costs and human review time. Independent reviewers would assess which requirements the specifications actually cover.
- **The contribution of the environment.** Ask agents to implement and verify a third service against a common specification. Vary access to the library's proofs about sequences, then hold the library fixed and vary the feedback available from the checker. Which changes help agents finish within a given budget?
- **The cost of change.** In their study of seL4, [Andronick et al.](bibliography.md#andronick-et-al-2012) (§IV.D) found that changes to interfaces or invariants could require substantially more proof work than local implementation changes. A similar comparison for the ledger could measure the effort to replace the underlying map and the effort to introduce a transfer fee. The latter requires a decision about who receives the fee and when a transfer can proceed.

These proposed comparisons would need to cover a range of tasks, from writing short scripts to maintaining long-lived services. The resulting programs would also need to perform adequately on realistic workloads.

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

An [earlier version](https://github.com/d2b4/feijoa/blob/9863d65/docs/vision.md) set the scope of version 1. The sponsor's guidance addressed coding agents as authors (2026-12-25), the experiment and the future of Quince (2026-12-26), and reusable components and efficiency proofs (2026-12-30). On 2027-01-01 the sponsor clarified that the research question concerns the full range of programming and the tools and libraries that could make certification practical.
