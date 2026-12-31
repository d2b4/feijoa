# ADR-34: Data structures for programs come as an interface with laws

- **Status:** Working decision, 2026-12-30. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/program-library.md). The first entry, [finite maps](../experiments/m12-10-finite-maps.md), was built on the same day and needed no change to this decision.
- **Decision:**
  1. A data structure in the [library of programming constructs](../vision.md#the-libraries) is a `structure` that holds its operations and one law for each. Programs and theorems that use it take the structure as an argument.
  2. It enters the library with two implementations, one of them the simplest that satisfies the laws; two clients that see only the laws, one of them written by someone else; a deliberately wrong implementation that the laws reject; and a theorem that does not mention the interface's own tests.
  3. Each entry has a test of how its running time grows, or a proof of its cost.
  4. Programs call the operations of an implementation. Equality of types by univalence is for statements and proofs.
  5. The first entries are, in order: fast division, which the extractor should provide for `nat_div` as it stands ([issue 586](https://github.com/d2b4/feijoa/issues/586)); tables and maps without order; maps that keep keys in order; checkers of answers that another program found; a queue; message formats; sorting. The first three rest on a sample and the others on judgment. Whoever takes the next one may change the order and gives the reason there. The vision's question about what comes first stays open.
- **Rationale:** The verified container libraries that the proposal compares all let clients reason from a simple model of the data. The Isabelle Collections Framework goes furthest, and its clients keep their proofs when the implementation changes. In a trial, the first laws for a table allowed a table that ignores every change, and two clients were proved without noticing. The first map had the same gap, which another agent's client exposed. A proved table also took almost twice as long for each further change. Division and look-up come first because they stop 21 of 43 modules in [a sample](../bibliography.md#vero-2026) taken from real repositories, and 17 when a second agent sorted it.
- **Consequences:**
  - Clients and theorems carry an argument for each data structure.
  - Changing a law means changing every implementation.
  - The interface for maps does not ask that maps with the same look-ups are equal. A stronger interface can.
  - Operations on numbers need no interface, because one implementation is enough. The same holds for [matrices](../design/program-library.md#matrices-are-lists-of-rows) until a second way to hold them is of use (2026-12-31).
  - [ADR-18](../decisions.md#adr-18-no-ml-style-modules-or-functors-for-now) stands. The trial met none of the three findings that would reopen modules.
- **Alternatives:** one concrete type with lemmas, as in Lean's library; modules; moving clients by transport; a refinement tool; adding programs with no common form. The [proposal](../design/program-library.md#alternatives) weighs each.
- **Revisit if:** a client has to know which implementation it uses, statements that use several interfaces become hard to read, or authors of real programs are stopped by something other than the first entries.
