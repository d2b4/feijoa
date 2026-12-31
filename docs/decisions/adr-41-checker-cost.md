# ADR-41: A checked search follows recorded choices, and a pass bounds the size of what it builds

- **Status:** Working decision, 2026-12-31. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/checker-cost.md). The sponsor had asked how to prove that Feijoa's code is efficient, and whether users' programs need the same approach. The sponsor has not reviewed the decision itself. Nothing in the checker has changed yet.
- **Decision:** This adds to [ADR-40](adr-40-prefer-proofs.md), which stands.
  1. **Functions that walk their input** have a bound on their steps that shows its degree.
  2. **A pass that builds a term** also has a polynomial bound on the size of the result, in the size of the source. A bound for one step does not count, unless it is the sum of the parts plus a constant.
  3. **A checked search follows a record** of the choices, which the untrusted part writes. Where nobody has chosen before, a search keeps a table, with proofs that its yes and its no are right, that there are few questions, and that each is cheap. A search without a polynomial bound falls under the next point.
  4. **Evaluation and the comparison of terms** claim no bound in the size of the input. They claim that no work is repeated and that one step costs little, and their growth is tested on generated families.
  5. **Users' programs** keep [ADR-33](adr-33-program-cost.md): the same method, a count that Feijoa generates and a bound in the size of the input. The count is made on the extracted program and the proof is in Feijoa.
- **Rationale:** Of 29 recorded slowdowns in Feijoa's own code, a bound on steps would have ruled out 9 to 14. Seven were terms that doubled in size. A model in Lean proves that functions with linear bounds can make an exponential program. In a trial with the matcher's real functions, a body with 10 `let`s takes 17,701 comparisons today, 2,874 with a table and 42 with a record, with the same answer.
- **Consequences:**
  - Generated growth tests for each pass come first (#521), since they found four new defects.
  - #668 and #673 are repaired together with records, and are the test of this design. Core files then hold the record, and completeness of the matcher is stated for a right record. This answers parts of questions 5 and 6 of the [specification](../design/specification.md#open-questions), which says so there. Until then the matcher and its theorems stay as they are.
  - The copied `let` (#680) and the comparison of terms (#677) each need their own proposal.
- **Alternatives:** ADR-40 alone, a table in the matcher or everywhere, records for the comparison of terms, a limit on steps, counting compiled code, types with credits, a general engine for inference rules, and a checker written in Feijoa. The proposal [weighs each](../design/checker-cost.md#alternatives).
- **Revisit if:** a slowdown reaches `main` in a function that has these bounds; the elaborator cannot write the records, or they make core files much larger; or Lean gets a formal meaning for its compiled code, which would let both counts be made on what runs.
