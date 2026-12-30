# ADR-35: An element of a finite type runs as its number

- **Status:** Working decision, 2026-12-30. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/finite-types-in-programs.md). Nothing is built yet.
- **Decision:**
  1. The extractor recognizes `Fin i`, the type defined by recursion with `Empty` for 0 and `Sum (Fin k) Unit` for `succ k`, by its definition. An element runs as its number, counted from 0.
  2. Types, elements of `Empty`, and proofs whose type is computed by recursion are left out of the program.
  3. Passes over the extracted program turn recursions over `Fin n` into loops.
  4. An extraction error says which variables' values could repair it, and a second attempt is made only then.
  5. The first two rules apply only to files without an `axiom`. What the type of an extracted definition itself may be does not change, and neither do the theorems about extraction.
- **Rationale:** `Fin n` is the usual index for sums and searches, and today a program over it is refused if `n` is an input, or grows with the square of `n`. Idris 2, Lean and MathComp also run such an element as a number. In a trial, a sum with `n` as an input takes the time of an ordinary loop, and searches take 4 to 8 times an ordinary program's time at 10,000. Without the passes they miss that by far.
- **Consequences:**
  - The proofs of extraction import the model of the rules, for its consistency theorem. The extractor's code does not.
  - The extractor has a special case for one definable type.
  - Other types that are stuck on a recursion stay refused.
- **Alternatives:** a second program for each one, an untyped run-time value, numbering as Idris does, a library type of numbers with proofs, a built-in type, and representations declared by the author. The proposal [weighs each](../design/finite-types-in-programs.md#the-alternatives).
- **Revisit if:** the proofs for the new run-time type take much more than those for an existing one; authors need other families computed by recursion; or the library's `Fin` changes its definition.
