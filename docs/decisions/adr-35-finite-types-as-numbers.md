# ADR-35: An element of a finite type runs as its number

- **Status:** Working decision, 2026-12-30. The project's agents decided it on the merits, in the pull request that adds the [proposal](../design/finite-types-in-programs.md). Rule 4 is built ([how](../design/extraction.md#deeply-nested-programs-617-632-661)), the others are not.
- **Decision:**
  1. The extractor recognizes `Fin i`, the type defined by recursion with `Empty` for 0 and `Sum (Fin k) Unit` for `succ k`, by its definition. An element runs as its number, counted from 0.
  2. Types, elements of `Empty`, and proofs whose type is computed by recursion are left out of the program.
  3. Passes over the extracted program turn recursions over `Fin n` into loops.
  4. The extractor remembers what it could not translate, and does not try it again. It does not limit the number of attempts. The value of a `let` or an argument is translated after the body, and not at all if the body is evaluated with it. So a few programs are extracted that were refused before.
  5. The first two rules apply only to files without an `axiom`, also under `--allow-erased-assumptions`. What the type of an extracted definition itself may be does not change.
- **Replaces** the recommendation of [#410](../design/extraction.md#empty-refutations-and-decisions-410) to refuse a program that eliminates an element of `Empty` into data. The library's functions on `Fin n` need that case for `n = 0`. The two reasons for the refusal are met by rule 5 and by the consistency theorem. The theorems about extraction get no new hypothesis, so the question that #410 leaves to the owner does not arise.
- **Rationale:** `Fin n` is the usual index for sums and searches, and today a program over it is refused if `n` is an input, or grows with the square of `n`. Idris 2, Lean and MathComp also run such an element as a number. In a trial, a sum with `n` as an input takes the time of an ordinary loop, and searches take 4 to 8 times an ordinary program's time at 10,000. Without the passes they miss that by far. For rule 4: a chain of 12 plain functions around such a program takes 18 s to extract, or over 20 s to refuse, and 0.03 s with the list of failures. A limit in place of the list would refuse some programs that are extracted today.
- **Consequences:**
  - The theorems about extraction keep their text, but the relation that they are stated with changes: it gets a case for `Fin n`, and drops the proofs of rule 2. The pull requests for rules 1 and 2 each list a changed statement.
  - The proofs of extraction import the model of the rules, for its consistency theorem. The extractor's code does not.
  - The extractor has a special case for one definable type.
  - Other types that are stuck on a recursion stay refused.
- **Alternatives:** for rule 4, a limit on failed attempts. For the rest, a second program for each one, an untyped run-time value, numbering as Idris does, a library type of numbers with proofs, a built-in type, and representations declared by the author. The proposal [weighs each](../design/finite-types-in-programs.md#the-alternatives).
- **Revisit if:** the proofs for the new run-time type take much more than those for an existing one; authors need other families computed by recursion; or the library's `Fin` changes its definition.
