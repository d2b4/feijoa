# ADR-42: The extractor's search keeps one table of failures, and has a proved bound

- **Status:** Working decision, 2026-12-31. The project's agents decided it on the merits, in the pull request that adds the [design note](../design/extraction-search.md) and the code. The sponsor had asked for proofs of efficiency in place of repairs after each slowdown, and whether to use the theory of algorithms and not only a count of steps. The sponsor has not reviewed the decision itself.
- **Decision:** This applies point 3 of [ADR-41](adr-41-checker-cost.md) to the extractor.
  1. **The search is treated as a known problem:** backtracking with ordered choices, with a table of the answers. The model is packrat parsing.
  2. **One table of failures** goes through the whole search. A failure stays in it even if something around it is translated in the end.
  3. **A lookup reads fewer than 65,536 nodes.** Larger terms are not remembered.
  4. **After 1,000 failures that added nothing to the table, extraction ends** with `EXTRACT_GAVE_UP`.
  5. **The bounds are proved about the code that runs:** how many terms the whole search asks for, that no term is in the table twice, how many failures the table can miss, and what a lookup costs, whatever the size of the term.
- **Changes rule 4 of [ADR-35](adr-35-finite-types-as-numbers.md),** which said that the extractor does not limit the number of attempts. Its reason was that a limit in place of the list of failures would refuse programs that are extracted today. That reason does not stand against this limit, which is beside the list and not in its place. It counts only failures that added nothing to the table, and none of the 337 programs in `lib/` and `examples/` has one, so none is refused. In exchange, the whole search has a proved bound. Without a limit, such failures could still double the work at each level.
- **Rationale:** Four times, nested programs or lookups took far longer than they should, and each repair was tested only on the programs that had shown the defect. The last one (#703) was an exponential case that no test had, in code whose single functions all had a bound on their steps. What was missing was a bound on the search.
- **Consequences:**
  - A new way to translate a term, or a new place that tries again, makes the proof of `lowerTm_asked_le` fail until its questions are counted.
  - The bound is in the size of the result, the largest translated part and the number of different failures. It says nothing about evaluating the user's program, and nothing about a result that is larger than it has to be (#636, #664).
  - The translated programs stay the same. A program is refused with the new code only after 1,000 failures that added nothing to the table: terms of 65,536 nodes or more, and terms that already failed inside their own attempt.
- **Alternatives:** failures carried in the errors as before, a table that also has the answers that worked, a hash stored in each term, a comparison of shared parts by address, and a plain limit on attempts. The design note [weighs each](../design/extraction-search.md#the-alternatives).
- **Revisit if:** a program is refused with `EXTRACT_GAVE_UP`, or one spends most of its time on parts that are thrown away. The table should then have the answers that worked too.
