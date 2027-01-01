# ADR-45: Each phase has one bound, new recursive functions have a proved bound, and the list of gaps only shrinks

- **Status:** Working decision, 2026-12-31. The project's agents decided it on the merits, in the pull request that adds [the rule](../design/checker-cost.md#the-rule). The sponsor had asked for proofs of efficiency instead of repairs one by one, after #655 made extraction slower, and whether the theory of algorithms fits better than counting steps. The sponsor has not reviewed the decision itself. It changes the gate and nothing in the program.
- **Decision:** This tightens [ADR-40](adr-40-prefer-proofs.md) and [ADR-41](adr-41-checker-cost.md), which otherwise stand.
  1. **A phase or a search is described as an algorithm first:** the standard problem, the best known algorithm and its cost with a source, and what Feijoa does. [The table](../design/checker-cost.md#the-phases) has the five phases.
  2. **Each phase has one theorem** that bounds all its steps, or an issue for it, in `scripts/gates/cost_phases.txt`.
  3. **A new or changed recursive function has a proved bound.** The list of those without one, `cost_gaps.txt`, only gets shorter, and is in the order of work.
  4. **For terms that evaluation and extraction build, the size written out does not count.** The bound uses the stored size, a height, a length, a number of variables or a fixed limit. Up to core the size written out stays the measure, as ADR-41 has it.
  5. **An exception** is a line in `cost_exceptions.txt` with its reason, and each approval names it and says that it accepts it. This is a step for reviewers; it changes neither how many approvals a merge needs nor whose.
  6. **A change for speed proves that no answer is lost,** against the old version, which stays in the tests. `FeijoaTests/StuckCompositions.lean` is the model. If that is out of reach, the pull request says so and compares both on generated input.
- **Rationale:** #655 passed the gate of ADR-40 with bounds in the size written out, and with eight functions added to the list of gaps. `Tm.size_not_bounded_by_stored` proves that such a bound allows exponential time in what is stored. Run on that change, the new gate refuses 22 functions, with the slow ones among them. Reading the extractor as a search with a table then showed a defect that no slow program had shown (#703).
- **Consequences:**
  - A change to a function without a bound now needs the bound or an exception. This makes such changes dearer, and gives the list a reason to shrink.
  - Five theorems are owed: #737, #681, #685, #730 and #736 name what stands in the way or what is missing for each phase. Checking also needs a bound for the comparison in the sizes that are stored (#752).
  - A new version of Lean changes the fingerprints. `scripts/gates/cost_coverage.sh --new-lean` then writes the list again, and `cost_list.py` refuses functions that were not on it. A function that changed in the same pull request would go unseen, so such a pull request changes nothing else.
  - The check that the list gets no new line needs git and can't be a Bazel test. `verify.yml` therefore runs `scripts/verify.sh`, and `bazel test //...` alone is no longer every check.
- **Alternatives:**
  - *Bounds for single functions only,* as before. They can all hold while a phase is slow.
  - *The stored size everywhere.* Core is written to files and read whole, so there the size written out is what the next step pays.
  - *No exceptions.* Evaluation has no useful bound, so the gate could not be met.
  - *Refuse only new functions.* Then a search could be added inside a function that is on the list.
  - *Limits on time or steps in tests only.* They see the inputs that somebody thought of.
- **Revisit if:** a slowdown reaches `main` with this gate green and a phase theorem in place; or most pull requests need exceptions, which would mean that the fingerprints ask too much.
