# 2026-12-31 — What Kinds of Defects Feijoa Has Had, and Bounds from Generated Counts (ADR-40)

- **Question:** which kinds of defect would proofs have prevented, and can the cost of our own functions be proved without writing them twice?
- **Change:** `tools/CountSteps.lean`, `Feijoa/Cost/Steps.lean`, the gates `cost_coverage_test` and `proof_coverage_test`, and the [map](../design/proof-coverage.md).

## The defects

One agent read the titles of the 281 issues up to #667 that are not pull requests, and gave each defect in what `feijoa` does one class. Defects `D1` to `D12` that have no issue of their own are not counted, and neither are defects of the gates, the documents, the build, the agents' Python tools and the editor features that are gone. A title does not always show the cause, so a few may be in the wrong class.

| Class | Issues |
| --- | --- |
| Refuses correct input (41) | 4, 5, 7, 8, 20, 35, 38, 50, 146, 156, 157, 174, 177, 221, 236, 252, 375, 395, 398, 404, 408, 410, 427, 428, 432, 471, 473, 494, 508, 517, 544, 554, 555, 566, 588, 589, 618, 647, 648, 656, 658 |
| Takes far too long (32) | 2, 3, 18, 97, 98, 136, 152, 249, 258, 301, 409, 412, 493, 503, 568, 586, 592, 593, 599, 603, 615, 616, 617, 620, 623, 629, 631, 632, 636, 660, 661, 664 |
| Runs out of fuel or stack (8) | 21, 261, 594, 595, 613, 627, 635, 640 |
| Wrong result (5) | 16, 93, 155, 230, 407 |
| More than one reading accepted (4) | 154, 225, 231, 235 |
| Printed Lean does not compile (2) | 562, 591 |
| Message without place or cause (11) | 94, 103, 107, 131, 132, 185, 211, 290, 564, 646, 652 |

While looking, the agent found one more of the second class: a refused body under nested annotations takes time that doubles with each (#668).

## The counts

- **Shape of the work:** `count_steps` reads the definition that Lean keeps from before it compiles recursion. It handled the 10 functions of shifting and substitution, 60 to 70 cases each, without a change to them. Before a `let` was kept as a `let` in the count, one that is used twice was counted twice. The test `shared` is about that.
- **Equation lemmas are no use here.** For a function with 60 cases, Lean's `simp` ran out of heartbeats while it made them. `unfold_steps` evaluates the call instead. All of `Feijoa/Cost/Steps.lean` checks in about 10 s.
- **Do the bounds fail when a function does more work?** Three changes, each on a copy, none of which changes what the function returns. In `Tm.shiftDT` and in `Tm.tsubstFastAt`, the case of an application walks one of its arguments a second time and ignores the result. In `shiftTerm`, the term is shifted by nothing before it is shifted. The file of bounds stops compiling each time. ADR-25 named a second walk in such a case of `tsubstFastAt` as one that passed every gate.
- **Proofs:** the nine new theorems print `[propext, Quot.sound]`.
- **Audit:** 553 of our recursive functions can be reached from `main` without a bound.
