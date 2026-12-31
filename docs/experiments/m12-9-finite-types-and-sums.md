# `M12.9`: finite types and finite sums

- **Date:** 2026-12-30. **Commits:** step 1 is #597 and step 2 is #621. Step 3 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. [Programs.fj](m12-9-finite-sums/Programs.fj) holds the programs of §4. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 10, and issue #585. **Earlier stage:** [M12.8](m12-8-loop-spaces-homotopy-groups.md).

## Result

The stage is complete, and no stop condition was met.

- **A defect to fix first: programs over `Fin n` are slow.** Written as `fsum` over `Fin n`, the sum of the first 1,000 squares takes about 2.7 s and 0.7 GB, and the cost grows with the square of `n`, where an ordinary loop's grows with `n`. With `n` an input the extractor refuses the program (#589). With a number in the source it unrolls the recursion and writes the type `Fin k` out at every step, so that this program is 45 MB of text (#615). Finding two equal values in a sequence of 31 elements of `Fin 30` takes 26 s and 2.1 GB, all of it in the extractor, which evaluates the recursion while it compiles. [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) decides the repair: an element of `Fin n` runs as its number, and such a recursion compiles to a loop. [Its proposal](../design/finite-types-in-programs.md) compares how Idris 2, Lean, Rocq and Agda run finite types, and has a trial. Since 2026-12-31 it is [built](../design/extraction.md#recursions-over-the-numbers-below-n-615), so the times here are from before it. The way round for sums is `sum_range`, a plain loop with a proof that it gives the same sum. It adds a million terms in under a second (§4).
- **What is proved:** finite types are closed under sums, products, functions, sigma types, automorphisms, decidable subsets and quotients by decidable equivalence relations, with their cardinalities. Finite types have choice, an injection or surjection between them compares their cardinalities, and a sequence in a finite type repeats a value. The sum of a family over a finite type in a commutative monoid does not depend on an enumeration (`fsum`, in [lib/Combinatorics/FiniteSum.fj](../../lib/Combinatorics/FiniteSum.fj)). It has the laws of finite sums, over sums and products of types, in rings and in ordered rings.
- **What it assumes:** nothing. No declaration has an axiom.
- **What computes:** cardinalities, and sums over a range of any length (§4).
- **What it makes possible:** when the stage was chosen, 1,349 of the Quince files not yet ported used `Combinatorics/FiniteSum`, directly or through other files. Linear algebra, probability and counting are among them.
- **Lines:** 1,952 Rocq lines became 2,138 Feijoa lines, **1.10** Feijoa lines per Rocq line (1.43 in `M12.8`). Another 366 lines are modules written for Feijoa.
- **Feijoa changes:** none were needed. **Defects:** nothing false was accepted. Two refusals of something right were found, #588 in the kernel and #589 in the extractor (§5), a slow representation, #615 (§4), a refusal that takes exponential time, #617, a goal pass that makes the library build refuse a correct module, #618, and an extractor pass that makes some searches three to four times slower to compile, #631.

## 1. What was ported, and what was not

Issue #585 counts 19 Quince files with content, all ported. Four more, `Hierarchy/FinSets`, `Hierarchy/ListTheory`, `Combinatorics/NatDivision` and `Combinatorics/FiniteTypes`, only re-export others. Feijoa has no re-export, so they have no module.

Two definitions differ from Quince on purpose:

- **Cardinalities are arithmetic.** `fcard (X * Y)` is `mul (fcard X) (fcard Y)` by computation, and so for sums, functions, automorphisms and sigma types. The number of classes of a quotient is counted by a search. Quince reads each of them off a truncated equivalence.
- **Modalities are two cases.** Quince's `Hierarchy/Projective` is about any modality and uses two of them. `Foundations.TruncModality` has these two, `purely` and `Tr n`.

## 2. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, which includes the parts of a structure.

| Step | Module | Rocq | Feijoa | Ratio | Decls | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | `Hierarchy.FinNat` | 153 | 137 | 0.90 | 25 | 0.8 |
| 1 | `Combinatorics.FiniteType` | 115 | 107 | 0.93 | 32 | 1.0 |
| 1 | `Hierarchy.Projective` | 144 | 144 | 1.00 | 28 | 1.7 |
| 1 | `Combinatorics.FiniteDecidable` | 78 | 81 | 1.04 | 13 | 2.8 |
| 1 | `Combinatorics.FiniteClosure` | 134 | 139 | 1.04 | 22 | 9.4 |
| 1 | `Combinatorics.FiniteSigma` | 94 | 109 | 1.16 | 21 | 5.7 |
| 2 | `Combinatorics.FiniteSubset` | 136 | 251 | 1.85 | 24 | 9.9 |
| 2 | `Combinatorics.FiniteInjSurj` | 124 | 125 | 1.01 | 9 | 26.2 |
| 2 | `Hierarchy.LatticeOrder` | 112 | 58 | 0.52 | 19 | 0.9 |
| 2 | `Hierarchy.BoundedLattice` | 58 | 52 | 0.90 | 18 | 1.4 |
| 2 | `Hierarchy.Complement` | 32 | 39 | 1.22 | 9 | 5.6 |
| 2 | `Hierarchy.DistributiveLattice` | 81 | 77 | 0.95 | 15 | 4.6 |
| 3 | `Hierarchy.ConditionallyConstant` | 109 | 67 | 0.61 | 25 | 0.7 |
| 3 | `Hierarchy.MerelyRecHSet` | 66 | 49 | 0.74 | 10 | 0.7 |
| 3 | `Combinatorics.ListSum` | 86 | 88 | 1.02 | 15 | 1.6 |
| 3 | `Combinatorics.FinSumPermute` | 54 | 76 | 1.41 | 6 | 127.1 |
| 3 | `Combinatorics.FiniteSum` | 138 | 172 | 1.25 | 22 | 42.3 |
| 3 | `Combinatorics.FiniteSumRing` | 111 | 152 | 1.37 | 18 | 40.3 |
| 3 | `Combinatorics.FiniteSumTypes` | 127 | 215 | 1.69 | 21 | 151.7 |
| | **Ported (19 files)** | **1952** | **2138** | **1.10** | **352** | |
| 1| `Foundations.Equivalences` | | 231 | | 40 | 1.5 |
| 1| `Foundations.TruncModality` | | 71 | | 13 | 0.5 |
| 2| `Foundations.QuotientPaths` | | 64 | | 9 | 1.9 |
| | **Written for Feijoa (3 files)** | | **366** | | **62** | |

`FinSumPermute` and `FiniteSumTypes` take the longest for each declaration, 0.8 s and 3.2 s for the whole file. In `FinSumPermute`, 0.7 s goes to elaborating one lemma, `sum_fin_transpose_last_with`.

## 3. Stop conditions

| Condition | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.10; highest file 1.85 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 19 | no |
| Library gate time | > 10 min | 90 s for 183 modules, with a build running beside it (70 s for 169 after step 1) | no |
| A statement a reviewer cannot classify against its Quince original | any | none; one review found four ledger rows that left out a difference (#621) | no |
| The same step failed three times for the same reason | any | none | no |

## 4. Programs

Each line is one run of `feijoa extract --run` on [Programs.fj](m12-9-finite-sums/Programs.fj). Every run also spends about 4.7 s on checking the imports from source, which the times leave out.

| Program | Result | Time |
| --- | ---: | ---: |
| Cardinality of `Fin 3000 * Fin 4000` | 12000000 | < 1 s |
| Number of automorphisms of `Fin 20` | 2432902008176640000 | < 1 s |
| Sum of the squares below 1,000,000, as `sum_range`, with the length an input | 333332833333500000 | < 1 s |
| The same below 100, as `fsum` over `Fin 100` | 328350 | < 1 s |
| The same below 300, as `fsum` over `Fin 300` | refused, `OUT_OF_FUEL` | |
| The same below 1,000, as `fsum` over `Fin 1000`, with `--fuel 100000000` | 332833500 | 2.7 s, 0.7 GB |
| The same as `fsum` over `Fin n`, with `n` an input | refused, `LIVE_CUBICAL_OP` (#589) | |
| A place where the sequence 0, 1, …, 9, 0, 1, … in `Fin 10` repeats | 0 | < 1 s |
| The same in `Fin 30` | 0 | 26 s, 2.1 GB |
| Number of classes of the finest relation on `Fin 100` | 100 | < 1 s |
| Number of classes of the full relation on `Fin 400`, with a larger `--fuel`, measured in the review of #621 | 1 | 28 s, 6.7 GB |

**State with `fsum`, run with `sum_range`.** `fsum` has the laws, and does not depend on an order of the terms. It is a poor program: `Fin n` is a type computed from `n`, and extraction has no representation for a type computed from an input. `sum_range` is measured to run in time linear in the length. That is not proved: Feijoa has no way yet to prove what a program costs, and [the design for one](../design/program-cost.md) is adopted but not built. `fsum_fin_range` proves that they are equal, for any function of the index, so a program can be written with the second and specified with the first; `squares_agree` in the file is an example. This is a way round. Two defects stay open. #589 is the refusal when `n` is an input. #615 is the cost when `n` is a number in the source: a sum over `Fin n` takes time and memory quadratic in `n`, as the row for 1,000 shows, because the extractor unrolls the recursion and writes the type `Fin k` out at every step. Both need a representation of `Fin n` at run time. The proposal in [#625](https://github.com/d2b4/feijoa/pull/625) decides them together, with the number as the representation, as Idris 2, Lean and Rocq with MathComp have it. It was in review when this report was written, and a stage of programs over finite types should come after it.

**One cause was in the library and is fixed.** The function from `Fin n` to numbers was defined at `Fin 0` by `emptyRec`, which the extractor refuses when the result is data. So even `fsum` over `Fin 3` was refused. The three functions that did this now give 0 there (#597).

**Two proofs were too slow to run, and are now searches.** The first versions of step 2 followed Quince: to decide whether a value is in the image of a map, they counted its fibre, which builds an equivalence with some `Fin k` for each question. The proofs checked, and an example of size 1 computed. At size 10, finding two equal values took 27 s and 1 GB. Counting the classes of a relation was refused, after 32 s for 10 points and with no answer after 280 s for 20 (#617). Both now search `Fin n` directly, and the statements are the same. This cost 54 lines, and the two files also check two to three times faster. Only running the programs at larger sizes showed it.

**A repair elsewhere made one of them slow again.** #606 landed while step 2 was in review. It makes most programs faster, but its last pass took three to four times as long to compile the count of classes (#631). Measuring the programs again after merging `main` showed it, and no test would have. The count now adds 0 or 1 to the recursive result instead of matching around it, which the pass handles in the time from before.

## 5. What the stage showed

- **What slowed the work most was finding the place of an error.** The kernel's `TYPE_MISMATCH` gives neither the two types nor a place in the proof, and `UNSOLVED_META` pointed at the declaration. #605 has repaired the second since, and #630 proposes a repair of the first. Finding #588 behind one such message took more than ten cut-down programs, and the same defect came back in step 3.
- **The full tests took 28 minutes for a change that touches no Lean file.** The shared build cache had none of the results of the last change to Feijoa's own code (84 files read, 1,460 not found), because GitHub's runs, which fill it, are off for budget reasons. The 21 tests themselves take a few minutes.
- **The kernel tells some equal types apart (#588).** Two sigma or function types are equal when their parts are, but the kernel first reads the universe level of the codomain, and fails when that is an application not yet computed. The way round is to give the family a name, as `fixed_at` in `Hierarchy.ConditionallyConstant` does.
- **Names inside library definitions clash with the author's.** `NAME_CAPTURE` appeared about eight times. An unfolded definition brings its bound names along, and the author has to rename a variable because of a name in another file. #578 has numbered the variables of core terms since, and later ports will show whether that removes it.
- **Instance arguments are found one step deep.** `Finite (Sum (Fin n) Unit)` has to be written out, because its instance needs another instance, and `Fin n` in an implicit argument is seen unfolded (#566). `FiniteSumTypes`, where most sums are over such types, has one of the two highest ratios of the stage (1.69).
- **One proof is simpler than Quince's.** That an embedding does not decrease the cardinality needs only that the last point stays last (`is_inl_inj_last`), where Quince looks at each earlier point.
- **An edit to the review guidelines voided two approvals.** Step 1 had both, and a change to the guidelines landed before its merge. The edit did not touch anything the reviews rested on, but the rule compares the version of the whole file, so both reviewers had to look again.
