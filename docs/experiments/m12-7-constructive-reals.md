# `M12.7`: the constructive reals from Quince

- **Date:** 2026-12-29. **Commits:** the three steps are #567, #571 and #STEP3; #563 holds the test that came first, and #569 the fix of the extractor. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every ported module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 8, and issue #561. **Earlier stage:** [M12.6](m12-6-analysis-intermediate-value.md).

## Result

The stage is complete, and no stop condition was met. All 15 Quince files are ported.

- **What is proved:** the Dedekind cuts are the constructive reals (`isconstructivereals_cut`, in [lib/Numbers/CutsConstructiveReals.fj](../../lib/Numbers/CutsConstructiveReals.fj)). They form an ordered field in which a rational lies strictly between any two elements one below the other, and every Cauchy approximation has a limit. They are also an ordered Archimedean field in the HoTT Book's sense, its Theorem 11.2.8 (`cut_book_ordered_archimedean`).
- **What it assumes:** nothing. No declaration has an axiom, and none takes excluded middle, unlike the analysis of `M12.6`.
- **What it makes possible:** limits of sequences of reals without excluded middle, and Quince's files on locators, the extra data by which a real number gives its digits. Before the port, [a test](../research-log/2026-12-29-digits-of-sqrt-two.md) showed that an extracted program prints correct digits of √2 from a cut. It ran out of memory after three decimals. The cause was in the extractor, and since [its fix](../research-log/2026-12-29-folds-over-nat.md) (#568) the program prints a thousand.
- **Lines:** 1,500 Rocq lines became 2,687 Feijoa lines, **1.79** Feijoa lines per Rocq line.
- **Statements:** 255 Quince declarations are ported and match Quince's statements. Four local ones are left out, because the port does not need them: `decidablepaths_F` twice, `int_succ_plus` and `int_pred_plus`. The ledger rows list the differences in form and in which proofs unfold.
- **Feijoa changes:** the 15 files needed none. #569 changed the extractor, for the digits of √2. **Defects:** nothing false was accepted. §4 names three that the stage found, each with its own issue.

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which the four structures account for 38 generated declarations. `Helpers` are declarations that Quince does not have. `ms/decl` varies between runs, so small values are rough, and `0.0` means not measurable.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Hierarchy.Power` | 109 | 143 | 1.31 | 21 | 21 | 0 | 0.0 |
| 1 | `Hierarchy.DecField` | 87 | 109 | 1.25 | 18 | 17 | 1 | 5.1 |
| 1 | `Numbers.OfInt` | 114 | 214 | 1.88 | 19 | 18 | 1 | 4.9 |
| 1 | `Numbers.RationalsConstructive` | 34 | 50 | 1.47 | 9 | 8 | 1 | 0.0 |
| 1 | `Numbers.QPos` | 97 | 176 | 1.81 | 36 | 32 | 4 | 23.1 |
| **1** | **Powers, fields and integers (5 files)** | **441** | **692** | **1.57** | **103** | **96** | **7** | |
| 2 | `Numbers.OfQ` | 128 | 215 | 1.68 | 27 | 25 | 2 | 15.6 |
| 2 | `Numbers.OfQOrder` | 87 | 174 | 2.00 | 12 | 12 | 0 | 10.8 |
| 2 | `Numbers.OfQConstructive` | 157 | 288 | 1.83 | 27 | 27 | 0 | 24.4 |
| 2 | `Numbers.BookOrderedField` | 128 | 191 | 1.49 | 38 | 14 | 0 | 3.5 |
| 2 | `Numbers.CutsRationals` | 78 | 143 | 1.83 | 13 | 9 | 4 | 64.4 |
| **2** | **Rationals in a field and in the cuts (5 files)** | **578** | **1011** | **1.75** | **117** | **87** | **6** | |
| 3 | `Numbers.Premetric` | 123 | 172 | 1.40 | 33 | 22 | 1 | 6.8 |
| 3 | `Numbers.PremetricQ` | 53 | 123 | 2.32 | 20 | 9 | 11 | 46.5 |
| 3 | `Numbers.ConstructiveReals` | 144 | 282 | 1.96 | 28 | 21 | 3 | 34.4 |
| 3 | `Numbers.CutsConstructiveReals` | 148 | 381 | 2.57 | 39 | 18 | 21 | 174.2 |
| 3 | `Numbers.CutsBookOrderedField` | 13 | 26 | 2.00 | 2 | 2 | 0 | 0.0 |
| **3** | **Constructive reals (5 files)** | **481** | **984** | **2.05** | **122** | **72** | **36** | |
| | **Stage (15 files)** | **1,500** | **2,687** | **1.79** | **342** | **255** | **49** | |

## 2. Stop conditions

| Condition | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.79; highest step 2.05, highest file 2.57 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 15 | no |
| Library gate time | > 10 min | 99.8 s for 150 modules | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |
| The same step failed three times for the same reason | any | none | no |

## 3. Library gate growth per step

| State | Modules | Gate checking time |
| --- | ---: | ---: |
| step 1: powers, fields and integers | 140 | 73.1 s |
| step 2: rationals in a field and in the cuts | 145 | 91.7 s |
| step 3: constructive reals | 150 | 99.8 s |

Each row is one run on the same machine with the same `feijoa` program, and `Modules` includes `Lib`. Other programs were running during the last two, so they are upper bounds.

## 4. What the port showed

- **This stage costs more lines than the two before it (1.79 against 1.16 in `M12.6`).** Two causes stand out. Quince finds the operations and the ordered field by instance search, and here a lemma about a general field writes them out. And Quince calls `linarith` in the middle of a proof about limits, where here each inequality is a lemma about rationals: 35 of the 49 helpers are facts of rational arithmetic.
- **Small `linarith` goals are fast.** `linarith` reads every hypothesis in scope. Stating each inequality of `Numbers.CutsConstructiveReals` with only the hypotheses it needs cut that file's time from 429 to 174 ms for each declaration. It is still the slowest file of the stage.
- **A structure as an implicit argument is filled in unfolded ([#566](https://github.com/d2b4/feijoa/issues/566)).** The library then refuses `x.lower`, or names a declaration from a module that the file does not import. Writing the structure out, as in `@Approximation.{1, 0} Cut closeness_cut`, avoids it.
- **Two smaller defects.** A tactic in a `let` of a `def` gives a misleading error ([#564](https://github.com/d2b4/feijoa/issues/564)), and an extracted program with a certain `if` did not compile in Lean ([#562](https://github.com/d2b4/feijoa/issues/562), fixed in #569).

## 5. What comes next

The plan's second stage is loop spaces and homotopy groups, built outside `lib/` first. On top of this stage, Quince's seven files on locators would be needed for reals that carry their digits; they are not in that plan.
