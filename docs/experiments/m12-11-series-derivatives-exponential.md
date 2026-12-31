# `M12.11`: series, derivatives and the exponential function from Quince

- **Date:** 2026-12-31. **Commits:** step 1 is #659 and step 2 is #663. Step 3 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 12, and issue #657, which has the ranking that chose these files. **Earlier port:** [M12.9](m12-9-finite-types-and-sums.md).

## Result

The stage is complete, and no stop condition was met. All 23 files are ported.

- **What is proved about series:** every Cauchy sequence of real numbers converges (`R_complete`), a series that converges absolutely converges (`sum_cv_abs`), and the ratio test. If two series converge, one of them absolutely, their Cauchy product converges to the product of the sums (`cauchy_product`, Mertens' theorem). A power series converges absolutely inside its radius of convergence (`radius_inside`).
- **What is proved about derivatives:** the rules for sums, products, powers and composites, the inverse of a continuous increasing function is continuous, Rolle's theorem, the mean value theorem ([lib/Analysis/MeanValue.fj](../../lib/Analysis/MeanValue.fj)), and the derivative of a Taylor polynomial in its centre.
- **What is proved about the exponential function:** `exp` is defined as the sum of its series. It turns sums into products (`exp_plus`), is above its tangent lines, and is its own derivative (`derivable_pt_lim_exp`, in [lib/Analysis/ExpDerivative.fj](../../lib/Analysis/ExpDerivative.fj)).
- **What it assumes:** excluded middle, as an explicit argument `lem` of each result that uses it. No declaration has an axiom.
- **What does not run:** `exp` itself, because nothing supplies `lem`. §4 says what a program that computes it would need.
- **What it makes possible:** when the stage was chosen, 785 of the Quince files used `Analysis/ExpDerivative`, directly or through other files. Among them are logarithms and most of Quince's statistics, differential equations and Fourier analysis.
- **Lines:** 2,076 Rocq lines became 2,951 Feijoa lines, **1.42** Feijoa lines per Rocq line. The analysis step of [M12.6](m12-6-analysis-intermediate-value.md) had 1.48.
- **Statements:** 278 Quince declarations are ported, and their `--emit-core` forms match Quince. The ledger rows name each difference in form and each of the 24 helpers.
- **Feijoa changes:** none. **Defects:** nothing false was accepted. `ring` refuses a field whose inverse is an application (#658), and `linarith` is slow inside a long proof (#660).

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which the structure of `Analysis.ExpModel` accounts for 5 generated declarations. `Helpers` are declarations that Quince does not have. `0.0` means not measurable.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Reals.Pow` | 67 | 85 | 1.27 | 20 | 18 | 2 | 1.4 |
| 1 | `Reals.PartSum` | 49 | 51 | 1.04 | 14 | 14 | 0 | 4.5 |
| 1 | `Reals.Archimedean` | 87 | 98 | 1.13 | 13 | 13 | 0 | 14.5 |
| 1 | `Analysis.LimitOrder` | 85 | 121 | 1.42 | 11 | 9 | 2 | 57.2 |
| 1 | `Analysis.CauchyComplete` | 52 | 87 | 1.67 | 8 | 5 | 3 | 79.4 |
| 1 | `Analysis.PowLimit` | 64 | 99 | 1.55 | 5 | 5 | 0 | 54.1 |
| 1 | `Analysis.Series` | 56 | 85 | 1.52 | 11 | 11 | 0 | 0.0 |
| 1 | `Analysis.GeometricSeries` | 41 | 65 | 1.59 | 4 | 3 | 1 | 108.0 |
| 1 | `Analysis.AbsoluteSeries` | 119 | 162 | 1.36 | 18 | 17 | 1 | 42.0 |
| **1** | **Powers, limits and series (9 files)** | **620** | **853** | **1.38** | **104** | **95** | **9** | |
| 2 | `Analysis.Derivatives` | 166 | 241 | 1.45 | 27 | 24 | 3 | 9.7 |
| 2 | `Analysis.ChainRule` | 100 | 153 | 1.53 | 14 | 13 | 1 | 60.2 |
| 2 | `Analysis.Rolle` | 116 | 183 | 1.58 | 9 | 6 | 3 | 85.7 |
| 2 | `Analysis.MonotoneInverse` | 117 | 155 | 1.32 | 16 | 16 | 0 | 54.4 |
| 2 | `Analysis.MeanValue` | 148 | 179 | 1.21 | 10 | 9 | 1 | 77.4 |
| 2 | `Analysis.TaylorPoly` | 90 | 125 | 1.39 | 15 | 14 | 1 | 57.2 |
| **2** | **Derivatives (6 files)** | **737** | **1036** | **1.41** | **91** | **82** | **9** | |
| 3 | `Analysis.CauchyProduct` | 113 | 223 | 1.97 | 13 | 9 | 4 | 159.4 |
| 3 | `Analysis.RatioTest` | 108 | 150 | 1.39 | 12 | 12 | 0 | 228.1 |
| 3 | `Analysis.Radius` | 81 | 123 | 1.52 | 13 | 13 | 0 | 22.6 |
| 3 | `Analysis.ExpSeries` | 75 | 117 | 1.56 | 14 | 14 | 0 | 42.0 |
| 3 | `Analysis.ExpBinomial` | 67 | 120 | 1.79 | 8 | 7 | 1 | 103.7 |
| 3 | `Analysis.ExpModel` | 77 | 117 | 1.52 | 16 | 11 | 0 | 90.4 |
| 3 | `Analysis.Exp` | 130 | 114 | 0.88 | 25 | 25 | 0 | 1.7 |
| 3 | `Analysis.ExpDerivative` | 68 | 98 | 1.44 | 11 | 10 | 1 | 80.9 |
| **3** | **The exponential function (8 files)** | **719** | **1062** | **1.48** | **112** | **101** | **6** | |
| | **Stage (23 files)** | **2,076** | **2,951** | **1.42** | **307** | **278** | **24** | |

No module takes more than 3 s to check over its checked imports. `RatioTest` takes the longest, 2.7 s, of which two uses of `linarith` with a division by 2 take 1.4 s.

## 2. Stop conditions

| Condition (PLAN.md Phase 12) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.42; highest step 1.48, highest file 1.97 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 23 | no |
| Library gate time | > 10 min | 72 s to elaborate and check all 212 modules from nothing, three at a time; 63 s for 189 before the stage | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |
| The same step failed three times for the same reason | any | none | no |

## 3. What the port showed

- **Estimates cost more lines than algebra, for the same reason as in `M12.6`.** `CauchyProduct` has the highest ratio, 1.97. Its main proof takes three bounds out of three existence statements and combines them. In Quince that is a short script. Here each statement is opened by a `truncRecProp` with its type written out, and the parts became four helpers.
- **`linarith` should be called in a theorem of its own when the proof around it is long (#660).** In the proof that Cauchy sequences converge, two calls took about 10 s. A separate theorem that proves the same two facts takes 0.6 s to elaborate. Each `let` around a call reads the whole certificate again, and nothing tells the author so. A trial repair, which names each atom of the certificate once, halves the time of those calls and does not make the rest of the library faster. `Analysis.CauchyComplete` uses the separate theorem.
- **`ring` needs an inverse with a name (#658).** The inverse of the classical reals is `Rinv lem`, an application. One local name for it is enough.
- **Checking one edited file takes one to three seconds instead of more than a minute, if its imports are kept.** `feijoa check --root lib` checks every import again from source. `feijoa elaborate` and `feijoa check-module` read the stored, already checked interfaces of the imports instead. The third step brought this up. The repository has no script for it yet, and one would help every later port. Times on one 4-core machine, one run each:

  | Way to check one file | `Analysis.ExpDerivative` | `Analysis.RatioTest` |
  | --- | ---: | ---: |
  | `check --root lib`, from source | 90 s | 79 s |
  | `elaborate`, then `check --core` with an object file for each import, which checks the imports again but does not elaborate them | 16.8 s | 14.2 s |
  | `elaborate`, then `check-module`, with stored interfaces | 1.3 s | 3.1 s |

- **The third step needed few corrections.** Two small errors were left when its eight files were first checked as a whole: a recursion on a variable that was not the first, and a missing `end`.

## 4. Computing the exponential function

`exp` here is a real number given by a limit, with excluded middle in its construction, so there is no program in it. What a program can compute is a rational number close to `exp q` for a rational `q`, with a proof of how close: a partial sum of the series, with a bound on the rest of it. `ratio_geometric_bound` in `Analysis.RatioTest` bounds each term by one of a geometric series, which is the start of such a bound. The statement can use this stage's `exp` as its specification while the program uses only rational numbers. That would be a first test of a program whose specification is classical, and it needs rational arithmetic that runs fast, which is not in [the order of facilities](../design/program-library.md#the-order) so far.

## 5. What comes next

By the plan, stages alternate, so the next one is a facility for certified programs. For the port after it, the ranking of #657 has the algebra of abelian groups and modules first among the files whose imports are ported.
