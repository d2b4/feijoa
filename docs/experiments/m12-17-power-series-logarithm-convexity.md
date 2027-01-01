# `M12.17`: power series, the logarithm and real powers from Quince

- **Date:** 2027-01-01. **Pull requests:** step 1 is #782 and step 2 is #785. Step 3 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. The `ms/decl` column is not the gate's measurement. All 17 rows are timed over the stored files of the imports, as the ledger's introduction says for `M12.17`, with a script that is not in the repository.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 18, and issue #780, which has the ranking that chose these files. **Earlier ports:** [M12.15](m12-15-topology-metric-spaces.md), and [M12.11](m12-11-series-derivatives-exponential.md), which this one builds on.

## Result

The stage is complete, and no stop condition was met. All 17 files are ported.

- **What is proved about power series:** inside its radius, the sum of a power series is continuous, and its derivative is the sum of the derived series (`ps_continuity` and `ps_derivative`, in [lib/Analysis/PowerSeries.fj](../../lib/Analysis/PowerSeries.fj)). On the way there are uniform convergence with the Weierstrass M-test, the derivative of a uniform limit, and bounds on a function from bounds on its first two derivatives.
- **What is proved about the logarithm:** `ln` is the inverse of `exp` on the positive reals. Its laws for products, quotients and powers, its order, and its derivative `1 / x` follow. The square root squares to its argument, is the only root that is not negative, and keeps products and the order.
- **What is proved about real powers:** the exponent laws, the order in the base and in the exponent, and continuity in the base for a positive exponent.
- **What is proved about convexity:** a function that lies above its tangents on a convex set is convex there, and a convex function lies above its tangent wherever it has a derivative. Young's inequality (`young`), Bernoulli's inequality, and the pointwise form of Minkowski's inequality (`power_minkowski`) follow, all in [lib/Analysis/Young.fj](../../lib/Analysis/Young.fj). The spaces `Lᵖ` need the last three files.
- **What it assumes:** no declaration has an axiom. Theorems take excluded middle as an argument, exactly where Quince does. Sums and multiples of convex functions, and convexity from lines that support the graph, need none.
- **What runs:** nothing new. `ln`, `sqrt` and the powers decide whether a real number is positive, which takes excluded middle, so they are functions to prove things about and not programs.
- **Lines:** 1,610 Rocq lines became 2,213 Feijoa lines, **1.37** Feijoa lines per Rocq line, against 1.18 in [M12.15](m12-15-topology-metric-spaces.md).
- **Statements:** 203 Quince declarations are ported, and 12 helpers are new. The `--emit-core` forms match Quince, and the ledger rows name each difference in form and each helper.
- **Feijoa changes:** none. **Defects:** nothing false was accepted, and no new defect was found. Two that are open were met again, #750 and #566. Both refuse correct input.
- **License:** `Analysis.RealPower`, `Analysis.PowerContinuity` and `Analysis.Young` follow IBM's FormalML and are the first files of `lib/` under the Apache License 2.0. Their headers say so and say what changed, and the license is in [lib/licenses/FormalML.md](../../lib/licenses/FormalML.md).

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which a structure accounts for its constructor and fields. `Quince` counts the Quince declarations that are ported, and `Helpers` the declarations that Quince does not have.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Analysis.PowerSeriesTerms` | 90 | 140 | 1.56 | 12 | 12 | 0 | 35.2 |
| 1 | `Analysis.DerivativeBound` | 162 | 231 | 1.43 | 13 | 11 | 2 | 185.6 |
| 1 | `Analysis.UniformConvergence` | 81 | 129 | 1.59 | 8 | 8 | 0 | 31.1 |
| 1 | `Analysis.UniformDerivative` | 77 | 135 | 1.75 | 5 | 4 | 1 | 64.8 |
| 1 | `Analysis.PowerSeries` | 83 | 116 | 1.40 | 8 | 8 | 0 | 10.1 |
| **1** | **Power series (5 files)** | **493** | **751** | **1.52** | **46** | **43** | **3** | |
| 2 | `Analysis.LnModel` | 89 | 102 | 1.15 | 22 | 18 | 1 | 6.2 |
| 2 | `Analysis.Ln` | 102 | 80 | 0.78 | 18 | 18 | 0 | 6.7 |
| 2 | `Analysis.LnDerivative` | 89 | 122 | 1.37 | 12 | 11 | 1 | 53.0 |
| 2 | `Analysis.Sqrt` | 123 | 142 | 1.15 | 21 | 17 | 4 | 8.1 |
| 2 | `Analysis.Rpower` | 74 | 73 | 0.99 | 18 | 18 | 0 | 6.5 |
| **2** | **Logarithm and roots (5 files)** | **477** | **519** | **1.09** | **91** | **82** | **6** | |
| 3 | `Algebra.Convex` | 46 | 59 | 1.28 | 8 | 8 | 0 | 5.7 |
| 3 | `Analysis.ConvexFunction` | 55 | 88 | 1.60 | 10 | 10 | 0 | 144.1 |
| 3 | `Analysis.ConvexSet` | 88 | 125 | 1.42 | 12 | 11 | 1 | 22.5 |
| 3 | `Analysis.ConvexTangent` | 90 | 158 | 1.76 | 10 | 10 | 0 | 229.2 |
| 3 | `Analysis.RealPower` | 174 | 181 | 1.04 | 27 | 26 | 1 | 8.5 |
| 3 | `Analysis.PowerContinuity` | 43 | 83 | 1.93 | 2 | 2 | 0 | 32.8 |
| 3 | `Analysis.Young` | 144 | 249 | 1.73 | 12 | 11 | 1 | 337.0 |
| **3** | **Convexity and real powers (7 files)** | **640** | **943** | **1.47** | **81** | **78** | **3** | |
| | **Stage (17 files)** | **1,610** | **2,213** | **1.37** | **218** | **203** | **12** | |

## 2. Stop conditions

| Condition (PLAN.md Phase 12, and the last from #780) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.37; highest step 1.52, highest file 1.93 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 17 | no |
| Library gate time | > 10 min | 115 s for 297 modules | no |
| A statement a reviewer cannot classify against its Quince original | any | none in steps 1 and 2 | no |
| The same step failed three times for the same reason | any | none | no |

## 3. What the port showed

- **The lemmas ported earlier are reused as they are.** The proofs about `ln` itself (`Analysis.Ln`) are shorter than Quince's, because the lemmas on `exp` and on the order of the reals, ported in `M12.6` and `M12.11`, have the same names and the same forms.
- **Longer files are those that name many intermediate steps.** Feijoa writes the type of each step in a `let`, where Rocq often leaves a goal to the tactic. The four files with the highest ratios (1.73 to 1.93) have 17 to 102 such steps, and `Analysis.RealPower` has 13 in 181 lines and a ratio of 1.04. The number of Quince's `rewrite`s does not explain it: `RealPower` has the most, 34.
- **Naming the decision made the proofs by cases short.** `ln`, `sqrt` and `power` are each defined by a test on the order. A helper takes the result of the test as an argument (`lns_at`, `sqrt_at`, `power_at`), and two or three lemmas match on it. The later proofs use those lemmas.
- **`linarith` is the shorter way through fractions with fixed numbers.** To prove `2 * (1/2 * a + (1 - 1/2) * b) = a + b`, `ring` has to be given a proof that `1 + 1` is not zero, and its message says so. `linarith` needs nothing more.
- **A missing import is reported as something else.** When a file leaves out the module of a name that its types only reach by unfolding, `check` reports an unknown name or a term without a type, at the first theorem that needs it (#566). Removing unneeded imports therefore needs the full check of a module after each removal, and not only its elaboration.

## 4. What comes next

By the plan, stages alternate, so the next one is a facility for certified programs, from [the order for such parts](../design/program-library.md#the-order). For the port after it, the ranking of #780 has the definition of categories, functors and isomorphisms first, with the lattices that they need.
