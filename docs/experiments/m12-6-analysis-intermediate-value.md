# `M12.6`: analysis up to the intermediate value theorem from Quince

- **Date:** 2026-12-27. **Commits:** the three steps are #523, #528 and #531. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every ported module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 7. **Earlier stage:** [M12.5](m12-5-lists-finite-sets-primes.md).

## Result

The stage is complete, and no stop condition was met. Of the 24 Quince files, 23 have content and are ported; `Reals/Axioms.v` only re-exports others, and Feijoa has no re-export.

- **What is proved:** the real numbers of `M12.4` are a complete ordered field, and on them a continuous function on a closed interval is bounded, attains its maximum and minimum, and takes every value between its values at the ends (`ivt_value` and `ivt_value_rev`, in [lib/Analysis/IntermediateValue.fj](../../lib/Analysis/IntermediateValue.fj)).
- **What it assumes:** excluded middle, as an explicit argument `lem` of each result that uses it. No declaration has an axiom. A result that takes `lem` does not run as a program, because nothing supplies that argument.
- **Lines:** 2,172 Rocq lines became 2,523 Feijoa lines, **1.16** Feijoa lines per Rocq line.
- **Statements:** 407 Quince declarations are ported and match their `--emit-core` forms. Ten are left out: they are instances that only name an operation, 8 in `Reals.Dedekind` and 2 in `Reals.MinMax`. The ledger rows list the differences in form and in which proofs unfold.
- **Feijoa changes:** none. **Defects:** nothing false was accepted. §4 names one error message that says too little, which the review of #531 filed as d2b4/danblick#45.

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which the structure `Rlt` of `Reals.Dedekind` accounts for 2 generated declarations. `Helpers` are declarations that Quince does not have. `ms/decl` changed by up to 0.3 s per module between runs, so small values are rough, and `0.0` means not measurable.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Hierarchy.RangeSum` | 220 | 289 | 1.31 | 34 | 34 | 0 | 2.2 |
| 1 | `Numbers.NatHierarchy` | 123 | 99 | 0.80 | 27 | 26 | 1 | 0.6 |
| 1 | `Hierarchy.LtOrEqOrderedRing` | 62 | 101 | 1.63 | 5 | 5 | 0 | 15.8 |
| 1 | `Reals.Dedekind` | 137 | 99 | 0.72 | 40 | 38 | 0 | 0.0 |
| 1 | `Reals.Structure` | 98 | 71 | 0.72 | 21 | 21 | 0 | 4.8 |
| 1 | `Reals.Laws` | 85 | 87 | 1.02 | 22 | 22 | 0 | 7.6 |
| 1 | `Reals.Completeness` | 27 | 38 | 1.41 | 6 | 6 | 0 | 0.0 |
| 1 | `Reals.Derived` | 58 | 61 | 1.05 | 14 | 14 | 0 | 9.0 |
| 1 | `Reals.Order` | 16 | 20 | 1.25 | 5 | 5 | 0 | 0.0 |
| 1 | `Reals.Ring` | 23 | 23 | 1.00 | 4 | 4 | 0 | 0.0 |
| **1** | **Real numbers (10 files)** | **849** | **888** | **1.05** | **178** | **175** | **1** | |
| 2 | `Reals.Inequalities` | 175 | 171 | 0.98 | 48 | 48 | 0 | 8.8 |
| 2 | `Reals.Abs` | 93 | 85 | 0.91 | 20 | 19 | 1 | 5.0 |
| 2 | `Reals.MinMax` | 133 | 136 | 1.02 | 35 | 35 | 0 | 4.2 |
| 2 | `Reals.AbsTriangle` | 127 | 131 | 1.03 | 16 | 16 | 0 | 38.8 |
| 2 | `Reals.Dist` | 82 | 91 | 1.11 | 19 | 19 | 0 | 34.1 |
| 2 | `Reals.Clamp` | 66 | 63 | 0.95 | 14 | 14 | 0 | 0.0 |
| **2** | **Inequalities and distance (6 files)** | **676** | **677** | **1.00** | **152** | **151** | **1** | |
| 3 | `Analysis.Sequences` | 96 | 129 | 1.34 | 19 | 17 | 2 | 40.3 |
| 3 | `Analysis.IntervalCover` | 66 | 116 | 1.76 | 7 | 5 | 2 | 12.5 |
| 3 | `Analysis.LimitAlgebra` | 87 | 142 | 1.63 | 12 | 9 | 3 | 12.2 |
| 3 | `Analysis.FunctionLimits` | 125 | 155 | 1.24 | 19 | 18 | 1 | 16.6 |
| 3 | `Analysis.Continuity` | 113 | 137 | 1.21 | 18 | 18 | 0 | 19.1 |
| 3 | `Analysis.ExtremeValue` | 77 | 139 | 1.81 | 10 | 6 | 4 | 31.5 |
| 3 | `Analysis.IntermediateValue` | 83 | 140 | 1.69 | 11 | 8 | 3 | 54.6 |
| **3** | **Analysis (7 files)** | **647** | **958** | **1.48** | **96** | **81** | **15** | |
| | **Stage (23 files)** | **2,172** | **2,523** | **1.16** | **426** | **407** | **17** | |

The highest ratios are in the third step, `ExtremeValue` at 1.81 and `IntervalCover` at 1.76.

## 2. Stop conditions

| Condition (PLAN.md Phase 12) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.16; highest step 1.48, highest file 1.81 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 23 | no |
| Library gate time | > 10 min | 60.1 s for 132 modules | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |

## 3. Library gate growth per step

| State | Modules | Gate checking time |
| --- | ---: | ---: |
| before the stage | 109 | 60.7 s |
| step 1: real numbers | 119 | 56.0 s |
| step 2: inequalities and distance | 125 | 55.6 s |
| step 3: analysis | 132 | 60.1 s |

Each row is one run on the same machine with the same `feijoa` program. Two runs of the same step differed by up to 9 s, so the stage's cost is within the variation between runs.

## 4. What the port showed

- **`ring` and `linarith` work over the reals.** The operations are read off a pair whose proof is opaque, as in Quince, so the tactics and the kernel do not unfold them into cuts.
- **The third step costs more lines than the first two (1.48 against 1.03).** Quince's proofs there open several truncated existence statements in one proof script. Here each needs an explicit `truncRecProp` with its type written out, and most of the stage's 17 helpers are parts of those proofs under a name.
- **Results over any level of predicate take excluded middle twice.** Level variables are not cumulative, so `completeness`, `lub_approx` and `interval_cover` have one argument at the reals' level and one for the predicate, at `U p` or `U (max 1 p)`.
- **A wrong level in a truncation gives an unhelpful error.** `truncRecProp` at level 0 is rightly refused on the truncation of a type declared at `U 1`, such as `cv_index` in `Analysis.Sequences`. But the error is a bare `TYPE_MISMATCH` that does not mention levels. Writing the eliminator at level 1 fixes it. d2b4/danblick#45 tracks the message.
- **An instance that Quince closes with `Qed` can unfold here.** A declared instance must be a definition. `Numbers.NatHierarchy` has five of these, and its ledger row names them.

## 5. What comes next

The next development is the owner's choice. Two candidates are on record and neither is approved: univalent categories, the third development of the plan behind `M12.5`, and the constructive-reals files that the [`M12.4` report](m12-4-dedekind-reals.md#7-recommendation-port-the-excluded-files-next) recommends.
