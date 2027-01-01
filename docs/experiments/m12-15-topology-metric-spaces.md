# `M12.15`: topology and metric spaces from Quince

- **Date:** 2026-12-31 to 2027-01-01. **Pull requests:** step 1 is #747 and step 2 is #753. Step 3 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library. The `ms/decl` column is not the gate's measurement. All 17 rows are timed over the stored files of the imports, as the ledger's introduction says for `M12.15`, with a script that is not in the repository.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 16, and issue #744, which has the ranking that chose these files. **Earlier port:** [M12.13](m12-13-modules-matrices.md).

## Result

The stage is complete, and no stop condition was met. All 17 files are ported.

- **What is proved about subsets and spaces:** the subsets of a type form a complete lattice. Topologies, continuous maps, bases, neighbourhoods and compact subsets are defined on them, with their usual laws. The image of a compact subset is compact.
- **What is proved about limits:** filters, products of filters, and limits along a filter. The limit of a sequence and the limit of a function are two cases of one definition.
- **What is proved about metric spaces:** the balls form a base, limits and continuity have their epsilon-delta forms, and a metric space is Hausdorff. Compact subsets are bounded and closed. Sets such as `f x = c` and `f x <= c`, for a continuous `f`, are closed.
- **What is proved about the reals:** every closed interval is compact (`compact_interval`, the Heine-Borel theorem, in [lib/Topology/CompactInterval.fj](../../lib/Topology/CompactInterval.fj)). So a continuous function on it is bounded. The reals are complete (`iscomplete_R`, in [lib/Topology/CompleteMetric.fj](../../lib/Topology/CompleteMetric.fj)). Convergence and continuity agree with the definitions that the library has had since [M12.6](m12-6-analysis-intermediate-value.md).
- **What it assumes:** no declaration has an axiom. Most theorems about metric spaces take excluded middle as an argument, exactly where Quince does, because division and the absolute value of the reals do. Of the nine files before metric spaces, one theorem takes it (`compact_meet_closed`).
- **What runs:** nothing new. The stage adds mathematics and no program.
- **Lines:** 1,764 Rocq lines became 2,082 Feijoa lines, **1.18** Feijoa lines per Rocq line, against 1.43 in [M12.13](m12-13-modules-matrices.md).
- **Statements:** 315 Quince declarations are ported, and 13 helpers are new. Nine more are local instances that let Quince leave out the topology of a metric space, which Feijoa does not need. The `--emit-core` forms match Quince, and the ledger rows name each difference in form and each helper.
- **Feijoa changes:** none. **Defects:** nothing false was accepted. Three new defects of the elaborator were found, #745, #746 and #750, and two that were open came up in a new form (#236, #566). All of them refuse correct input.

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which a structure accounts for its constructor and fields. `Quince` counts the Quince declarations that are ported, and `Helpers` the declarations that Quince does not have.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Hierarchy.HPropLattice` | 85 | 83 | 0.98 | 22 | 22 | 0 | 0.5 |
| 1 | `Hierarchy.CompleteLattice` | 72 | 89 | 1.24 | 20 | 16 | 0 | 1.5 |
| 1 | `Hierarchy.Subsets` | 161 | 202 | 1.25 | 46 | 45 | 1 | 0.7 |
| 1 | `Topology.Space` | 121 | 135 | 1.12 | 36 | 27 | 0 | 0.8 |
| 1 | `Topology.Base` | 83 | 99 | 1.19 | 17 | 13 | 1 | 1.7 |
| 1 | `Topology.Compact` | 122 | 167 | 1.37 | 22 | 22 | 0 | 1.3 |
| **1** | **Subsets and spaces (6 files)** | **644** | **775** | **1.20** | **163** | **145** | **2** | |
| 2 | `Topology.Filter` | 111 | 107 | 0.96 | 33 | 26 | 0 | 1.0 |
| 2 | `Topology.FilterConstructions` | 135 | 141 | 1.04 | 27 | 27 | 0 | 1.9 |
| 2 | `Topology.FilterLimit` | 132 | 152 | 1.15 | 26 | 26 | 0 | 2.3 |
| 2 | `Topology.Metric` | 123 | 135 | 1.10 | 29 | 24 | 0 | 3.2 |
| 2 | `Topology.MetricLimit` | 56 | 60 | 1.07 | 5 | 5 | 0 | 13.2 |
| 2 | `Topology.RealMetric` | 58 | 59 | 1.02 | 7 | 7 | 0 | 3.0 |
| **2** | **Filters and metric spaces (6 files)** | **615** | **654** | **1.06** | **127** | **115** | **0** | |
| 3 | `Topology.MetricCompact` | 81 | 104 | 1.28 | 10 | 10 | 0 | 11.6 |
| 3 | `Topology.RealContinuous` | 155 | 208 | 1.34 | 20 | 14 | 6 | 83.9 |
| 3 | `Topology.CompactInterval` | 84 | 119 | 1.42 | 8 | 8 | 0 | 113.4 |
| 3 | `Topology.MetricClosed` | 108 | 136 | 1.26 | 16 | 11 | 5 | 5.3 |
| 3 | `Topology.CompleteMetric` | 77 | 86 | 1.12 | 12 | 12 | 0 | 3.0 |
| **3** | **Compactness and completeness (5 files)** | **505** | **653** | **1.29** | **66** | **55** | **11** | |
| | **Stage (17 files)** | **1,764** | **2,082** | **1.18** | **356** | **315** | **13** | |

Checking `Topology.RealContinuous`, the slowest module, takes 1.7 s over its checked imports. More than four fifths of it is in the five estimates about real numbers at the start of the file, which call `linarith` 13 times and `ring` twice.

## 2. Stop conditions

| Condition (PLAN.md Phase 12, and the last from #744) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.18; highest step 1.29, highest file 1.42 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 17 | no |
| Library gate time | > 10 min | 80 s for 272 modules, and 128 s while the test suite ran beside it | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |
| The same step failed three times for the same reason | any | none | no |

## 3. What the port showed

- **The levels of subsets had to be chosen, and the choice costs generality in one place.** Rocq finds the universe level of each `HProp` by itself. Here a subset is `X -> HProp.{v}` with `v` a parameter, and the unions of a topology are indexed by types in `U v`. The order of the reals has its values in `U 1`, so subsets of a metric space use `v = 1`, and `compact_closed`, which covers a subset with one ball for each of its points, is stated for spaces in `U 1`. Quince's version has a constraint on levels there too, but Rocq does not show it.
- **Instances became arguments.** Quince finds the topology of a space as an instance. Here `is_open`, `open_metric d` and `open_R lem` are written out, because nothing in "`f` is continuous" determines them. That makes the statements longer and says which topology is meant.
- **Sharing a proof step paid off three times.** Quince repeats the same few tactic lines in several proofs. Here they are helpers: `inside_union` for bases, `continuous_real_map2` for the algebra of continuous functions, and `closed_of_closed` and `closed_of_far` for closed sets.
- **Most of the time went into errors of the elaborator about levels and pairs,** not into the mathematics. An omitted level of `truncRecProp` was taken to be 0 when the statement to open had a "for all" inside a "there is", and the kernel then refused the term. #750 is the smallest form of it, and #745, #746 and #566 are its neighbours. Each has a way round, which is to write the level or to name the type in a `let`.
- **The script of #676, which checks one module over the stored interfaces of its imports, was used for every file.** A change was checked in less than 2 s, where a full check of one of these modules takes about half a minute.

## 4. What comes next

By the plan, stages alternate, so the next one is a facility for certified programs. In [the order for such parts](../design/program-library.md#the-order), checkers of answers from other programs, with one worked case, are next. For the port after it, the ranking of #744 has power series and the logarithm first.
