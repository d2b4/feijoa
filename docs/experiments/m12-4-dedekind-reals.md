# `M12.4` Dedekind-reals pilot: Quince's cuts with `ring`, `linarith` and instance arguments

- **Date:** 2026-12-20. **Commits:** steps 1–4 landed as #422, #429, #435 and #442; step 5 and this report are the pull request that follows #442. **Quince:** `d2b4/quince` at `b351c18` (read-only). **Issue:** [#405](https://github.com/d2b4/feijoa/issues/405).
- **Replay:** every ported module has its row in [lib/LEDGER.md](../../lib/LEDGER.md), a provenance header and a kernel-checked statement snapshot under `lib/statements/`. `python3 scripts/verify_lib.py` checks all 85 modules; `python3 scripts/verify_lib.py --bench-module <Mod>` reproduces a module's `ms/decl`. The gate times in §3 were taken on one machine with the `feijoa` binary of `6c991f6`, running each step's own `lib/` and `scripts/verify_lib.py` from a worktree of that step's merge commit.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 5. **Earlier stages:** [M12.2](m12-2-algebra-tower.md), [M12.3](m12-3-integers-rationals.md), [stage-3 review](stage-3-review.md).

## Result

All five steps are merged or in review, and no stop condition was met. The pilot ported the 34 Quince files that #405 lists, and `Numbers/RationalsTactic.v`, which at `b351c18` holds only the midpoint `Q_mid` and its lemmas. Quince's tactic files (`CRingTactic`, `CFieldTactic`, `Numbers/Linarith` and the `Linear*`, `FourierMotzkin`, `List*`, `Fin*` and `Monomial*` files they need) were replaced by Feijoa's `ring` and `linarith`, not ported.

- **Lines:** 2,901 Rocq lines became 4,886 Feijoa lines, **1.68** Feijoa lines per Rocq line, against a stop threshold of 3. No step exceeded 1.91, and the highest file is `CutsModel` at 2.62, whose 63 lines include 38 import lines.
- **Statements:** 537 emitted declarations. Every Quince declaration among them was compared with its original in `--emit-v1` form, and each ledger row records the comparison. Every declaration checks with `assumptions: []` and is rechecked under `--v1-strict`. Excluded middle is a hypothesis of the declarations that use it, never an axiom.
- **Feijoa changes:** none. No file needed a change to `Feijoa/` before it could be stated (0 of 35).
- **Defects:** four issues, all completeness defects (a true statement refused). No false or mis-stated declaration was accepted. Twelve of the 35 files work around one, by a typed `let` or a helper.
- **Library gate:** 7.5 s before the pilot and 75.9 s after it (85 modules), against a stop threshold of 600 s.
- **Recommendation:** port the 16 excluded files next, in three steps (§7).

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count of emitted declarations, constructors and projections included. `Helpers` are declarations Quince does not have. `ms/decl` is `verify_lib.py --bench` or `--bench-module`, best of three: the module's check minus a stub with its imports. A 0.0 means the module's own checking is within the run-to-run variation of checking its imports. `linarith` and `ring` count tactic calls in the Feijoa file. Defects are the issues each ledger row names.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Helpers | ms/decl | `linarith` | `ring` | Defects |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | `Hierarchy.Lattice` | 112 | 170 | 1.52 | 35 | 0 | 0.7 | 0 | 0 | #407 |
| 1 | `Hierarchy.LatticeOfOrder` | 95 | 98 | 1.03 | 23 | 0 | 5.3 | 0 | 0 | none |
| 1 | `Hierarchy.OrderedSquares` | 134 | 163 | 1.22 | 19 | 0 | 41.7 | 1 | 8 | none |
| 1 | `Hierarchy.PseudoOrder` | 115 | 155 | 1.35 | 33 | 0 | 2.9 | 0 | 0 | none |
| 1 | `Hierarchy.PseudoOrderedRing` | 116 | 147 | 1.27 | 23 | 0 | 33.3 | 0 | 0 | none |
| 1 | `Hierarchy.ConstructiveField` | 84 | 96 | 1.14 | 14 | 0 | 41.3 | 0 | 4 | none |
| 1 | `Hierarchy.ConstructiveOrderedField` | 106 | 162 | 1.53 | 20 | 0 | 175.1 | 0 | 0 | none |
| 1 | `Hierarchy.DecidablePseudoOrder` | 84 | 178 | 2.12 | 13 | 0 | 54.5 | 0 | 0 | none |
| 1 | `Numbers.RationalsArchimedean` | 59 | 131 | 2.22 | 10 | 0 | 53.1 | 0 | 6 | none |
| 1 | `Numbers.RationalsMinMax` | 79 | 95 | 1.20 | 35 | 0 | 8.0 | 2 | 2 | none |
| **1** | **Step 1 (10 files)** | **984** | **1,395** | **1.42** | **225** | **0** | | **3** | **20** | |
| 2 | `Numbers.RationalsTactic` | 30 | 31 | 1.03 | 8 | 0 | 116.2 | 3 | 0 | none |
| 2 | `Numbers.Cuts` | 83 | 154 | 1.86 | 25 | 3 | 3.2 | 2 | 0 | none |
| 2 | `Numbers.CutsApprox` | 36 | 70 | 1.94 | 5 | 0 | 169.2 | 4 | 2 | #427 |
| 2 | `Numbers.CutsAdd` | 93 | 241 | 2.59 | 20 | 11 | 346.8 | 17 | 6 | #427, #428 |
| 2 | `Numbers.CutsAddLaws` | 83 | 157 | 1.89 | 9 | 0 | 339.8 | 10 | 6 | none |
| 2 | `Numbers.QIntervals` | 58 | 110 | 1.90 | 5 | 0 | 678.4 | 12 | 5 | none |
| 2 | `Numbers.CutsBox` | 85 | 126 | 1.48 | 23 | 0 | 92.5 | 3 | 0 | none |
| 2 | `Numbers.CutsBoxDecide` | 83 | 166 | 2.00 | 5 | 3 | 1213.3 | 9 | 4 | #427 |
| **2** | **Step 2 (8 files)** | **551** | **1,055** | **1.91** | **100** | **17** | | **60** | **23** | |
| 3 | `Numbers.CutsMult` | 74 | 151 | 2.04 | 18 | 6 | 260.4 | 0 | 0 | #432 |
| 3 | `Numbers.CutsSep` | 64 | 103 | 1.61 | 9 | 2 | 102.2 | 0 | 0 | none |
| 3 | `Numbers.CutsMultLaws` | 141 | 263 | 1.87 | 10 | 4 | 991.2 | 8 | 0 | #427, #428 |
| 3 | `Numbers.CutsOrder` | 64 | 105 | 1.64 | 16 | 0 | 0.0 | 0 | 0 | none |
| 3 | `Numbers.CutsOrderAlg` | 75 | 130 | 1.73 | 8 | 0 | 0.0 | 1 | 1 | #432 |
| 3 | `Numbers.CutsRing` | 62 | 93 | 1.50 | 13 | 0 | 385.4 | 2 | 0 | #428 |
| **3** | **Step 3 (6 files)** | **480** | **845** | **1.76** | **74** | **12** | | **11** | **1** | |
| 4 | `Numbers.CutsApart` | 96 | 136 | 1.42 | 14 | 0 | 161.4 | 1 | 2 | none |
| 4 | `Numbers.CutsApartRing` | 134 | 189 | 1.41 | 16 | 0 | 0.0 | 4 | 7 | none |
| 4 | `Hierarchy.ClassicalOrderedField` | 73 | 113 | 1.55 | 10 | 0 | 28.6 | 0 | 0 | none |
| 4 | `Numbers.CutsInv` | 98 | 228 | 2.33 | 18 | 6 | 0.0 | 4 | 6 | #432 |
| 4 | `Numbers.CutsInvLaw` | 42 | 102 | 2.43 | 2 | 1 | 0.0 | 2 | 0 | #427 |
| 4 | `Numbers.CutsMinMax` | 158 | 297 | 1.88 | 17 | 2 | 329.3 | 11 | 0 | #432 |
| 4 | `Numbers.CutsConstructiveField` | 62 | 99 | 1.60 | 8 | 0 | 609.9 | 6 | 1 | none |
| 4 | `Numbers.CutsField` | 26 | 63 | 2.42 | 9 | 0 | 712.0 | 0 | 0 | none |
| **4** | **Step 4 (8 files)** | **689** | **1,227** | **1.78** | **94** | **9** | | **28** | **16** | |
| 5 | `Numbers.CutsComplete` | 75 | 155 | 2.07 | 11 | 0 | 56.2 | 0 | 0 | none |
| 5 | `Hierarchy.CompleteField` | 98 | 146 | 1.49 | 25 | 0 | 3.2 | 0 | 0 | #432 |
| 5 | `Numbers.CutsModel` | 24 | 63 | 2.62 | 8 | 1 | 0.0 | 0 | 0 | none |
| **5** | **Step 5 (3 files)** | **197** | **364** | **1.85** | **44** | **1** | | **0** | **0** | |
| | **Pilot (35 files)** | **2,901** | **4,886** | **1.68** | **537** | **39** | | **102** | **60** | |

The step 2 total corrects #429. Its table gave the step as 521 Rocq lines, but its rows sum to 551, so the cumulative ratios that #429, #435 and #442 reported (1.63, 1.66, 1.69) are 1.60, 1.64 and 1.67. The conclusions do not change.

## 2. Stop conditions, cumulative over the pilot

| Condition (PLAN.md Phase 12) | Threshold | Measured after step 5 | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none: 537 statements classified against Quince, no defect accepts a term | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.68 over 35 files; the highest step is 1.91 (step 2) and the highest file 2.62 (`CutsModel`) | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 35 | no |
| Library gate time | > 10 min | 75.9 s for 85 modules | no |
| A statement a reviewer cannot classify against its Quince original | any | none: every ledger row records the comparison | no |

The thresholds were first guesses. Against these measurements they sit far from what the pilot did: the line ratio stayed between 1.42 and 1.91 per step, and the gate used about an eighth of its budget. They still catch what they were meant to catch, a port that becomes much more expensive or a gate that becomes slow, so this report keeps them for the next stage.

## 3. Library gate growth per step

| Commit | State | Modules | Gate checking time | Growth | Rocq lines added |
| --- | --- | ---: | ---: | ---: | ---: |
| `a65c856` | before the pilot | 50 | 7.5 s | | |
| `832c3f4` (#422) | step 1: order and rationals prerequisites | 60 | 11.5 s | +4.0 s | 984 |
| `739e44a` (#429) | step 2: cuts and addition | 68 | 40.0 s | +28.5 s | 551 |
| `bca6d35` (#435) | step 3: multiplication, order, ring | 74 | 53.2 s | +13.2 s | 480 |
| `6c991f6` (#442) | step 4: apartness, inverse, field | 82 | 71.5 s | +18.3 s | 689 |
| this pull request | step 5: completeness and the model | 85 | 75.9 s | +4.4 s | 197 |

Each row is one run of `python3 scripts/verify_lib.py`. The pull requests' own figures (17.6, 48.2, 61.1 and 82.6 s) came from other machines and are not comparable with each other.

The pilot added 68.4 s. The cost follows `linarith`, not lines. Step 2 has 60 of the pilot's 102 `linarith` calls and took 28.5 s for 551 lines; step 1 has 3 calls and took 4.0 s for 984 lines. The files with the highest `ms/decl` (`CutsBoxDecide` 1,213, `CutsMultLaws` 991, `CutsField` 712, `QIntervals` 678) are those whose `linarith` calls have many hypotheses in scope, or which import them.

## 4. Where `ring`, `linarith` and instance arguments fit

**`ring` and `linarith` fit wherever Quince used a tactic.** Quince's 35 files make 134 tactic calls: 84 `linarith`, 39 `cring_paths` and 11 `cfield_paths`. The ports make 162: 102 `linarith` and 60 `ring`, 13 of them in field mode.

| Step | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Quince calls (`linarith` + `cring_paths` + `cfield_paths`) | 10 | 77 | 12 | 34 | 1 |
| Feijoa calls (`linarith` + `ring`) | 23 | 83 | 12 | 44 | 0 |

- **More calls in steps 1, 2 and 4.** The ports call `ring` where Quince proves an identity by hand. On cuts, a chain of group and ring rewrites becomes one `ring` call: `cut_mult_lt_l`'s six rewrites are one call, and 9 of step 4's `ring` calls are at the cuts' own commutative ring (`iscommutativering_cut`). In step 2, proofs of definitions' fields were split into helper theorems, and the helpers call `linarith` separately.
- **No call in step 5.** Its one Quince call, `s < s + 1`, is `Numbers.Cuts`'s lemma `Q_lt_plus_one`.
- **`linarith` needs less preparation.** It reads `s * (t + u)` as `s * t + s * u`, so the `rewrite Q_distr_l` that Quince makes before a call is not needed (step 3). It evaluates rational constants such as `1/2 * 3/2 < 1` (step 4).

**Where the tactics did not fit:**
- **Inside a `def`, which cannot run tactics.** The proof fields of `cut_plus`, `cut_mult`, `cut_inv_pos`, `cut_min` and `cut_max` became helper theorems: 11 in `CutsAdd`, 6 in `CutsMult`, 6 in `CutsInv` and 2 in `CutsMinMax`, 25 of the pilot's 39 helpers. `lub_cut` in step 5 needs none, because its one arithmetic fact, `s < s + 1`, is `Numbers.Cuts`'s `Q_lt_plus_one`.
- **At a `let`-bound name (#427).** Quince names a point with `set` and then calls `linarith`, but Feijoa's tactics treat a `let`-bound name as an atom distinct from its value. The point becomes a parameter of a helper instead (`CutsBoxDecide`, `CutsMultLaws`, `CutsInvLaw`).
- **At the goal `El (cEmpty 0)` (#428).** This is the motive of `truncRecProp isPropEmpty`, and a typed `let k : Empty` stands in.

**Instance arguments fit the hierarchy files, not the numeric ones.**
- **They fit in the `Hierarchy` files.** All eight `Hierarchy` files of step 1 take their structures as instance binders, and so do `ClassicalOrderedField` (step 4) and `CompleteField` (step 5). In these files, field projections are methods, and a lemma's structure argument is found by search among the binder and its parent projections. Fourteen of Quince's `Global Instance`s of structures are `instance def`s: 2 in `RationalsMinMax`, 3 in `CutsRing` and 9 in step 4. `CutsField` reaches `isconstructiveorderedfield_cut` by search.
- **They did not fit four other places:**
  - The files that work at `Q` or `Cut` themselves (steps 2 and 3, `CutsComplete`) take no class argument at all.
  - An operation class (`Plus`, `Le`, `Inv`) is a definition, not a structure, so its instances are plain `def`s, and `{Le A}` is an explicit argument.
  - An instance that takes excluded middle cannot be an `instance def`, whose binders are implicit or instance ones. So `CutsField`'s three instances are `def`s, and `CutsModel` passes them with `{{ }}`.
  - The modules ported before `M12.4` (`Hierarchy.OrderedRing` and below) take their structures explicitly, so `CompleteField` passes their lemmas the binder's projections.
- **One defect.** Instance search matched slots up to conversion, so a class with the same field layout could fill a slot. That is #407; its fix now requires the slot's class by name.

## 5. Defects

| Issue | Found in | What is refused | Files working around it | State |
| --- | --- | --- | --- | --- |
| #407 | step 1 | An instance slot filled, or reported ambiguous, through a class with the same field layout | `Lattice` | closed; the search compares class names |
| #427 | step 2 | A `ring` or `linarith` goal that holds only once a `let`-bound name is unfolded | `CutsApprox`, `CutsAdd`, `CutsBoxDecide`, `CutsMultLaws`, `CutsInvLaw` | open |
| #428 | step 2 | A `linarith` goal `El (cEmpty 0)` | `CutsAdd`, `CutsMultLaws`, `CutsRing` | open |
| #432 | step 3; further forms in steps 4 and 5 | A term whose expected type the elaborator does not know yet: a pair under `truncRecProp isPropTrunc` reaches the kernel ill-typed, and an injection there, or against an implicit fixed only by the expected type, is refused with `NOT_SUM` | `CutsMult`, `CutsOrderAlg`, `CutsInv`, `CutsMinMax`, `CompleteField` | open |

All four refuse true statements and accept nothing false: the kernel checks every term, and each workaround states the same declaration. Step 5 found no new issue. Its one refusal is a third form of #432, recorded on the issue: an implicit argument that only the expected type fixes, such as a structure constructor's relation parameter, is still unknown when an `inl` is checked against it. The minimal reproduction needs no `truncRecProp`, which supports the cause the issue suggests. #432 cost the most: it struck five files across three steps, and its kernel error names no subterm, so each occurrence needed a bisection.

## 6. Comparison with `M12.2` and `M12.3`

| Stage | Files | Feijoa / Rocq lines | Helpers | ms/decl | Gate | Tactics |
| --- | ---: | ---: | ---: | --- | --- | --- |
| [`M12.2`](m12-2-algebra-tower.md) algebra tower | 9 | 1.35 | 0 | 0.0–16.1 | 24.3 s (37 modules) | none; explicit structures, hand-written hierarchy paths |
| [`M12.3`](m12-3-integers-rationals.md) integers and rationals | 8 | 1.69 | 0 | 1.8–13.1 | 28.2 s (47 modules) | none; 37 `cring_paths` uses proved by hand |
| `M12.4` Dedekind reals | 35 | 1.68 | 39 | 0.0–1,213 | 75.9 s (85 modules) | 102 `linarith`, 60 `ring`, instance binders in 10 files |

The gate times of `M12.2` and `M12.3` were measured on 2026-11-30 with the binary of that date. With the binary of `6c991f6`, the 50 modules on `main` before the pilot check in 7.5 s (§3).

- **Lines.** The reals cost about as many lines per Rocq line as `M12.3`'s rationals did (1.68 against 1.69), although Quince's Dedekind files are built on `linarith`. The stage-3 review counted 125 `linarith`, 13 `cfield_paths` and 36 `cring_paths` calls in Quince's 28 `Cuts*` files and expected that automation to be the price of the reals. With `ring` and `linarith` in Feijoa, it was not. The eight `Hierarchy` files of step 1, written with instance binders, came to 1.38 (846 Rocq lines, 1,169 Feijoa lines), near `M12.2`'s 1.35 with explicit structures. They are a different set of files, so this is not a like-for-like measurement of instance arguments; the ADR-19 trial (#374) is that measurement.
- **Check time.** Check time per declaration rose by up to two orders of magnitude where `linarith` runs with many hypotheses. The gate is still an eighth of its budget.
- **Helpers.** Helpers went from 0 to 39. Most of them stand in for tactic calls inside `def`s (§4), and 8 are workarounds for #427.

## 7. Recommendation: port the excluded files next

#405 left out the embeddings and constructive-reals files: `OfInt`, `OfQ`, `OfQOrder`, `OfQConstructive`, `RationalsConstructive`, `BookOrderedField`, `QPos`, `Premetric`, `PremetricQ`, `ConstructiveReals`, `CutsRationals`, `CutsConstructiveReals`, `CutsBookOrderedField`, `Power`, `RangeSum` and `DecField`. **They should follow, as a next stage in three steps with the same per-file numbers and stop conditions.** The evidence:

- **They need only what the pilot has.** At `b351c18` their `Require` lines name only one another, files already in `lib/`, and Quince's tactic and notation files, which `ring` and `linarith` replace. Nothing outside the set and the pilot has to be ported first.
- **Their tools are the ones that fit here.** Together they hold 1,720 Rocq lines, with 54 `linarith`, 14 `cring_paths` and 3 `cfield_paths` calls. Two files take `Univalence`, which is dropped as in the pilot.
- **Their likely cost is within the stop conditions.** At the pilot's rates, which are 1.68 lines per Rocq line and 68.4 s of gate time for 2,901 Rocq lines, they would add roughly 2,900 Feijoa lines and 40 s, for a gate near 2 minutes. `CutsConstructiveReals` (25 `linarith` calls) and `PremetricQ` (11) are where `ms/decl` will be highest.
- **They complete what the pilot started.** `CutsConstructiveReals` and `CutsBookOrderedField` show, without excluded middle, that the cuts satisfy Quince's constructive-reals interface (the HoTT Book's Theorems 11.2.6 and 11.2.12) and the Book's ordered-field definition (Theorem 11.2.8). The pilot's model (`CutsModel`) needs excluded middle.

The three steps, in dependency order:

| Step | Files | Rocq lines |
| --- | --- | ---: |
| A | `Hierarchy/RangeSum`, `Hierarchy/Power`, `Hierarchy/DecField`, `Numbers/OfInt`, `Numbers/RationalsConstructive`, `Numbers/QPos` | 661 |
| B | `Numbers/OfQ`, `Numbers/OfQOrder`, `Numbers/OfQConstructive`, `Numbers/BookOrderedField`, `Numbers/CutsRationals` | 578 |
| C | `Numbers/Premetric`, `Numbers/PremetricQ`, `Numbers/ConstructiveReals`, `Numbers/CutsConstructiveReals`, `Numbers/CutsBookOrderedField` | 481 |

Fixing #432 first would save the most effort. It struck five files, and its kernel error forces a bisection each time. #427 comes second.

The owner lifted the stage-3 hold for this pilot only (#351), so widening the library beyond it is the owner's call. This report gives the recommendation; PLAN.md records it and does not start the stage.
