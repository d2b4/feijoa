# `M12.8`: loop spaces and homotopy groups

- **Date:** 2026-12-30. **Commits:** step 1 is #576, step 2 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library, and `bash tests/boundaries.sh --filter 'M12.8'` the closed numbers. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 9, and issue #575. **Earlier stage:** [M12.7](m12-7-constructive-reals.md).

## Result

The stage is complete, and no stop condition was met.

- **What is proved:** the homotopy groups of every pointed type are groups, abelian from the second on (`isabgroup_pi_group`, in [lib/SyntheticHomotopy/HomotopyGroup.fj](../../lib/SyntheticHomotopy/HomotopyGroup.fj)), and a pointed map acts on them as a homomorphism. The fundamental group of the circle is the group of integers (`grp_iso_pi1_circle`, in [lib/SyntheticHomotopy/CircleFundamentalGroup.fj](../../lib/SyntheticHomotopy/CircleFundamentalGroup.fj)), and its higher homotopy groups are trivial.
- **What it assumes:** nothing. No declaration has an axiom.
- **What computes:** the winding number of a concrete loop. The checker reduces 10 such numbers to integers in [examples/surface/ClosedNumbers.fj](../../examples/surface/ClosedNumbers.fj), and a test repeats this under a time limit (§4).
- **What it makes possible:** Quince's files on spheres, on the long exact sequence of a fibration and on covering spaces have their first prerequisite. They also need truncation at every level, which Feijoa does not have (§5).
- **Lines:** 440 Rocq lines became 629 Feijoa lines, **1.43** Feijoa lines per Rocq line. Another 519 lines are modules written for Feijoa, which hold what Quince takes from Coq-HoTT and the circle's fundamental group.
- **Feijoa changes:** none were needed. **Defects:** none were found.

## 1. What was ported, and what was not

Issue #575 counts 11 Quince files. Six are in `lib/`, and five are left out:

| Quince file | Outcome |
| --- | --- |
| `Algebra/OoGroup` | Section 2, the action of a pointed map on loops, is the start of `SyntheticHomotopy.LoopsFunctor`. ∞-groups are not ported, since no homotopy group needs one. |
| `Hierarchy/PointedModality`, `Hierarchy/PointedTrunc` | Not ported. They are about truncation at every level. `Foundations.SetTruncation` and two definitions in `HomotopyGroup` cover the case of sets. |
| `SyntheticHomotopy/CircleDescent`, `CircleSections` | Not ported. `CircleUniversalCover` uses them to define the cover, and proves that the result is Coq-HoTT's `Circle_code` by computation. Here it is defined as `Circle_code`. |

The fundamental group of the circle is in a sixth Quince file, `SyntheticHomotopy/PiSpheres`, among the homotopy groups of all spheres. `CircleFundamentalGroup` has its names and statements for the circle, and is counted as written for Feijoa.

## 2. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count; the structures of `AlgebraStructures` account for most of its 143. `Quince` counts the declarations of the Quince file that are ported, and `Helpers` those that Quince does not have. The 6 further declarations of `LoopsFunctor` come from 27 lines of `OoGroup`, which the Rocq column does not count.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `SyntheticHomotopy.LoopsFunctor` | 124 | 178 | 1.44 | 25 | 18 | 1 | 8.5 |
| 1 | `Hierarchy.AlgebraStructures` | 138 | 170 | 1.23 | 143 | 22 | 0 | 0.2 |
| 1 | `Algebra.GroupHom` | 47 | 58 | 1.23 | 13 | 11 | 0 | 1.0 |
| 2 | `SyntheticHomotopy.Pi1` | 40 | 97 | 2.43 | 14 | 13 | 1 | 10.9 |
| 2 | `SyntheticHomotopy.HomotopyGroup` | 50 | 91 | 1.82 | 18 | 18 | 0 | 9.0 |
| 2 | `SyntheticHomotopy.CircleUniversalCover` | 41 | 35 | 0.85 | 10 | 10 | 0 | 1.2 |
| | **Ported (6 files)** | **440** | **629** | **1.43** | **223** | **92** | **2** | |
| 1 | `Foundations.PathAlgebra` | | 151 | | 22 | | | 2.3 |
| 1 | `Foundations.SetTruncation` | | 18 | | 7 | | | 0.4 |
| 1 | `Foundations.Pointed` | | 86 | | 20 | | | 2.7 |
| 2 | `Foundations.Circle` | | 150 | | 23 | | | 44.4 |
| 2 | `SyntheticHomotopy.CircleFundamentalGroup` | | 114 | | 14 | | | 10.9 |
| | **Written for Feijoa (5 files)** | | **519** | | **86** | | | |

## 3. Stop conditions

| Condition | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.43; highest file 2.43 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 6 | no |
| Library gate time | > 10 min | 90.9 s for 161 modules (77.9 s for 150 before the stage) | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |
| The same step failed three times for the same reason | any | none | no |

The ratio leaves out the modules written for Feijoa. With them it is 2.61, but that compares the wrong things, because Quince imports the same material from Coq-HoTT.

## 4. Closed numbers

A cubical prover should reduce any closed integer to a numeral, and the known hard cases, such as Brunerie's number, are integers read off loops. `ClosedNumbers.fj` holds small ones. Each time is one check of the example with only that theorem kept, less the 2.3 s that its imports take from source; it varies by some tenths of a second between runs.

| Number | Value | Time |
| --- | ---: | ---: |
| Eight loops in a row | 8 | 0.3 s |
| Eight loops backwards | −8 | 0.5 s |
| Ten loops as a balanced tree | 10 | 0.4 s |
| Five loops and the same five back | 0 | 0.1 s |
| 0 carried around the loop eighty times | 80 | < 0.1 s |
| What the map that goes around twice does to the fundamental group, and its square | 2, 4 | 0.2 s, 0.4 s |
| A generator of the first cohomology of the circle, its double, its negative | 1, 2, −1 | < 0.1 s |

- **The last row is the first one of a published table.** Table 1 of [Ljungström and Mörtberg 2024](../bibliography.md#ljungström-and-mörtberg-2024) lists numbers that Cubical Agda computes and numbers that it does not. The circle's all succeed there too. Here a class of degree 1 is a map into the circle, while the paper builds a type `K(ℤ, n)` for every degree, so the two computations are not the same. That the map to the integers is an isomorphism is not proved here.
- **The next row needs more.** It is the 2-sphere, where Cubical Agda computes the generator but not its double. It needs `K(ℤ, 2)`, which is truncated above sets.
- **Loops in a row no longer double the cost.** 16, 32 and 48 loops take about 1, 3.5 and 7 s. Before #502 each further loop doubled it.
- **The checker's default depth is a limit.** Carrying 0 around the loop a hundred times runs out of fuel, and eighty does not. `--fuel` raises the limit.
- **Extracted programs agree.** `extract --run` gives 2 for the doubled generator, 4 for the square of the map that goes around twice, and 8 for eight loops.

## 5. What the stage showed

- **Truncation to a set is enough for homotopy groups.** The set quotient of a type by its own paths takes 18 lines, and recursion into a set computes on it. The next developments of this subject do need every level: the homotopy groups of spheres, and Eilenberg–MacLane spaces from the second on. Feijoa could get them from a new built-in type, which only the owner can decide, or from Rijke's [join construction](https://arxiv.org/abs/1701.07538), which builds them from pushouts. Neither was tried.
- **One lemma from [Cubical Agda](../bibliography.md#cubical-agda)'s library ([Ljungström and Mörtberg 2024](../bibliography.md#ljungström-and-mörtberg-2024), Lemma 26) removes most of the work on base points.** Two pointed maps into a loop space are equal as soon as the maps are equal (`path_pmap_loops`). The functor laws of iterated loops follow without comparing the paths at the base point, which Quince does by reducing them to constant paths. `Path` has no eliminator that computes on a constant path, so that way was not open.
- **Path induction needs its computation rule as a lemma.** `path_ind_beta` says that induction on a constant path gives back the base case, up to a path. The proof uses that the type of paths out of a point is a set. The Eckmann–Hilton argument uses the rule once, to see that the left and right unit laws agree on a constant path.
- **Elaboration asks for many annotations here.** Terms such as `trans p (<i> x)` leave the end points open, and the error `UNSOLVED_META` or `META_SCOPE_ESCAPE` names the declaration but not the place. Naming intermediate paths with their types in a `let` settled each case.
- **Building outside `lib/` first cost nothing.** The modules were moved with new headers, and one was split so that what stands in for Coq-HoTT is not counted as a port.

## 6. What comes next

This was the second of the two stages that the owner allowed, so the agent stops here. The plan's third stage is the next port from Quince, of the files that the most other Quince files depend on.
