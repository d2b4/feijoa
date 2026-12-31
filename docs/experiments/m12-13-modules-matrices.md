# `M12.13`: modules, matrices and inner products from Quince

- **Date:** 2026-12-31. **Pull requests:** step 1 is #693 and step 2 is #699. Step 3 is the pull request that adds this report. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library, `bash tests/extraction.sh --filter "The product of two matrices"` runs the test of the program, and [run.py](m12-13-modules-matrices/run.py) runs the timings below. The `ms/decl` column was measured with a script that is not in the repository; the ledger's introduction says what it times.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 14, and issue #691, which has the ranking that chose these files. **Earlier port:** [M12.11](m12-11-series-derivatives-exponential.md).

## Result

The stage is complete, and no stop condition was met. All 19 files are ported.

- **What is proved about groups and modules:** the homomorphisms into an abelian group form an abelian group, integer powers in a group follow the usual laws, and kernels and images are subgroups. Modules over a ring come with their homomorphisms and submodules.
- **What is proved about matrices:** the vectors of length `n` are the free module of rank `n`. Matrices form a ring, and over a commutative ring they are equivalent to the linear maps (`equiv_matrix_hom`, in [lib/LinearAlgebra/LinearMap.fj](../../lib/LinearAlgebra/LinearMap.fj)). A square matrix has an inverse exactly when its map is an equivalence (`matrix_invertible_iff`).
- **What is proved about inner products:** the Cauchy-Schwarz inequality for every inner product over an ordered field, and the triangle inequality for its norm, with the dot product as an instance ([lib/LinearAlgebra/EuclideanNorm.fj](../../lib/LinearAlgebra/EuclideanNorm.fj)).
- **What it assumes:** nothing beyond the statements. The norms take a square root and its two laws as arguments, as in Quince. No declaration has an axiom.
- **What runs:** the product of two matrices, as a program on lists of rows. A theorem says that it computes the ported product for all sizes. §3 has its times, which are tested and not proved.
- **Lines:** 1,439 Rocq lines became 2,059 Feijoa lines, **1.43** Feijoa lines per Rocq line, against 1.42 in [M12.11](m12-11-series-derivatives-exponential.md).
- **Statements:** 294 Quince declarations are ported, and their `--emit-core` forms match Quince. Six more are local instances that let Quince write `+` and `0`, which Feijoa does not need. The ledger rows name each difference in form and each of the 14 helpers.
- **Feijoa changes:** none. **Defects:** nothing false was accepted, and no new defect was found. Two that were open came up again: #589, and #647, which was repaired before the stage ended.

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which a structure accounts for its constructor and fields. `Quince` counts the Quince declarations that are ported, and `Helpers` the declarations that Quince does not have.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Algebra.AbHom` | 75 | 86 | 1.15 | 18 | 18 | 0 | 2.1 |
| 1 | `Algebra.IntPower` | 72 | 107 | 1.49 | 14 | 14 | 0 | 5.2 |
| 1 | `Algebra.Subgroup` | 90 | 96 | 1.07 | 24 | 18 | 1 | 1.5 |
| 1 | `Algebra.KernelImage` | 44 | 49 | 1.11 | 8 | 8 | 0 | 2.4 |
| 1 | `Algebra.Module` | 75 | 94 | 1.25 | 26 | 20 | 0 | 1.9 |
| 1 | `Algebra.ModuleHom` | 57 | 81 | 1.42 | 14 | 11 | 0 | 3.4 |
| 1 | `Algebra.Submodule` | 95 | 143 | 1.51 | 23 | 20 | 0 | 4.3 |
| **1** | **Groups and modules (7 files)** | **508** | **656** | **1.29** | **127** | **109** | **1** | |
| 2 | `Algebra.PairSums` | 96 | 161 | 1.68 | 20 | 15 | 5 | 2.5 |
| 2 | `Algebra.FreeModule` | 56 | 91 | 1.62 | 19 | 19 | 0 | 1.7 |
| 2 | `Algebra.FreeModuleRec` | 46 | 69 | 1.50 | 7 | 7 | 0 | 7.2 |
| 2 | `Algebra.Matrix` | 68 | 110 | 1.62 | 18 | 16 | 2 | 3.3 |
| 2 | `Algebra.MatrixRing` | 87 | 103 | 1.18 | 16 | 15 | 1 | 4.2 |
| 2 | `Algebra.MatrixTranspose` | 89 | 119 | 1.34 | 22 | 21 | 1 | 2.8 |
| **2** | **Free modules and matrices (6 files)** | **442** | **653** | **1.48** | **102** | **93** | **9** | |
| 3 | `LinearAlgebra.VectorSpace` | 94 | 153 | 1.63 | 19 | 19 | 0 | 5.5 |
| 3 | `LinearAlgebra.LinearMap` | 88 | 108 | 1.23 | 12 | 12 | 0 | 10.0 |
| 3 | `LinearAlgebra.DotProduct` | 87 | 129 | 1.48 | 21 | 21 | 0 | 5.0 |
| 3 | `LinearAlgebra.InnerProduct` | 78 | 117 | 1.50 | 20 | 11 | 2 | 10.0 |
| 3 | `LinearAlgebra.InnerProductNorm` | 73 | 135 | 1.85 | 14 | 12 | 2 | 12.8 |
| 3 | `LinearAlgebra.EuclideanNorm` | 69 | 108 | 1.57 | 17 | 17 | 0 | 7.4 |
| **3** | **Linear algebra (6 files)** | **489** | **750** | **1.53** | **103** | **92** | **4** | |
| | **Stage (19 files)** | **1,439** | **2,059** | **1.43** | **332** | **294** | **14** | |
| | `Foundations.IntIteration`, written for Feijoa | | 79 | | 7 | | | 1.8 |
| | `Programs.MatrixProduct`, written for Feijoa | | 160 | | 16 | | | 2.4 |

No module takes more than 0.2 s to check over its checked imports.

## 2. Stop conditions

| Condition (PLAN.md Phase 12, and the last from #691) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 1.43; highest step 1.53, highest file 1.85 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 19 | no |
| Library gate time | > 10 min | 121 s to elaborate and check all 242 modules from nothing | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |
| The same step failed three times for the same reason | any | none | no |

## 3. The product of two matrices as a program

The plan asked whether the ported product, `matrix_mult`, runs at sizes 10 and 100. It runs only for sizes written in the source. There a matrix is a function on `Fin n`, and the extractor refuses a program that recurses over `n` when `n` is an input (#589).

So the stage adds [lib/Programs/MatrixProduct.fj](../../lib/Programs/MatrixProduct.fj). A matrix is the list of its rows there, and `rows_product` builds each row of the answer by adding multiples of whole rows of the second matrix. It never looks up an entry by its position, which would walk along a list each time. [Matrices are lists of rows](../design/program-library.md#matrices-are-lists-of-rows) says why this is the form in programs, what other libraries do, and how the product by columns compares. The table there is another run of the same script, so its numbers differ a little from the ones below.

- **It is correct for all sizes.** `rows_product_correct` says that its answer has the rows of `matrix_mult`. The proof uses no law of the sum or the product, so it holds for any type with the two operations.
- **Its cost is not proved.** [ADR-33](../decisions/adr-33-program-cost.md) says how a program will state and prove how many steps it takes, and only the count of a run is built. A first draft had a theorem that ran the program on counts. The review showed that it followed from correctness alone and held for a slow program too, so it was taken out.
- **Its steps are counted.** `feijoa extract --run --steps` counts 3,810, 26,895 and 202,965 at 5 by 5, 10 by 10 and 20 by 20, which is close to 25 for each multiplication. `tests/steps.py` fails if they grow faster than the third power of the size. The version that looks up each entry takes 168,367 and 2,292,917 at 10 by 10 and 20 by 20, which this gate would refuse.
- **Its time is tested.** The test multiplies matrices of 200 by 200 with a limit of 20 s. A version that looks up each entry, [Lookup.fj](m12-13-modules-matrices/Lookup.fj), goes over it.

The program runs as native code compiled with `leanc -O3`, on a cloud machine with 4 cores. Each time is the best of three runs of the whole process. The programs in Lean were [written by hand](m12-13-modules-matrices/Baseline.lean), and their times are one run each, without reading the input.

| Two matrices of | The program | of which reading | By columns | In Lean, the same way | In Lean, by columns | In Lean, arrays | Python |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100 by 100 | 0.015 s | 0.006 s | 0.012 s | 0.006 s | 0.004 s | 0.010 s | 0.036 s |
| 200 by 200 | 0.067 s | 0.013 s | 0.057 s | 0.045 s | 0.032 s | 0.069 s | 0.276 s |
| 400 by 400 | 0.435 s | 0.049 s | 0.512 s | 0.339 s | 0.428 s | 0.563 s | 2.157 s |
| 800 by 800 | 3.23 s | | 4.90 s | | | | |

So proving the program costs little speed against the same program without a proof. The version with look-ups takes 0.37 s at 100 by 100 and 5.7 s at 200 by 200, which is about 85 times the 0.067 s of the program. In the test, which compiles without `-O3`, it takes more than 25 s. The tests run on natural numbers of any size, and also on matrices that are not square or have no rows.

`matrix_mult` itself runs through `extract --run` when the sizes are in the source: a whole product of 10 by 10 took 5.4 s, and one entry of a product of 100 by 100 took 5.8 s. About 5 s of each is loading the library.

## 4. What the port showed

- **An algebraic port with explicit structures needed no change to Feijoa.** Quince finds the operations and laws of a module as instances. Here they are arguments, and a section names them once. That makes the statements longer: step 3, which works with a field, a module and an inner product together, has the highest ratio of the three.
- **`ring` was called in theorems of their own.** A tactic block cannot stand in a transparent `def`, and `ring` does not reduce an applied function before it reads the goal. Five of the 14 helpers are such identities, stated for general elements of the ring.
- **Reading statements side by side missed two kinds of difference,** which the reviews of step 3 found. Three theorems had a hypothesis from the surrounding section that neither they nor their proofs use, which Rocq leaves out when it closes a section. Two examples named another product of Booleans than Quince's instance, with the same meaning. A script then looked for both in every ported file. It found one more unused hypothesis in this stage, which is repaired too, and none of the second kind.
- **The program is a second definition with a proof that it agrees with the ported one,** as for [finite sums](m12-9-finite-types-and-sums.md). The [proposal for programs over finite types](../design/finite-types-in-programs.md) would let the ported definition run with the size as an input. Its matrices would still be functions, and nothing here says how fast that would be.

## 5. What comes next

By the plan, stages alternate, so the next one is a facility for certified programs. In [the order for such parts](../design/program-library.md#the-order), checkers of answers from other programs are next, after a small service that takes a map and a queue as arguments. For the port after it, the ranking of #691 has complete lattices, subsets and topology up to metric spaces first.
