# `M12.5`: lists, finite sets, division and primes from Quince

- **Date:** 2026-12-27. **Commits:** the four steps landed as #474, #492, #496 and #500. **Quince:** `d2b4/quince` at `b351c18` (read-only).
- **Replay:** every ported module has a row in [lib/LEDGER.md](../../lib/LEDGER.md) and a provenance header. `bash scripts/verify-lib.sh` checks the library, and `python3 scripts/verify_lib.py --bench-module <Mod>` reproduces a module's `ms/decl`.
- **Plan:** [PLAN.md Phase 12](../../PLAN.md#phase-12-library-ported-from-quince-lib-m121m123-and-a-review), item 6. **Earlier stage:** [M12.4](m12-4-dedekind-reals.md).

## Result

The stage is complete, and no stop condition was met. Of the 24 Quince files, 21 have content and are ported; `ListTheory.v`, `FinSets.v` and `NatDivision.v` only re-export others, and Feijoa has no re-export.

- **Lines:** 2,820 Rocq lines became 2,633 Feijoa lines, **0.93** Feijoa lines per Rocq line. The support that the files needed in `lib/Foundations/` is another 475 lines, which gives 1.10 when counted.
- **Statements:** all 385 Quince declarations match their `--emit-v1` forms and Quince's `Defined`/`Qed` status. No declaration has an assumption.
- **Feijoa changes:** none.
- **Defects:** one, #473, which refuses a correct declaration. Nothing false was accepted.
- **Programs:** gcd and a program for a prime above `n` are extracted, compiled and run, with proved specifications ([examples/surface/Primes.fj](../../examples/surface/Primes.fj)). Extraction refuses the library's own `prime_gt` (§4).

## 1. Per-file numbers

Line counts leave out blank and comment lines. `Decls` is the gate's count, in which the structure `IsPrime` accounts for 3 generated declarations and `NatBezoutLcm` for one added example. `Helpers` are declarations that Quince does not have. `ms/decl` is `verify_lib.py --bench-module`, best of three.

| Step | Module | Rocq | Feijoa | Ratio | Decls | Quince | Helpers | ms/decl |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | `Hierarchy.Lists` | 141 | 146 | 1.04 | 39 | 38 | 1 | 0.1 |
| 1 | `Hierarchy.ListLength` | 188 | 174 | 0.93 | 19 | 19 | 0 | 2.6 |
| 1 | `Hierarchy.ListReverse` | 78 | 58 | 0.74 | 11 | 9 | 2 | 0.6 |
| 1 | `Hierarchy.ListNth` | 203 | 174 | 0.86 | 24 | 21 | 3 | 1.0 |
| 1 | `Hierarchy.ListSeq` | 171 | 141 | 0.82 | 31 | 24 | 7 | 1.6 |
| 1 | `Hierarchy.ListRemove` | 223 | 217 | 0.97 | 36 | 29 | 7 | 0.9 |
| 1 | `Hierarchy.ListForall` | 247 | 197 | 0.80 | 30 | 25 | 5 | 0.8 |
| **1** | **Lists (7 files)** | **1,251** | **1,107** | **0.88** | **190** | **165** | **25** | |
| 2 | `Hierarchy.Fin` | 114 | 105 | 0.92 | 21 | 20 | 1 | 0.7 |
| 2 | `Hierarchy.FinTranspose` | 110 | 141 | 1.28 | 12 | 12 | 0 | 20.1 |
| 2 | `Hierarchy.FinEquiv` | 114 | 89 | 0.78 | 12 | 11 | 1 | 14.4 |
| 2 | `Hierarchy.FinSegments` | 77 | 67 | 0.87 | 10 | 10 | 0 | 5.6 |
| **2** | **Finite sets (4 files)** | **415** | **402** | **0.97** | **55** | **53** | **2** | |
| 3 | `Combinatorics.NatDivMod` | 146 | 124 | 0.85 | 24 | 22 | 2 | 0.7 |
| 3 | `Combinatorics.NatDivModLaws` | 151 | 122 | 0.81 | 22 | 22 | 0 | 0.7 |
| 3 | `Combinatorics.NatDivModCancel` | 151 | 124 | 0.82 | 19 | 17 | 2 | 1.0 |
| 3 | `Combinatorics.NatGcd` | 144 | 168 | 1.17 | 31 | 25 | 6 | 0.6 |
| 3 | `Combinatorics.NatBezoutLcm` | 156 | 166 | 1.06 | 27 | 20 | 6 | 1.3 |
| **3** | **Division and gcd (5 files)** | **748** | **704** | **0.94** | **123** | **106** | **16** | |
| 4 | `Combinatorics.NatPrime` | 138 | 127 | 0.92 | 31 | 27 | 1 | 4.6 |
| 4 | `Combinatorics.NatComposite` | 126 | 110 | 0.87 | 12 | 9 | 3 | 10.3 |
| 4 | `Combinatorics.PrimeDividesPrime` | 12 | 14 | 1.17 | 2 | 2 | 0 | 1.5 |
| 4 | `Combinatorics.Factorial` | 87 | 107 | 1.23 | 16 | 14 | 2 | 2.2 |
| 4 | `Combinatorics.InfinitePrimes` | 43 | 62 | 1.44 | 9 | 9 | 0 | 4.2 |
| **4** | **Primes (5 files)** | **406** | **420** | **1.03** | **70** | **61** | **6** | |
| | **Stage (21 files)** | **2,820** | **2,633** | **0.93** | **438** | **385** | **49** | |

The highest ratio is `InfinitePrimes` at 1.44, for 43 Rocq lines. The slowest files, `FinTranspose` and `FinEquiv`, compute with equivalences.

## 2. Stop conditions

| Condition (PLAN.md Phase 12) | Threshold | Measured | Met? |
| --- | --- | --- | --- |
| Acceptance of a false or mis-stated declaration | any | none | no |
| Feijoa lines per Rocq line, after five files | > 3 | 0.93; highest step 1.03, highest file 1.44 | no |
| Files that need a Feijoa change before they can be stated | > 1 in 3 | 0 of 21 | no |
| Library gate time | > 10 min | 53.3 s for 109 modules | no |
| A statement a reviewer cannot classify against its Quince original | any | none | no |

## 3. Library gate growth per step

| Commit | State | Modules | Gate checking time |
| --- | --- | ---: | ---: |
| `b94b5e4` | before the stage | 85 | 51.6 s |
| `433e462` (#474) | step 1: lists | 95 | 54.0 s |
| `4675b14` (#492) | step 2: finite sets | 99 | 53.2 s |
| `c52c0d4` (#496) | step 3: division and gcd | 104 | 54.9 s |
| `67f4dbf` (the head of #500) | step 4: primes | 109 | 53.3 s |

Each row is one run on the same machine with the same `feijoa` program. The time does not rise with the number of modules, so the stage's cost is within the variation between runs, a few seconds: these files do not use the `linarith` and `ring` calls that dominate the reals' check time.

## 4. What the port showed

- **These files cost fewer lines than the reals did (0.93 against 1.68).** They use no arithmetic tactic in Quince, and their proofs are inductions, which a `match` states briefly.
- **The order of arguments causes many of the helpers.** At least 14 of the 49 exist because a parameter that changes in a recursive call must follow the argument that the recursion is on. Quince's statement is then one line that calls the helper.
- **Strong induction becomes recursion on a bound.** Feijoa's termination check does not see that a remainder is smaller than its divisor. So `nat_gcd`, Bezout's identity, and the prime divisor and factorization theorems recurse on a bound. For gcd, `nat_gcd_succ_l` proves the equation that Coq-HoTT has by definition.
- **Extraction refuses `prime_gt`.** The diagnostic is `LIVE_CUBICAL_OP`, "a type it must erase is not an F2 type". The likely cause is that the function carries proofs that contain transports; this was not isolated. The example works around it with a program on numbers alone and a separate proof. `tests/extraction.sh` pins the refusal, so a change in it will show.

## 5. What comes next

The next development is the owner's choice. When this report was written, three candidates were on record and none was approved ([PLAN.md](../../PLAN.md) has the current state): analysis up to the intermediate value theorem, univalent categories (both from the plan that proposed this stage), and the 16 constructive-reals files that the [`M12.4` report](m12-4-dedekind-reals.md#7-recommendation-port-the-excluded-files-next) recommends. For programs, a library function that extracts as it stands would need the refusal of §4 understood first.
