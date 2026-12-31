# 2026-12-30 — A Type Mismatch From the Kernel Says Where It Is

- **Question:** a quarter of the mistakes in [the trial before this one](2026-12-30-error-positions.md) reach the kernel, whose error named only the declaration. What would show the place and the two types?
- **Cause:** the elaborator takes two types without metavariables to be equal and leaves the comparison to the kernel. Core has no positions, so the kernel can't say where it failed.
- **Change:** when the kernel refuses a declaration, it is elaborated again from its copy with positions, which records each equation relied on. The kernel's conversion test finds the first that is false. [The design](../design/elaborator.md#where-an-error-is) has the reasons and the alternatives.
- **Mistakes in library files:** 320 mistakes, made by [mistakes.py](../experiments/error-positions/mistakes.py) in the library of `f560fda`, the parent of this change. The kernel reports 79, with the same codes before and after. Before, all 79 errors were at the declaration and none had the types. Now all 79 have both types or both ends, and their places are:

  | Place of the error | Mistakes |
  | --- | ---: |
  | The line of the mistake | 69 |
  | Another line, where a term no longer fits because of the mistake | 8 |
  | The declaration is one line | 2 |

  The log before this one has 82 from the kernel, in the library of `cef4315`. Since then #597 added a theorem to `Foundations/Truncation.fj`, and the script now picks other mistakes. On the older library this change explains all 82 too, 72 on the line of the mistake.

- **The program that started this,** `truncRecProp` in [ErrorPositions.lean](../../FeijoaTests/Surface/ErrorPositions.lean), has a universe level that is too low. The first version did not explain it: levels are compared in a place of their own, and there the wrong level was that of an omitted argument, which no equation mentions. Now both are recorded. The error names the argument `A` of `truncRecProp`, and says that it has type `U 1` where `U 0` is expected.
- **Order matters.** When the omitted arguments were tested in their turn, five of the 82 errors on the older library moved from the wrong expression to an omitted argument that the mistake had changed. So they are tested last.
- **Costs** of a declaration that is refused, on a 4-core cloud worker, processor time and peak memory. The first row is the median of four runs, the second one run:

  | `feijoa check` | Before | After |
  | --- | ---: | ---: |
  | A wrong type in a small declaration at the end of a module with 38 imports | 9.3 s, 58 MB | 10.0 s, 60 MB |
  | A wrong path end at the end of a long proof with `ring` and `linarith`, in a copy of `Numbers.QIntervals` | 9.0 s, 58 MB | 13.2 s, 78 MB |

  Most of the difference in the second row is one more elaboration of that proof (3.7 s). The first version took 63 s there, because it tested each equation under all variables in scope, and some are `let`s with long proofs. Leaving out those that an equation does not mention brought the tests of its 3,906 equations from 55 s to 0.1 s. A correct file pays nothing, since the equations are recorded only in the run from the copy with positions: the whole library took 101.7 s and 92.8 s before, and 92.6 s and 91.9 s after, with 280 MB and 281 MB.
- **Limit:** `feijoa check-module`, which the library's Bazel build runs, still gives the short message.
- **Messages.** A first review found two that could mislead. For a `fun` whose variable has the wrong type, the message said "this has type 'Bool'" at the `fun`; now it names the variable. And one type could show `El (cNat 0)` where the other showed `Nat`, though the two are equal; now both show `Nat`, except inside terms.
- **Replay:** build `BEFORE`, the parent of this change, and this change, then `python3 docs/experiments/error-positions/mistakes.py lib 40 BEFORE AFTER`.
