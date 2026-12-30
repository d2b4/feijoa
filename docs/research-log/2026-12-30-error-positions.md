# 2026-12-30 — An Elaboration Error Says Where It Is

- **Question:** which errors do not say where the problem is, and what would fix it? Two stages of porting in a row named this as what slowed them ([M12.7 report](../experiments/m12-7-constructive-reals.md), [M12.8 report](../experiments/m12-8-loop-spaces-homotopy-groups.md)).
- **Cause:** the parser kept a position for each declaration and none inside it, so every elaboration error pointed at the declaration. A metavariable recorded neither its place nor its argument, so the error could only give its number.
- **Change:** a declaration that fails is elaborated once more from a copy with positions. [The design](../design/elaborator.md#where-an-error-is) has the reasons, the alternatives and what other systems do. A tactic block in a `let` of a transparent `def` now gives `TACTIC_IN_TRANSPARENT_DEF` instead of `SURFACE_BODY_MISMATCH` (#564). `feijoa check --goals` gives that error too, where it used to list the goals of a block that a `def` can't have.
- **Mistakes in library files:** [mistakes.py](../experiments/error-positions/mistakes.py) makes one mistake at a time in eight library files: an unknown name, an argument left out, a wrong argument, or two swapped words. "Before" is `cef4315`, and so is the library. Both programs gave the same codes for all 320 mistakes.

  | Reported by | Mistakes | Error on the line of the mistake, before | After |
  | --- | ---: | ---: | ---: |
  | The parser | 68 | 67 | 67 |
  | The elaborator | 167 | 9 | 160 |
  | The kernel | 82 | 2 | 2 |
  | Nobody: the change is harmless | 3 | | |

  The 9 and the 2 are declarations of one line. The other 7 errors from the elaborator are right too: the mistake removed the name of a bound variable, and the error is where the name is used.
- **What is left:** a quarter of the mistakes reach the kernel, which reports a type mismatch at the declaration without the two types ([#630](https://github.com/d2b4/feijoa/pull/630) has since changed that). The elaborator sees both types, but leaves a pair without metavariables to the kernel.
- **Positions do not change what a file means.** A temporary version elaborated each declaration of `lib/` also from its copy with positions, and compared the core. All 3,422 were equal.
- **Costs,** one run each on a 4-core cloud worker, processor time and peak memory. The two checks of the whole library ran at the same time.

  | `feijoa check` | Before | After |
  | --- | ---: | ---: |
  | `lib/Lib.fj`, the whole library | 100.8 s, 274 MB | 97.4 s, 280 MB |
  | `lib/Hierarchy/Ring.fj` | 0.20 s, 21 MB | 0.20 s, 25 MB |
  | A copy of `lib/Foundations/Integers.fj` (923 lines) with an unknown name in its last declaration | 0.07 s, 18 MB | 0.07 s, 22 MB |

  The second run shows only when the wrong declaration itself is slow. One with 400 `let`s went from 10.9 s to 16.0 s, because a declaration that fails was already elaborated twice. That it takes 10.9 s at all is a defect of its own ([#603](https://github.com/d2b4/feijoa/issues/603)).

  The first version kept the tokens of each file for the second parse, and took 302 MB for the whole library. So the text is kept instead, in three bytes for each character.
- **Proofs:** `sameDecls_eq` now says that two declarations are the same up to `located`, which is a function and cannot be compared. The theorems behind the server's stored elaborations still hold, because only a successful elaboration is stored and it does not read `located`.
- **Replay:** build `cef4315` and this change, then `python3 docs/experiments/error-positions/mistakes.py lib 40 BEFORE AFTER`. It takes 10 seconds. The script picks other mistakes when one of the eight files changes, so use the library of `cef4315` for the numbers above.
