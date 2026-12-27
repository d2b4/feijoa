# 2026-12-27 — How Statements Change Without Their Text Changing

- **Finding:** a theorem can come to say something else when a definition under it changes, and no check notices. The library gate, with its comparison against `lib/statements/`, passed a one-line edit that weakens eight theorems. The [design note](../design/statement-changes.md) explains the example and draws the conclusions.
- **Method:** `feijoa check --emit-v1-dir` prints the core of a version, and [`compare_core.py`](../experiments/statement-changes/compare_core.py) compares two of them. For each theorem whose own statement is unchanged, it follows the names in the statement through other statements and definition bodies. It reads names as text, so it can list a theorem too many. All versions were checked with the `feijoa` built from `3ade32c`, so the core of the older versions may differ from what their own program printed.
- **The weakened definition:** [`weaker-surjection.patch`](../experiments/statement-changes/weaker-surjection.patch) on `3ade32c`. `scripts/verify_lib.py`: `OK: 85 library modules (84 besides Lib)`. `compare_core.py`: no statement changed, one definition body changed, eight theorems rest on it, all in `Combinatorics.Cantor`.
- **The library at `3ade32c`:** 926 theorems and 875 definitions; a theorem rests on a median of 18 definitions and at most 295; 556 definitions are under at least one theorem, `isProp` under 656.
- **Merged changes:** the three commits on `main` that removed or rewrote lines in the library's `.fj` files. The others only added lines.

  | Commit | Statements changed | Definition bodies changed | Unchanged theorems that rest on a change |
  | --- | ---: | ---: | ---: |
  | `42faf75` (#13), decimal numerals | 12 | 5 | 5 |
  | `69f45c1` (#17), two-sided `concat` | 12 | 15 | 5 |
  | `b2aec2e` (#51), workarounds retired, `sub` rewritten | 3 | 1 | 11 |

  A declaration can be in both of the first two columns. The ledger's review of #17 found two changed statements. The other ten differ in arguments that the elaborator filled in, and today's program may fill them in differently from the one used then.
- **The Lean theorems:** [`CountDefinitions.lean`](../experiments/statement-changes/CountDefinitions.lean) does the same walk from the 420 theorems that `Feijoa/Audit.lean` prints the axioms of. They rest on 7,956 declarations of Feijoa that are not theorems, counting those that Lean generates; the median theorem on 232 and the most on 5,367. `HasType` is under 80 of them, and `V2ModsMatch` under 17.
- **Run time** on a 4-core cloud container: 41 s to print the core of `lib/`, under a second to compare, and 13 s for the Lean walk.
- **Replay:** the commands in [testing.md](../testing.md#7-compare-statements-with-an-earlier-version) with the patch applied, or with a commit and its parent as the two versions. For the counts, give `compare_core.py` one directory. For the Lean walk, run `lake build` and then `lake env lean docs/experiments/statement-changes/CountDefinitions.lean`.
