# 2026-12-30 — Extracting Programs over `Fin n`: the Cause of the Refusals, and a Trial

- **Question:** Do the slow extraction of [#615](https://github.com/d2b4/feijoa/issues/615) and the refusal of [#589](https://github.com/d2b4/feijoa/issues/589) have one cause, and does running an element of `Fin n` as a number make such programs as fast as ordinary ones? The conclusions are in the [proposal](../design/finite-types-in-programs.md) and [ADR-35](../decisions/adr-35-finite-types-as-numbers.md).
- **Base:** `a0e30dd`, the head of [PR 606](https://github.com/d2b4/feijoa/pull/606), because that pull request changes the same files. The library is that of `d86f4f5`, the head of [PR 621](https://github.com/d2b4/feijoa/pull/621), which has the search for a repeated value.
- **Files:** [`docs/experiments/fin-extraction/`](../experiments/fin-extraction/measure.py). `trial.patch` is the changed extractor, without proofs. `Fin.fj` has programs that need no imports, and `Library.fj` some that use the library. `Types.lean` has the two facts about the types that the proof needs.
- **One cause.** `control_nat1000`, the same recursion with a function on `Nat`, extracts to 296 characters. `control_slot`, with a stuck family that is `Nat` in both cases, is refused before and in the trial.
- **Proved in Lean,** with `propext` and `Quot.sound` only: `no_element` and `index_unique`, for signatures without assumptions.

Times to extract, and the size of the program. "Without passes" is the trial with its passes over the extracted program switched off, by putting back `ir.optCase.optNat.optDemand` for `ir.optAll` in `Residualize/EntryDefs.lean`. The script takes that program as a fourth argument.

| Program | Before | Trial | Without passes |
| --- | --- | --- | --- |
| `control_nat1000` | 0.02 s, 296 characters | 0.02 s, 320 | 0.02 s, 296 |
| `control_slot` | refused | refused | refused |
| `ones10` | 0.01 s, 3,554 characters | 0.01 s, 43 | 0.01 s, 277 |
| `ones100` | 0.02 s, 234,043 characters | 0.01 s, 44 | 0.01 s, 278 |
| `ones1000` | 1.23 s, 22,145,442 characters | 0.01 s, 45 | 0.01 s, 279 |
| `ones` | refused | 0.01 s, 65 | 0.01 s, 299 |
| `sum_squares` | refused | 0.01 s, 1,033 | 0.01 s, 817 |
| `repeat_squares` | refused | 0.01 s, 1,670 | 0.01 s, 1,384 |
| `repeat_fin` | refused | 0.01 s, 2,428 | 0.01 s, 1,961 |
| `refused14` | refused in 0.81 s | refused in 0.01 s | refused in 0.01 s |
| `refused16` | refused in 3.24 s | refused in 0.01 s | refused in 0.01 s |
| `repeated_10`, with about 2 s of imports | 2.2 s, 3,858 characters | 2.4 s, 4,404 | |
| `repeated_20`, the same | 5.2 s, 10,893 characters | 2.3 s, 4,408 | |
| `repeated_in`, the same | refused | 2.3 s, 4,417 | |
| `classes_100`, the same | 2.9 s, 8,760,112 characters | 2.1 s, 1,682 | |
| `classes_in`, the same | refused | 2.1 s, 1,671 | |

Times to run, compiled with `leanc -O3`, best of three for the short ones. `lean_same` is the sum in Lean over the same recursive type, and `lean_fin` the same recursion over Lean's `Fin`.

| Program | 1,000 | 10,000 | 100,000 |
| --- | ---: | ---: | ---: |
| `sum_squares`, ordinary loop in Lean | 0.004 s | 0.004 s | 0.004 s |
| `sum_squares`, trial | 0.004 s | 0.004 s | 0.005 s |
| `sum_squares`, without passes | 0.005 s | 0.224 s | over 6 s |
| `lean_same` | 0.009 s | 0.511 s | over 6 s |
| `lean_fin` | 0.005 s | 0.166 s | over 6 s |
| `repeat_squares`, ordinary loop | 0.006 s | 0.205 s | |
| `repeat_squares`, trial | 0.013 s | 0.833 s | |
| `repeat_squares`, without passes | 3.621 s | over 6 s | |
| `repeat_fin`, ordinary loop | 0.007 s | 0.248 s | |
| `repeat_fin`, trial | 0.024 s | 1.904 s | |
| `repeat_fin`, without passes | 4.964 s | over 6 s | |

- **Not in the script, run once:** `repeated_30` took 24.3 s to extract before and 2.5 s in the trial. The library's `repeated_in` as a native program takes 0.01 s at 100 and 2.12 s at 1,000, because `fin_nat` and `finnat_to_fin` count up from 0 for each element.
- **A first version of the third pass missed equality tests** that stood behind a `let`, and `repeat_fin` stayed slow. It now looks through one.
- **Other programs,** by `compare.py`, before (a0e30dd) and trial. Of 1,382 definitions, 1,131 were refused by both versions, 136 gave the same text, and 107 another text. 98 of the 107 gave equal values: 86 in the script's first run, and 12 by hand on inputs that the script has now too. `BinNat.parityAdd` and eight definitions of `examples/review_protocol` were not run. Newly accepted: `factorial_three_divides_six`, `nat_divides_factorial_mul_factorial_add`, `nat_divides_factorial_sum`, `divides_l_nat_gcd_r`, `nat_divides_l_gcd`, `nat_divides_l_gcd_l` and `NatClient.exfalso`. Newly refused: `Hierarchy.Fin.contr_fin1`, whose own type mentions `Fin 1`. Left out were 689 definitions.
- **Not run on the trial:** the repository's tests and gates, which need the proofs. `Extract/Reduce/Sound.lean` and one check in `FeijoaTests/Negative.lean` do not build with it.
- **Found:** [#623](https://github.com/d2b4/feijoa/issues/623). The checker computes a recursive result again at each use, so its time can double with each step. Deciding `repeated_in` by computation took 0.3, 1.1, 3.5 and 12 s at 11, 13, 15 and 17, and up to 11.2 GB.
- **Refusals, tried after the trial.** `refusals.patch` is the limit of 1,000 failed attempts, without proofs, against `main` at `648af6a`. `refusals.py` writes programs in which a function that cannot be extracted stands inside 4 to 16 levels of calls, and times both extractors. `calls` is a chain of functions, `args` nests the call in arguments, and `pairs` takes parts of nested pairs:

  | Program, levels | `main` | with the limit |
  | --- | ---: | ---: |
  | `calls`, 4, 8, 12, 16 | 0.02, 1.29 s, over 20 s, over 20 s | 0.01 s each |
  | `args`, 4, 8, 12, 16 | 0.01, 0.03, 0.23, 3.54 s | 0.01 s each |
  | `pairs`, 4, 8, 12, 16 | 0.01 s each | 0.01 s each |
  | `refused14`, `refused16` | 0.96, 3.33 s | 0.01 s each |
  | `nat_divides_l_lcm` of the library | 11.4 s | 0.6 s |

- **Programs with and without the limit,** by `compare.py` on 648af6a. Of 1,528 definitions, both versions refuse the same 1,272, with the same error codes, and give the same text for the other 256. Left out were 681 that are only reachable through files that take over 0.6 s to check.
- **The most attempts that an accepted definition needed** inside one attempt that failed, before a later one succeeded, is 7, in `examples/surface/Quotient.fj`. We printed that number from a build with a trace, on the branch of the fix for #593, over 264 accepted definitions. The trace is not kept.
- **What this does not show:** that the changed extractor is correct, or that no program becomes slower.
- **Replay** in about two minutes with a warm build. `Types.lean` alone takes seconds:

  ```sh
  R=$PWD; E=$R/docs/experiments/fin-extraction
  git fetch origin refs/pull/606/head refs/pull/621/head
  git worktree add /tmp/before a0e30dd && git worktree add /tmp/trial a0e30dd && git worktree add /tmp/lib621 d86f4f5
  git -C /tmp/trial apply $E/trial.patch
  for t in before trial; do (cd /tmp/$t && bash scripts/bazel.sh build //:feijoa-unproved && cp -L .bazel/bin/bin/feijoa-unproved /tmp/$t.exe); done
  cd /tmp/before
  bash scripts/bazel.sh run //:lean_env -- lean $E/Types.lean
  bash scripts/bazel.sh run //:lean_env -- python3 $E/measure.py /tmp/lib621/lib /tmp/before.exe /tmp/trial.exe
  python3 $E/compare.py /tmp/before /tmp/before.exe /tmp/trial.exe  # seven minutes
  ```

  The limit on failed attempts is tried the same way: `git worktree add /tmp/main 648af6a` and `/tmp/limit`, `git -C /tmp/limit apply $E/refusals.patch`, a build of each, then `python3 $E/refusals.py` and `compare.py` with the two programs.
