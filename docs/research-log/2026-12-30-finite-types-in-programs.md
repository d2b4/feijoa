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
- **Nested programs, tried after the trial.** `refusals.patch` is the list of failures, without proofs, against `main` at `648af6a`. `refusals.py` writes programs with 6, 12 and 24 levels around one of three functions, and times both extractors. `bad` cannot be extracted. `fins` and `slots` can be for a known `n`. The table gives seconds, and each program was stopped after 20 s. The results of all runs were right.

  | Program | `main`, 6 | `main`, 12 | `main`, 24 | list, 6 | list, 12 | list, 24 |
  | --- | ---: | ---: | ---: | ---: | ---: | ---: |
  | `bad`, `same`, refused | 0.11 | over 20 | over 20 | 0.03 | 0.02 | 0.02 |
  | `bad`, `chain`, refused | 0.12 | over 20 | over 20 | 0.02 | 0.02 | 0.03 |
  | `bad`, `both`, refused | 8.97 | over 20 | over 20 | 0.03 | 0.04 | 0.08 |
  | `bad`, `pairs`, refused | 0.01 | 0.01 | 0.01 | 0.01 | 0.02 | 0.01 |
  | `bad`, `args`, refused | 0.01 | 0.24 | over 20 | 0.01 | 0.01 | 0.01 |
  | `bad`, `lets`, refused | 0.02 | 0.03 | 0.03 | 0.01 | 0.01 | 0.01 |
  | `bad`, `twice`, refused | 0.13 | over 20 | over 20 | 0.01 | 0.01 | 0.01 |
  | `fins`, `same`, refused | 0.09 | over 20 | over 20 | 0.01 | 0.01 | 0.02 |
  | `fins`, `chain`, refused | 0.39 | over 20 | over 20 | 0.02 | 0.05 | 0.16 |
  | `fins`, `both`, refused | over 20 | over 20 | over 20 | 0.03 | 0.07 | 0.89 |
  | `fins`, `pairs`, refused | 0.01 | 0.01 | 0.01 | 0.02 | 0.02 | 0.02 |
  | `fins`, `args`, refused | 0.01 | 0.19 | over 20 | 0.01 | 0.02 | 0.02 |
  | `fins`, `lets`, refused | 0.08 | over 20 | over 20 | 0.01 | 0.01 | 0.03 |
  | `fins`, `twice`, refused | 0.03 | 19.19 | over 20 | 0.02 | 0.01 | 0.02 |
  | `slots`, `same`, refused | 0.10 | over 20 | over 20 | 0.01 | 0.02 | 0.01 |
  | `slots`, `chain`, refused | 6.45 | over 20 | over 20 | 0.01 | 0.02 | 0.03 |
  | `slots`, `both`, refused | over 20 | over 20 | over 20 | 0.04 | 0.05 | 0.08 |
  | `slots`, `pairs`, refused | 0.02 | 0.02 | 0.02 | 0.01 | 0.02 | 0.02 |
  | `slots`, `args`, refused | 0.04 | 0.32 | over 20 | 0.01 | 0.01 | 0.02 |
  | `slots`, `lets`, refused | 1.90 | over 20 | over 20 | 0.01 | 0.03 | 0.05 |
  | `slots`, `twice`, refused | 0.05 | 19.92 | over 20 | 0.01 | 0.02 | 0.03 |
  | `fins`, `same`, at 3 | 0.27 | over 20 | over 20 | 0.01 | 0.01 | 0.01 |
  | `fins`, `chain`, at 3 | 1.56 | over 20 | over 20 | 0.02 | 0.04 | 0.17 |
  | `fins`, `both`, at 3 | over 20 | over 20 | over 20 | 0.04 | 0.11 | 0.93 |
  | `fins`, `pairs`, at 3 | 0.01 | 0.01 | 0.01 | 0.01 | 0.02 | 0.03 |
  | `fins`, `args`, at 3 | 0.01 | 0.35 | over 20 | 0.01 | 0.02 | 0.02 |
  | `fins`, `lets`, at 3 | 0.17 | over 20 | over 20 | 0.01 | 0.02 | 0.04 |
  | `fins`, `twice`, at 3 | 0.20 | over 20 | over 20 | 0.01 | 0.15 | over 20 |
  | `slots`, `same`, at 3 | 0.23 | over 20 | over 20 | 0.02 | 0.01 | 0.02 |
  | `slots`, `chain`, at 3 | 15.41 | over 20 | over 20 | 0.01 | 0.02 | 0.03 |
  | `slots`, `both`, at 3 | over 20 | over 20 | over 20 | 0.02 | 0.03 | 0.10 |
  | `slots`, `pairs`, at 3 | 0.01 | 0.02 | 0.02 | 0.01 | 0.01 | 0.02 |
  | `slots`, `args`, at 3 | 0.03 | 0.68 | over 20 | 0.01 | 0.02 | 0.02 |
  | `slots`, `lets`, at 3 | 3.90 | over 20 | over 20 | 0.02 | 0.03 | 0.06 |
  | `slots`, `twice`, at 3 | 0.15 | over 20 | over 20 | 0.02 | 0.09 | over 20 |

- **A first version had a limit** in place of the list, and refused a program after 1,000 failed attempts. It refused six functions that pass a 3 on to a sum over `Fin n`, which `main` extracts ([#632](https://github.com/d2b4/feijoa/issues/632)). The program of that issue takes 18.17 s on `main` with 12 functions, and 0.03 s with the list, also with 16.
- **Single programs,** `main` and list: `refused14` 0.88 and 0.01 s, `refused16` 3.48 and 0.01 s, and `nat_divides_l_lcm` of the library 11.5 and 0.4 s. All three are refused by both.
- **The slow case that is left** is `twice`, extracted. At 16 and 20 levels it takes 0.9 and 9 s with the list. In all of seven samples of the call stack at 20 levels, `whnfTm` was running, the evaluator that the checker uses too. `feijoa check` of the same values, written as definitions with a theorem about the last, takes 0.02, 0.10 and 0.31 s at 12, 14 and 16 levels. An earlier version of the patch translated the value of a `let` before the body and took 4.2 s at 16. The review of [PR 625](https://github.com/d2b4/feijoa/pull/625) added the trial of PR 633 to the patch: 20 levels took 14.58 s, and 8.94 s without it. [#636](https://github.com/d2b4/feijoa/issues/636) holds this case.
- **Programs that are newly extracted,** because a value is translated after the body. The review of PR 625 found them. `bad` cannot be translated, and `fins` needs a known number:

  | Program | `main` | list |
  | --- | --- | --- |
  | `let n := bad 3 in fins n` | refused | 4 |
  | `let n := bad 2 in add (fins n) 5` | refused | 8 |
  | `fins (bad 3)` | refused | 4 |
  | `let n := bad 3 in add (fins n) n` | refused | refused |

  In our build of the later steps, where `Fin n` is a number, all four are refused again.
- **Programs with and without the list,** by `compare.py` on 648af6a: of 1,497 definitions, both versions refuse the same 1,246, with the same error codes, and give the same text for the other 251. Left out were 712 that are only reachable through files that take over 0.6 s to check. The number of definitions differs from run to run, because it depends on the load of the machine.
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

  The list of failures is tried the same way: `git worktree add /tmp/main 648af6a` and `/tmp/list`, `git -C /tmp/list apply $E/refusals.patch`, a build of each, then `python3 $E/refusals.py` and `compare.py` with the two programs.
