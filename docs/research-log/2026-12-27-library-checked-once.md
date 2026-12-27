# 2026-12-27 — A library change elaborates each changed module once, not the whole library four times

- **Why:** Bazel already elaborated each `.fj` module once and stored the result, but the tests did not use it. After any change to `lib/`, the library gate and `[#414]` in `tests/boundaries.sh` elaborated all of `lib/` from source four times, about 50 s each.
- **Library gate:** `//:library_gate_test` passes the stored core files to `verify_lib.py` with the new option `--object-files`. The matcher and the kernel still run on every module, and `feijoa` refuses a core file that was not made from the source in front of it. `scripts/verify-lib.sh` still works from source by default, and `verify-cold.yml` runs it so every week.
- **`[#414]`:** building an `fj_module` now also runs `fj-goals` ([tools/FjGoals.lean](../../tools/FjGoals.lean)), which runs the goal pass of `check --goals` on that one module. The pass must accept the module, find no goal, and give importers the same interface file as `feijoa elaborate`. Since the interfaces agree for every module, a pass over a module with all its imports should see the same as these separate runs. That a module gets the same answer in a larger load as alone is tested (`FeijoaTests/V2/ImportLocality.lean`), not proved. For this, the step for one module became a function of its own in `Elab.lean`, `inspectV2BlockGoals`.
- **What `tests/goal_parity.py` still does:** it compares the exit codes of the two commands on the examples, except `LinarithCorpus` (40 s), and tests that `fj-goals` rejects what it should. The examples reach 46 of the 109 library modules. The weekly run compares the two commands on `lib/Lib.fj` and `LinarithCorpus`, from source (`tests/goal_parity.py --whole`).
- **The 600 s budget still covers elaboration.** Bazel's step writes the processor time that elaborating a module took beside its object files, and the library gate adds up these times and its own run. For 119 modules that was 38 s and 7 s. A step stops after 600 s of processor time, so a module whose elaboration hangs fails the build. A slower `feijoa` is another program, so Bazel elaborates every module again with it and the times are current.
- **Run time** on a 4-core cloud worker:

  | Test | Before | After |
  | --- | ---: | ---: |
  | `//:library_gate_test` | 53 s | 7 s |
  | `//:boundaries_library_test` | 100 s | 16 s |

  Elaborating, checking and comparing all 136 modules from nothing takes 78 s. After an edit, only the changed module and those that import it run again.
- **Negative controls:** with the goal pass changed so that it no longer retries a declaration as `check` does (`elabWithSameHeadFallback`), the build fails on `Numbers.CutsBoxDecide`. The self-test of the library gate has seven new runs: recorded times that exceed the budget, a missing time, a missing core file, core files of an older source, a false theorem and an axiom in the core files are each refused for that reason, and a good run elaborates no library module. With `--budget 20` the real library fails with `BUDGET`, and with a limit of 1 s per module the build stops on `Numbers.CutsAdd`.
- **Replay:** `bash scripts/bazel.sh test //:library_gate_test //:library_gate_self_test //:boundaries_library_test //lib/... //examples/...`
