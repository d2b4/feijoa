# 2026-12-27 — The check before a merge moves to Bazel

This ends the trial that [the entry on `verify.sh` with a Bazel build](2026-12-27-verify-on-bazel.md) left open. That entry asked for about 10 runs on `main` before the owner's decision. The decision came after three.

- **Decision (owner, 2026-12-27):** the check before a merge builds with Bazel and reuses what CI on `main` has built. [#482](https://github.com/d2b4/feijoa/pull/482), which made the change, gives the owner's reason: slow checks hold up every merge. The message asking for it is not quoted there. The same day, about checking #474 and #481, the owner wrote: "You can go ahead and use verify.yml as long as it is using the bazel build cache".
- **Trial runs on `main`:** ten started. Newer merges cancelled seven, and the other three passed `verify.sh` and `verify-lib.sh`:

  | Run | Commit | Time | Compared with Lake's build |
  | --- | --- | --- | --- |
  | [52045318096](https://github.com/d2b4/feijoa/actions/runs/52045318096) | `5ae4c12` | 66 min, from scratch | nothing: the release `saved-build` had no Lake build of this commit |
  | [52050996222](https://github.com/d2b4/feijoa/actions/runs/52050996222) | `3ade32c` | 40 min | 978 of 978 compiled files identical |
  | [52055636819](https://github.com/d2b4/feijoa/actions/runs/52055636819) | `2fe74e0` | 9 min | nothing, for the same reason |

  So the evidence that both tools compile the same files is one run on GitHub, and the comparison in the earlier entry. The comparison step passed with only a warning when it had nothing to compare.
- **Run time:** the last two `verify.yml` runs that built with Lake and still had the slow `[#414]` section took 33 and 36 min. The first on Bazel took 13 min ([run 52056174785](https://github.com/d2b4/feijoa/actions/runs/52056174785)). That difference comes from [#477](2026-12-27-goal-pass-corpus.md), which shortened the section, and not from Bazel: with Lake and #477, a run took 11 min 27 s ([run 52051435413](https://github.com/d2b4/feijoa/actions/runs/52051435413)). Neither of these two branches changed a Lean file. How the tools compare after a change to Lean files was not measured.
- **What would reverse this:** a `verify-cold.yml` run, which uses no cache, that fails on a commit where the cached steps passed, or any cached result found to be wrong. `verify-cold.yml` has not run on a Bazel build yet; its first run is on Monday 2026-12-28. Until Lake is removed, going back takes a revert of the `verify.yml` part of #482.
- **Removed:** `scripts/compare-lake-bazel.py`, which only the trial workflow ran. Its last version is on `main` at `6b41d12`.
- **Replay:** the logs of the three runs, under the step "Compare the compiled files with Lake's". To compare again, take the script from `6b41d12`; its docstring says how to run it.
