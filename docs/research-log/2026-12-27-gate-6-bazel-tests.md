# 2026-12-27 — Gate [6/7] as two Bazel tests

- **Why:** `tests/extraction.sh` and `tests/boundaries.sh` took 7 min 53 s of the 12 min 38 s of the `verify.yml` run that decided [#482](https://github.com/d2b4/feijoa/pull/482) ([run 52056174785](https://github.com/d2b4/feijoa/actions/runs/52056174785)), although that change touched nothing that they read.
- **Change:** on a Bazel build, `scripts/verify.sh` runs them as `//:extraction_test` and `//:boundaries_test`. Bazel runs each again only when a file declared for it, the `feijoa` program or a compiled module that it imports changes. A result can be reused only if that list is complete, so the script runs in a new directory that holds copies of the declared files and nothing else of the repository.
- **Run time:** on a 4-core cloud worker, 296 s for `boundaries_test` and 182 s for `extraction_test` when they run. They are read from the cache when only documents change.
- **Negative controls:**
  - A file that a script needs and that is not declared: with `scripts/bench.sh` removed from the `boundaries` row in `BUILD.bazel`, `bazel test //:boundaries_test` fails with `No such file or directory`.
  - A changed input: after a comment is added to `lib/Lib.fj`, `boundaries_test` runs again. After a line is added to `docs/vision.md`, it is reported as `(cached)`.
  - An undeclared file in sight: the `[test-runner]` section of `tests/boundaries.sh` fails with `UNDECLARED_FILES_VISIBLE` if a Bazel test sees `Main.lean`, `docs/` or another file that it does not declare. With a line in `bazel/gate_test.sh` that also copies `Main.lean`, it fails for that reason.
  - A failing script: `bash tests/boundaries.sh --filter nonesuch`, which matches no section, exits with 3, Bazel's code for a failed test.
- **Not covered:** the sandbox leaves the rest of the machine readable, so a script that read a file by an absolute path, or that depends on the machine's own Python or shell tools, could keep an old pass. No script uses such a path today. `verify-cold.yml` reuses nothing and runs both every week.
- **Also found:** gate `[7/7]` ran `bash -n scripts/*.sh tests/*.sh`. Bash reads only the first file and takes the others as arguments, so one script was checked. It now checks each file.
- **Replay:** `bash scripts/bazel.sh test //:extraction_test //:boundaries_test` at the merge commit of [#486](https://github.com/d2b4/feijoa/pull/486), and the edits above. `--nocache_test_results` runs the tests even if nothing changed.
