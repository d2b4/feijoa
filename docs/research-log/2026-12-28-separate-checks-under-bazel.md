# 2026-12-28 — With Separate Checks, an Edited Proof Checks One Module Again

- **Finding:** after a comment or a proof is edited, Bazel elaborates and checks only the edited module. No other module is checked, and no join runs.
- **Change:** `fj_module` in [`bazel/feijoa.bzl`](../../bazel/feijoa.bzl) runs `feijoa check-module` on each module and `feijoa join` on its check and those of its imports. Before, it ran a full check of the module and its imports.
- **An edit to `lib/Foundations/Logic.fj`**, which 118 of the 159 modules of `lib/` and `examples/` import, directly or not. The `.fj` files are those of `6aa2b27`; #553 has added modules since, so a replay on a later commit counts more. One run each on a 4-core cloud worker with Bazel 9.4.0:

  | Edit | Checks before | Checks and joins now | Time before | Time now |
  | --- | ---: | ---: | ---: | ---: |
  | A comment | 119 | 1 and 0 | 55.7 s | 0.4 s |
  | The proof of `false_ne_true` | 119 | 1 and 0 | 51.1 s | 0.4 s |
  | A new `def` | 119 | 119 and 119 | 78.2 s | 36.0 s |
  | A new `def` in `Foundations.Prelude`, which 144 modules import | 145 | 145 and 145 | 82.1 s | 38.8 s |

  The first two edits elaborate one module, and the others elaborate as many as they check, before and now. A new `def` still runs every importer again, because its checked interface changes.
- **The results are the same.** The check results of all 132 library modules have the same bytes as those of the full check.
- **What now takes the time** after a new `def` is elaboration: the longest chain of steps takes 28 of the 36 s. [Writing interfaces before proofs](../design/object-files.md#elaborating-modules-in-parallel) would shorten it.
- **Replay:** `bash scripts/bazel.sh build //lib/... //examples/...`, edit the file, and run the same command with `--execution_log_json_file=<file>`. Count the entries by `mnemonic`: `FeijoaElaborate`, `FeijoaCheck` and `FeijoaJoin`.
