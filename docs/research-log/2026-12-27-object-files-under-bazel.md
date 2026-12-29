# 2026-12-27 — Object Files Under Bazel: What an Edit Runs Again

- **Finding:** after a comment or a proof is edited, Bazel elaborates only the edited module again. It still checks that module and everything that imports it. The digests in core files do not add a step.
- **Change:** `fj_module` in [`bazel/feijoa.bzl`](../../bazel/feijoa.bzl) elaborates each module once, against its imports' interface files, and runs the full check on the stored core. Before, it checked each module and its imports from source.
- **An edit to `lib/Foundations/Logic.fj`**, which 73 of the other 110 modules import, on a 4-core cloud container with Bazel 9.4.0:

  | Edit | Elaborations | Checks | Time |
  | --- | ---: | ---: | ---: |
  | A comment | 1 | 74 | 30 s |
  | The proof of `false_ne_true` | 1 | 74 | 31 s |
  | A new `def` | 74 | 74 | 51 s |

  The checks run again because the full check reads the sources and the core files of all imports. They would stop only when a check can take its imports as given, which [has to be proved first](../design/object-files.md#what-has-to-be-proved). (It has been since: [2026-12-28](2026-12-28-separate-checks-under-bazel.md).)
- **The digests cost no step.** With the same rules and core files without digests, the comment edit also ran 76 of Bazel's processes: the same 75 steps and one of Bazel's own. An edit that moves no line used to leave the core file as it was, and now changes it, but the check reads the source and ran in any case.
- **Everything from nothing:** 111 elaborations took 71 s of work and 111 checks 104 s, 85 s in all, measured before the digests were added. A reviewer measured 84 s, 115 s and 55 s with them, on another 4-core machine. Checking each module from source, as the rules did before, took 13 minutes of processor time, according to `bazel/README.md` before this change.
- **Replay:** `bash scripts/bazel.sh build //lib/... //examples/...`, edit the file, and run the same command with `--execution_log_json_file=<file>`. Count the entries by `mnemonic`: `FeijoaElaborate` and `FeijoaCheck`.
