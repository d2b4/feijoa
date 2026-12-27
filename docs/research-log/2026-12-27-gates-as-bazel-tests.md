# 2026-12-27 — The library gate and the gates' self-tests as Bazel tests

- **Why:** when nothing that Bazel builds had changed, `verify.yml` still took 3 min 49 s ([run 52072670488](https://github.com/d2b4/feijoa/actions/runs/52072670488)). About 2 min of that were gates outside Bazel's dependency graph, which ran every time.
- **Change:** three new targets run the existing scripts in the sandbox of [gate_test.bzl](../../bazel/gate_test.bzl). `//:verify_gates_test` runs `scripts/test-verify-gates.sh`, `//:library_gate_test` runs `scripts/verify-lib.sh`, and `//:library_gate_self_test` runs that with `--self-test`. `verify.sh` also takes the call-by-value probe from its existing target, `//:cbv_probe_test`. No check was removed.
- **Run time:** on a 4-core cloud worker, with the build in place and nothing changed, `scripts/verify.sh` takes 18 s and the library gate under 1 s. When they run, the three take 35 to 44 s, 54 s and 15 s.
- **What runs again:** a change to `lib/` runs the library gate, but not the two self-tests. A changed Lean module runs the gates' self-tests, which load all of them.
- **Negative controls:** a ledger row marked `pending` fails `library_gate_test` with `[LEDGER]`, and the other tests stay cached. With `docs/capability-map.md` left out of the declared files, `verify_gates_test` fails with `FileNotFoundError`. With the message of the `sorryAx` check changed in `verify.sh`, `verify_gates_test` fails at that control.
- **Still outside Bazel:** the axiom policy, the source scan, the compiled-environment audit, the document checks and `git diff --check`.
- **Replay:** `bash scripts/bazel.sh test //:verify_gates_test //:library_gate_test //:library_gate_self_test`, and the edits above.
