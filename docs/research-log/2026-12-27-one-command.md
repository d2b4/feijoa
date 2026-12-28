# 2026-12-27 — Every check is one command, `bazel test //...`

- **Why:** the merge check was a script of 1,160 lines that called Bazel about ten times and ran some checks itself on every run. The rest of `bazel test //...` was not in it.
- **Change:** the remaining gates are Bazel tests: the toolchain version (`//:toolchain_test`), warnings as errors (`//:warnings_test`), the axiom policy (`//:axioms_test`), the source scan (`//:source_scan_test`), the coverage of the environment audit (`//:env_audit_test`), the test that `feijoa` waits for its proofs (`//:proof_dependency_test`, from #533), the documents (`//:documents_test`) and the syntax of the scripts (`//:syntax_test`). Their Python moved out of `scripts/verify.sh` into `scripts/gates/` with the same checks. `verify.sh` is now `git diff --check` and `bazel test //...`, and `verify.yml` runs the latter.
- **Weekly run:** `verify-cold.yml` runs the same command with no cache, and `//:weekly_tests`: the library gate from source, and `check` against `check --goals` on the whole library.
- **Kept apart:** `bazel.yml` also builds everything again every Monday, to replace what the shared cache holds. A draft folded `verify-cold.yml` into it, to save a second build from nothing each week. That would have tied the check without a cache to the cache's own code and AWS access, so both stay.
- **Differences from the old gates:**
  - `//:warnings_test` covers every Lean module, not only what `//:lean_env` needs. It reads the commands and compiles nothing.
  - `//:axioms_test` reads the messages that Bazel stored when it compiled `Feijoa/Audit.lean`, so the file is not compiled a second time.
  - `//:documents_test` gets the content of the Markdown files and only the names of all others, so an edit to code does not repeat it.
  - The quick gates (toolchain version, warnings, axiom policy, source scan, environment audit, the test that `feijoa` waits for its proofs, documents, syntax) carry the tag `no-remote-cache`. On one machine a pass is reused, but every merge check on GitHub runs them again, as before.
  - `git diff --check` stays outside Bazel. On GitHub it had nothing to compare, because the checkout has no uncommitted change.
  - `FEIJOA_AUDIT_REPLAY=1` became `bazel test //:env_audit_test --test_arg=--replay`.
- **Run time** of `scripts/verify.sh` on a 4-core cloud worker, after a full run:

  | What changed since | Before | After |
  | --- | ---: | ---: |
  | Nothing | 26 s | 0.4 s |
  | A line in a document | not measured | 2 s |
  | A comment in `lib/Numbers/CutsField.fj` | not measured | 16 s |

- **Negative controls:** each of these made its own test fail for the stated reason:
  - one module compiled without warnings as errors;
  - `partial` in a kernel file;
  - a module that nothing imports, and a new program at the end of `BUILD.bazel`;
  - `//:feijoa` without its `proofs`, a rule that ignores them, `//:feijoa-unproved` with them, and an alias and a file group that use it;
  - a wrong theorem count in the capability map;
  - dead links and a broken anchor, in `docs/` and in `lib/`;
  - syntax errors in `tools/`, `bazel/`, `tests/` and `scripts/gates/`.

  `scripts/test-verify-gates.sh` keeps its planted faults, and now also runs the syntax check and the version check on them.
- **Found on the way:** `feijoa-audit --replay` fails on `main` too, with `unknown constant 'Std.HashMap'` for `Feijoa.Frontend.ObjectFile.Encoder`. No gate runs it. The replay starts from `Init`, and the object files (#476) use `Std`.
- **Replay:** `bash scripts/verify.sh`
