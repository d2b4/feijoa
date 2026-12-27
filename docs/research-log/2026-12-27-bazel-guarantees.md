# 2026-12-27 — What a Bazel build does after a failed step

- **Question:** what may a reader conclude from a file that a Bazel build of `.fj` modules left behind? [The specification](../design/specification.md#what-a-bazel-build-guarantees) states the answer.
- **Method:** a scratch package `t/` with three `fj_module` targets, where `C` imports `B` and `B` imports `A`, on Bazel 9.4.0 in its Linux sandbox. Each row starts from a build of `//t:C` that succeeded.

| Change | Result |
| --- | --- |
| None: `bazel aquery` on the steps of `C` | Elaborating `C` reads `C.fj`, `A.fji` and `B.fji`. Checking `C` reads the three sources and the three core files. No step reads the check result of an import. |
| A target for `B` that does not name `A` | Its elaboration fails with `MISSING_INTERFACE`. |
| `B` imports `C` too | Bazel reports the cycle and runs no step. |
| `A` gets a definition with an unknown name | Elaborating `A` fails, and nothing runs for `B` or `C`. `A.fji` and `A.fjo` are gone from `.bazel/bin/t`, but `B`'s files and `C.checked` from the earlier build are still there. |
| `A` gets an axiom that no target allows | `A`, `B` and `C` are elaborated, and all three checks fail. `C.checked` is gone. |
| The same, `B` uses the axiom, and only `B`'s target allows it | `//t:B` builds, although `//t:A` fails. |

- **The proofs about the checker:** `bazel query 'somepath(//:Main, //:Feijoa.CLI.Check.Sound)'` is empty, so the `feijoa` program does not depend on them. With `example : False := trivial` added to `Feijoa/CLI/Check/Sound.lean`, `bazel build //lib:Foundations.Logic` succeeds and `bazel build //:FeijoaAudit` fails. The specification used to say that the program is compiled from modules that include these proofs. That was wrong.
- **Not covered:** a machine without a sandbox, and a step that reads a file outside the repository by its full path.
- **Replay:** put `A.fj`, `B.fj` and `C.fj` in `t/` with a `BUILD.bazel` that calls `fj_module(name = "C", src = "C.fj", root = "t", deps = [":B"])` and the same for the others, build `//t:C`, and make the changes above.
