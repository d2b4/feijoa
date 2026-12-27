# 2026-12-27 — What a Bazel build does after a failed step

- **Question:** what may a reader conclude from a file that a Bazel build of `.fj` modules left behind? [The specification](../design/specification.md#what-a-bazel-build-guarantees) states the answer.
- **Method,** at `33b2596`, before [#522](https://github.com/d2b4/feijoa/pull/522) added the goal pass: a scratch package `t/` with three `fj_module` targets, where `C` imports `B` and `B` imports `A`, on Bazel 9.4.0 in its Linux sandbox. Each row starts from a build of `//t:C` that succeeded.

| Change | Result |
| --- | --- |
| None: `bazel aquery` on the steps of `C` | Elaborating `C` reads `C.fj`, `A.fji` and `B.fji`. Checking `C` reads the three sources and the three core files. No step reads the check result of an import. |
| A target for `B` that does not name `A` | Its elaboration fails with `MISSING_INTERFACE`. |
| `B` imports `C` too | Bazel reports the cycle and runs no step. |
| `A` gets a definition with an unknown name | Elaborating `A` fails, and nothing runs for `B` or `C`. `A.fji` and `A.fjo` are gone from `.bazel/bin/t`, but `B`'s files and `C.checked` from the earlier build are still there. |
| `A` gets an axiom that no target allows | `A`, `B` and `C` are elaborated, and all three checks fail. `C.checked` is gone. |
| The same, `B` uses the axiom, and only `B`'s target allows it | `//t:B` builds, although `//t:A` fails. |

- **The proofs about the checker:** `Main.lean` does not import them (since [#149](../research-log.md)), and `bazel query 'somepath(//:Main, //:Feijoa.CLI.Check.Sound)'` is empty. With `example : False := trivial` added to `Feijoa/CLI/Check/Sound.lean`, `bazel build //lib:Foundations.Logic` still succeeded at `33b2596`, although the specification said that `feijoa` is compiled from modules that include these proofs.
- **Change:** the step that links `feijoa` now takes the compiled `Feijoa.Audit` as an input, without passing it to the linker. The same test makes `//lib:Foundations.Logic` fail. The program's bytes stay the same (SHA-256 `43f30246…` before and after), so no `.fj` check runs again because of a changed proof. Gate `[5/7]` of `scripts/verify.sh` now fails if the link step stops waiting for the proofs, or if a target uses `//:feijoa-unproved`.
- **Run time,** on 4 cores after a theorem was added to `Feijoa/Kernel/Conv/Core.lean`: 13 s for `//:feijoa-unproved`, which does not wait for the proofs, and 171 s for `//:feijoa`, which compiles the proofs that rest on that file. With nothing cached, `//:feijoa` needs all the proofs. [#149](../research-log.md) measured more than 35 minutes of processor time for them, on Lake.
- **Not covered:** a machine without a sandbox, and a step that reads a file outside the repository by its full path.
- **Replay:** put `A.fj`, `B.fj` and `C.fj` in `t/` with a `BUILD.bazel` that calls `fj_module(name = "C", src = "C.fj", root = "t", deps = [":B"])` and the same for the others, build `//t:C`, and make the changes above.
