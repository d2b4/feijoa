# 2026-12-26 — A Bazel Build beside Lake, with Our Own Lean Rules

- **Change:** the owner asked for a prototype Bazel build that does not use the community's Lean rules. `MODULE.bazel`, the root `BUILD.bazel` and `bazel/` build every Lean module and both programs, and run the unit tests, `feijoa-audit` and its CBV probe, and the checks of `examples/v2/`. Lake stays the supported build, and no merge waits for Bazel. [bazel/README.md](../../bazel/README.md) says how to use it and how it works.
- **Same outputs as Lake:** all 971 files that the release `saved-build` holds for `e1bfae0`, whose Lean sources are those of `50048c7`, are byte-identical in the Bazel build: `.olean` and its parts, `.ir`, `.ilean`, C and the 72 object files. Lake built them on a GitHub machine. The linked programs are not in that release and were not compared.
- **Tests:** 20 of 20 pass on Linux x86-64 with Bazel 9.4.0. `feijoa-audit` reports 43,027 constants and 0 violations with its cost audit pinned, and an `axiom` planted in `Feijoa/Cost/ElabLet.lean` fails it. `verify.sh` was not run: no Lean source or script changed.
- **Clean build:** 24 min 52 s for `bazel build //...`, and 23 min 15 s for `bazel test //...` with a disk cache being filled, one run each on 4 cores and 15 GB. Lake was not timed on that machine. Both runs also compiled the 56 modules of `feijoa` a second time, for the program that a build step runs; that is fixed since, and the fixed rules were not timed from scratch.
  - The longest chain of modules that wait for each other took 22 to 23 of those minutes, so more cores would save little. Most of it is `Rules/Judgments` (116 s), `Rules/Stability/{SigFace,DSubst,TRen,TSubst}` (269, 112, 104 and 99 s) and `Rules/Inversion/{CtxCong,Presup}` (103 and 82 s).
- **After an edit:**

| Edit, then build | Modules compiled | Time |
| --- | --- | --- |
| None, `bazel test //...` | 0 | 0.4 s |
| A comment in `Syntax/Cof.lean`, a `module` file; `Rules.Stability` and `Rules.CofDec` | 1 | 5.8 s |
| A comment at the end of `CLI/Json/Defs.lean`, an ordinary file; `//:feijoa` | 1, plus `Syntax/Cof` for undoing the row above | 2.7 s |
| A new file and an import of it in `FeijoaTests/Sha256.lean` | 2 | 1.2 s |

- **Failures that name their cause:** a `sorry`, a failing proof, an import of a missing module, a malformed header, an import cycle, and an `include_str` file that `BUILD.bazel` does not list.
- **What differs from Lake:**
  - A `module` file's compilation sees only the public `.olean` of its imports. Lake also passes `.olean.server` and `.ir`, without tracking them (`Lake/Build/Module.lean` of Lean 4.36.0 calls this "too dangerous").
  - The sandbox makes an undeclared input an error. It found one here: `examples/v2/Hopf.fj` needs `examples/v2/LoopSpace.fj`.
  - Lake recompiles only what changed too, so inside one checkout the gain over Lake is in the tests, whose results are also reused. Between checkouts it is the shared cache.
- **A second worktree with the same disk cache:** `bazel test //...` at the same commit took 19 s with a new Bazel server and output directory: 510 results came from the cache, and nothing was compiled or tested again. The cache is 1.7 GB, and Lean was already downloaded. Lake 5 has an artifact cache as well (below). Adding or removing the `--disk_cache` option makes Bazel run every action again once, so it belongs in `.bazelrc.user`, not on some command lines.
- **After review (same day):**
  - **A false axiom passed.** The first `.fj` tests read only the exit status of `feijoa check`, which is 0 for a file with an `axiom`. Planted in `examples/v2/Identity.fj`, `axiom cheat : Empty` and a theorem from it passed. Now each target fails on an assumption that it does not allow; that plant fails, and so does an axiom in an import that the module does not use. All 111 modules are clean.
  - **A target per `.fj` module.** The 85 library modules and 26 examples each depend only on their imports. A comment in `lib/Combinatorics/Cantor.fj` rechecks 2 of the 111. One in `lib/Foundations/Logic.fj` can reach 74, and one in `Prelude.fj` 97.
  - **Cost.** Each check covers the module's imports from source again: 108 checks took 798 s of action time, 3 min 25 s on 4 cores. `Lib.fj`, which imports the whole library, takes 57 s alone.
  - **CI.** `bazel.yml` runs weekly from scratch. Its first run on GitHub, on 2026-12-27, passed in 55 minutes ([run](https://github.com/d2b4/feijoa/actions/runs/52028821586)).
  - **Lake's cache.** The reviewer filled Lake's artifact cache from `saved-build`, and an empty worktree then built the library, the cost proofs and `feijoa` in 0.3 s. So a shared cache alone is no reason to prefer Bazel for the Lean code; managing `.fj` builds is.
- **What would decide the next step:** whether projects that build with `feijoa` need Bazel's targets and its reuse of unchanged checks. If not, `bazel/` and the BUILD files can be deleted without touching anything else.
- **Replay:** `bazel test //...` on this commit. For the comparison, unpack `feijoa-build-e1bfae00a68d.tar.xz` from the release and compare each file under `.lake/build/{lib/lean,ir}` with its path under `.bazel/bin` (`X.c.o.export` is `X.o` there).
