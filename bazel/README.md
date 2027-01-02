# Bazel build

This is Feijoa's only build ([why](../docs/decisions/adr-38-bazel-only-build.md)), with rules written for this repository. The check before a merge is `scripts/verify.sh`, which is `bazel test //...` and two comparisons with other commits ([how](#the-checks-as-bazel-tests)). The workflow [bazel.yml](../.github/workflows/bazel.yml) runs `bazel test //...` on `main` after each merge and every Monday; `gh workflow run bazel.yml --ref <branch>` runs it by hand. Measurements are in the [research log](../docs/research-log/2026-12-26-bazel-prototype.md).

## Use

`bash scripts/bazel.sh` downloads the Bazel that `.bazelversion` names, checks its hash, and runs it; `bazel` below stands for that. [Bazelisk](https://github.com/bazelbuild/bazelisk) reads the same file and works too. Bazel downloads Lean itself, so Elan is not needed.

```sh
bazel build //:feijoa                        # the program: .bazel/bin/bin/feijoa
bazel build //:feijoa-unproved               # the same, without waiting for the proofs that its checker is sound
bazel build //:Feijoa.Kernel.Conv            # one module and what it imports
bazel test //...                             # everything: Lean, unit tests, audits, every .fj module of lib/ and examples/, extraction
bazel build //examples:Surface.LoopSpace          # check one .fj module; //lib:modules checks the library
bazel build //lib/...                        # the library, and the files that make the agent server's first check faster
bazel test //:unit_tests                     # the FeijoaTests modules
bazel run //:buildifier                      # format the Bazel files and fix lint; `bazel test //...` checks both
bazel run //:feijoa -- check --root "$PWD/lib" "$PWD/examples/surface/LoopSpace.fj"
bazel run //:lean_env -- lean "$PWD/Probe.lean"  # with every module built
bazel build --output_groups=log //:Feijoa.Audit   # the #print axioms report: .bazel/bin/Feijoa/Audit.log
bazel query 'rdeps(//:Feijoa + //:Main, //:Feijoa.Syntax.Cof)'  # the Lean modules that an edit can reach
bazel query 'rdeps(//lib:all + //examples:all, //lib:Foundations.Logic)'  # the same for .fj modules
```

While a change to the checker leaves a proof broken, `//:feijoa` does not build, and neither does any `.fj` target. To try the changed checker on the library, build `//:feijoa-unproved` and run `python3 scripts/verify_lib.py --feijoa-bin .bazel/bin/bin/feijoa-unproved`.

To share finished work between clones and worktrees, put this in `.bazelrc.user`, which Git ignores:

```text
build --disk_cache=~/.cache/feijoa-bazel
```

Set it before the first build and leave it: adding or removing it later rebuilds everything once.

## The checks as Bazel tests

`bazel test //...` is every check of the repository except two that need git: `git diff --check`, and [`cost_list.py`](../scripts/gates/cost_list.py), which refuses a new line on the list of functions without a bound. `bash scripts/verify.sh` runs those two and then this. [organization.md](../docs/organization.md#verification-gates-scriptsverifysh) lists the gates and their tests.

A gate that is a script is a `gate_test` ([gate_test.bzl](gate_test.bzl)). It runs in a copy of the files that [BUILD.bazel](../BUILD.bazel) declares for it, so a file that the script needs and that is not declared fails the test. A pass is reused until one of those files, or a compiled module that the script imports, changes. Some details:

- **The quick gates run in every merge check:** the toolchain version, warnings as errors, the axiom policy, the source scan, the environment audit, the test that `feijoa` waits for its proofs, the documents and the syntax of the scripts. The tag `no-remote-cache` keeps their passes out of the shared cache, so a pass is reused only on the machine that ran the test. Most of them use the machine's own Python and shell tools, which Bazel does not track.
- **`tests/extraction.sh` and `tests/boundaries.sh`** are two tests each. `//:extraction_library_test` and `//:boundaries_library_test` run the sections marked `# Reads lib/.`, and `//:extraction_test` and `//:boundaries_test` run the others, without `lib/`. `bash tests/boundaries.sh --filter <label>` runs some sections only.
- **`//:documents_test`** reads every Markdown file. A link may name any file, so it also gets the names of all files, but not their contents.
- **`//:env_audit_test`** audits every `lean_binary` of the root package that `not_audited` does not name, so a new program is included without an edit.
- **`//:proof_dependency_test`** fails if the step that links `//:feijoa` does not read `//:Feijoa.Audit`, or if any target of the root package uses `//:feijoa-unproved`. It looks at the build and compiles nothing.
- **`//:weekly_tests`** repeat work that `//...` has done in another way. `//:library_gate_source_test` and `//:goal_parity_whole_test` elaborate the library from source again, and `//:kernel_replay_test` sends every compiled Lean declaration to Lean's kernel again. Only the weekly [verify-cold.yml](../.github/workflows/verify-cold.yml) asks for them, so they are `manual`.

Scripts that run outside Bazel, such as `scripts/bench.sh`, source [scripts/bazel-env.sh](../scripts/bazel-env.sh), which builds `//:lean_env` and sets `FEIJOA_BUILD` to the folder with the compiled modules and the programs. Take compiled modules from the runfiles of `//:lean_env` and not from `.bazel/bin`. Bazel leaves out of `.bazel/bin` the files that it only found in a cache, and keeps there the outputs of deleted sources.

## Shared cache

[cache/relay.py](cache/relay.py) lets CI and cloud workers share finished steps through S3. Runs of [bazel.yml](../.github/workflows/bazel.yml) on `main` fill it, and runs on any branch read it. S3 deletes a result 30 days after it was written, so its weekly run reads nothing and writes everything again. `scripts/bazel.sh` starts it when `FEIJOA_CACHE` is set:

```sh
FEIJOA_CACHE=worker bash scripts/bazel.sh test --remote_download_outputs=minimal //...
```

| `FEIJOA_CACHE` | Reads | Writes |
| --- | --- | --- |
| `worker` | what CI on `main` and other workers built | the workers' area |
| `ci-main` | what CI on `main` built | `main`'s area |
| `read` | what CI on `main` built | nothing |
| unset | nothing: the command runs unchanged | nothing |

`verify.yml`, the check before a merge, must use `read`. A step's result is taken on trust, so what a worker wrote may guide another worker but may not decide a merge. AWS enforces the same limits.

A session whose network proxy cannot sign S3 requests, such as an Antigravity one, also needs the address of the sponsor's storage API, which is not public, in a variable whose name ends in `STORAGE_API_URL`. The relay sends it the value of the variable with the same name but `TOKEN` for `URL`, a placeholder that the session's proxy replaces with the real token. The relay then asks that API for S3 links, for many files at a time. Through it a worker can add files to the workers' area but not replace them.

Without `--remote_download_outputs=minimal`, `bazel test //...` downloads every output, about 1.8 GB before compression.

With any of the three modes set, the command also gets `--jobs` of at least 16, because each download takes one of Bazel's jobs. With the storage API it is at least 64, so that more files share a request. So Bazel reports 16 or 64 jobs on a 2-core machine. A `--jobs` of your own after the command word wins.

The code of the AWS setup is not public. [The specification](../docs/design/specification.md#what-a-passing-merge-check-rests-on) says what the cache has to guarantee.

## Build performance

The page of each [bazel.yml](../.github/workflows/bazel.yml) run shows the total time, the critical path, how many steps came from the cache, and the 10 slowest steps. For a run that does not read the shared cache, the page says so instead of giving a hit rate. The run keeps the whole profile for 90 days as the artifact `bazel-profile`: open it in [ui.perfetto.dev](https://ui.perfetto.dev), which reads the file in the browser. The same summary for a build on your machine:

```sh
bazel test --noslim_profile --profile=/tmp/profile.gz //...
python3 bazel/profile_summary.py /tmp/profile.gz
```

A profile times whole modules. For the time inside one, use Lean's own profiler (`set_option profiler true`).

## How it works

- **[lean/extensions.bzl](lean/extensions.bzl)** downloads the Lean release that `lean-toolchain` names, pinned by hash in [lean/versions.bzl](lean/versions.bzl). A Lean upgrade needs its hashes added there.
- **[lean/graph.bzl](lean/graph.bzl)** runs `lean --deps-json` on every source and writes the import graph that the build uses. No BUILD file repeats an `import`, and a new file under `Feijoa/` or `FeijoaTests/` needs no edit.
- **[lean/defs.bzl](lean/defs.bzl)** has the rules. Each module is one target and one `lean` process, told exactly which files its imports may be read from.
- **[buildifier.bzl](buildifier.bzl)** runs [buildifier](https://github.com/bazelbuild/buildtools), the Bazel project's formatter and linter, at the release pinned in `MODULE.bazel`. A new package must call `package_files()`, or the check fails to build.
- **[fj_graph.bzl](fj_graph.bzl)** reads the `import` lines of the `.fj` files, so every module of `lib/` and `examples/` is a target, named as the module, that depends only on what it imports. A new file needs no edit.
- **[feijoa.bzl](feijoa.bzl)** writes the interface of a `.fj` module from its statements and definitions, then elaborates the whole module once, checks it once against what the checks of its imports wrote, and joins these checks (`fj_module`), and compares the goal pass of `check --goals` with that result ([tools/FjGoals.lean](../tools/FjGoals.lean)). It also rewrites each declaration in one way that keeps its meaning, and fails if the copy is refused ([tools/FjRewrites.lean](../tools/FjRewrites.lean)). For the library that takes about 175 s of processor time, twice as long as elaborating it. A target's output group `rewrites` runs all the ways. It also extracts an entry of a module as a native program (`feijoa_binary`).

Three properties follow from that, and a change to the rules should keep them:

1. **An edit stops spreading where Lean's output stops changing.** A `module` file receives only the public `.olean` of its imports. After an edit that leaves that file the same, such as a comment or a proof, its importers are not compiled again. An ordinary file reads its imports' private data and is.
2. **A file that a module reads but does not declare is an error.** The sandbox hides it. `include_str` files are listed in `data` in the root [BUILD.bazel](../BUILD.bazel).
3. **The flags are those that Lake 5 passed**, including the package name in native symbols, so that measurements from before and after its removal can be compared. [All 953 compiled files were identical](../docs/research-log/2026-12-27-merge-checks-on-bazel.md) then. No test checks this any more.

Every Lean module is compiled with warnings as errors, and `//:warnings_test` fails if the option is missing for any of them.

## Assumptions

`feijoa join` accepts an `axiom` and reports which declarations rest on it. A target of `fj_module` is stricter: it fails unless its `allowed_assumptions` names every axiom that the module or anything it imports rests on ([tools/FjJoin.lean](../tools/FjJoin.lean) reads the report). Today no target allows any. To allow one, name it in the package's `BUILD.bazel`:

```python
fj_modules(
    name = "modules",
    allowed_assumptions = {"Surface.Demo": ["Surface.Demo.choice"]},
    modules = MODULES,
)
```

A module that imports `Surface.Demo` must allow the axiom too, and an entry that nothing rests on is an error. The tests in [assumptions/](assumptions/BUILD.bazel) hold a target for each of these rules, and one that breaks it and must fail to build.

## What is missing

- The `.fj` files outside `lib/` and `examples/`.
- Lean plugins, precompiled modules and dependencies on Lake packages. Feijoa uses none.
- A test on macOS or on ARM. The hashes and platforms are there, and nothing has run on them.
