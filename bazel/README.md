# Bazel build

This is Feijoa's only build, with rules written for this repository. The check before a merge, `scripts/verify.sh`, runs on it ([how](#running-verifysh-on-a-bazel-build)). The workflow [bazel.yml](../.github/workflows/bazel.yml) runs `bazel test //...` on `main` after each merge and every Monday; `gh workflow run bazel.yml --ref <branch>` runs it by hand. Measurements are in the [research log](../docs/research-log/2026-12-26-bazel-prototype.md).

## Use

`bash scripts/bazel.sh` downloads the Bazel that `.bazelversion` names, checks its hash, and runs it; `bazel` below stands for that. [Bazelisk](https://github.com/bazelbuild/bazelisk) reads the same file and works too. Bazel downloads Lean itself, so Elan is not needed.

```sh
bazel build //:feijoa                        # the program: .bazel/bin/bin/feijoa
bazel build //:feijoa-unproved               # the same, without waiting for the proofs that its checker is sound
bazel build //:Feijoa.Kernel.Conv            # one module and what it imports
bazel test //...                             # everything: Lean, unit tests, audits, every .fj module of lib/ and examples/, extraction
bazel build //examples:Surface.LoopSpace          # check one .fj module; //lib:modules checks the library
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

## Running verify.sh on a Bazel build

```sh
bash scripts/verify.sh
```

The script sources [scripts/bazel-env.sh](../scripts/bazel-env.sh), which builds `//:lean_env` and sets `FEIJOA_BUILD` to the folder with the compiled modules and the programs.

Take compiled modules from the runfiles of `//:lean_env` and not from `.bazel/bin`. Bazel leaves out of `.bazel/bin` the files that it only found in a cache, and keeps there the outputs of deleted sources.

Gate `[6/7]` is four Bazel tests. `tests/extraction.sh` and `tests/boundaries.sh` are two each: `//:extraction_library_test` and `//:boundaries_library_test` run the sections marked `# Reads lib/.`, and `//:extraction_test` and `//:boundaries_test` run the others, without `lib/`. Each test runs in a copy of the files that [BUILD.bazel](../BUILD.bazel) declares for it ([gate_test.bzl](gate_test.bzl)), so a file that the script needs and that is not declared fails the test. The gates' self-tests (`//:verify_gates_test`), the library gate (`//:library_gate_test`) and its self-test (`//:library_gate_self_test`) run in the same way. A pass is reused until one of those files, `feijoa` or a compiled module that the script imports changes. `bash tests/boundaries.sh --filter <label>` runs the same test on some sections only.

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

A session whose network proxy cannot sign S3 requests, such as an Antigravity one, also needs `DANBLICK_STORAGE_API_URL`, the address of Danblick's [worker storage API](https://github.com/d2b4/danblick/blob/main/y2026/m12/d27/worker_storage_api/README.md). The relay sends it `DANBLICK_STORAGE_API_TOKEN`, a placeholder that the session's proxy replaces with the real token. The relay then asks that API for S3 links, for many files at a time. Through it a worker can add files to the workers' area but not replace them.

Without `--remote_download_outputs=minimal`, `bazel test //...` downloads every output, about 1.8 GB before compression.

With any of the three modes set, the command also gets `--jobs` of at least 16, because each download takes one of Bazel's jobs. With the storage API it is at least 64, so that more files share a request. So Bazel reports 16 or 64 jobs on a 2-core machine. A `--jobs` of your own after the command word wins.

The [design](https://github.com/d2b4/danblick/blob/main/y2026/m12/d12/feijoa_workers/docs/feijoa-bazel-s3-cache-design.md) in `danblick` has the reasons, the measurements and the AWS setup.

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
- **[buildifier.bzl](buildifier.bzl)** runs [buildifier](https://github.com/bazelbuild/buildtools), the Bazel project's formatter and linter, at the release pinned in `MODULE.bazel`. A new package must call `bazel_files()`, or the check fails to build.
- **[fj_graph.bzl](fj_graph.bzl)** reads the `import` lines of the `.fj` files, so every module of `lib/` and `examples/` is a target, named as the module, that depends only on what it imports. A new file needs no edit.
- **[feijoa.bzl](feijoa.bzl)** elaborates a `.fj` module once and checks it from the stored result (`fj_module`), and compares the goal pass of `check --goals` with that result ([tools/FjGoals.lean](../tools/FjGoals.lean)). It also extracts an entry of a module as a native program (`feijoa_binary`).

Three properties follow from that, and a change to the rules should keep them:

1. **An edit stops spreading where Lean's output stops changing.** A `module` file receives only the public `.olean` of its imports. After an edit that leaves that file the same, such as a comment or a proof, its importers are not compiled again. An ordinary file reads its imports' private data and is.
2. **A file that a module reads but does not declare is an error.** The sandbox hides it. `include_str` files are listed in `data` in the root [BUILD.bazel](../BUILD.bazel).
3. **The flags are those that Lake 5 passed**, including the package name in native symbols, so that measurements from before and after its removal can be compared. [All 953 compiled files were identical](../docs/research-log/2026-12-27-merge-checks-on-bazel.md) then. No test checks this any more.

Every Lean module is compiled with warnings as errors, as gate `[2/7]` of `scripts/verify.sh` requires of the mainline targets.

## Assumptions

`feijoa check` accepts an `axiom` and reports which declarations rest on it. A target of `fj_module` is stricter: it fails unless its `allowed_assumptions` names every axiom that the module or anything it imports rests on ([tools/FjCheck.lean](../tools/FjCheck.lean) reads the report). Today no target allows any. To allow one, name it in the package's `BUILD.bazel`:

```python
fj_modules(
    name = "modules",
    allowed_assumptions = {"Surface.Demo": ["Surface.Demo.choice"]},
    modules = MODULES,
)
```

A module that imports `Surface.Demo` must allow the axiom too, and an entry that nothing rests on is an error.

## What is missing

- Reuse of a checked import. Each module is elaborated once, but its check runs the matcher and the kernel on its imports again. So an edit to a proof elaborates one module again, but checks every module that imports it ([measurements](../docs/research-log/2026-12-27-object-files-under-bazel.md)). The [design](../docs/design/object-files.md) says what has to be proved before a check can skip its imports.
- The `.fj` files outside `lib/` and `examples/`.
- Targets for the gates that are Python inside `scripts/verify.sh`: the axiom policy, the source scan and the document checks. They run every time, in about 15 s together.
- `feijoa-audit --replay`.
- Lean plugins, precompiled modules and dependencies on Lake packages. Feijoa uses none.
- A test on macOS or on ARM. The hashes and platforms are there, and nothing has run on them.
