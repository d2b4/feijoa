# Bazel build (prototype)

This builds everything that Lake builds, from the same sources, with rules written for this repository. Lake stays the supported build: `scripts/verify.sh`, `tests/*.sh` and the checks before a merge use it and not Bazel. The workflow [bazel.yml](../.github/workflows/bazel.yml) runs `bazel test //...` on `main` every Monday; `gh workflow run bazel.yml --ref <branch>` runs it by hand. Measurements are in the [research log](../docs/research-log/2026-12-26-bazel-prototype.md).

## Use

Install [Bazelisk](https://github.com/bazelbuild/bazelisk), which reads `.bazelversion`. Bazel downloads Lean itself, so Elan is not needed.

```sh
bazel build //:feijoa                        # the program: .bazel/bin/bin/feijoa
bazel build //:Feijoa.Kernel.Conv            # one module and what it imports
bazel test //...                             # everything: Lean, unit tests, audits, every .fj module of lib/ and examples/, extraction
bazel build //examples:V2.LoopSpace          # check one .fj module; //lib:modules checks the library
bazel test //:unit_tests                     # what `lake test` runs
bazel run //:buildifier                      # format the Bazel files and fix lint; `bazel test //...` checks both
bazel run //:feijoa -- check --root "$PWD/lib" "$PWD/examples/v2/LoopSpace.fj"
bazel build --output_groups=log //:Feijoa.Audit   # the #print axioms report: .bazel/bin/Feijoa/Audit.log
bazel query 'rdeps(//:Feijoa + //:Main, //:Feijoa.Syntax.Cof)'  # the Lean modules that an edit can reach
bazel query 'rdeps(//lib:all + //examples:all, //lib:Foundations.Logic)'  # the same for .fj modules
```

To share finished work between clones and worktrees, put this in `.bazelrc.user`, which Git ignores:

```text
build --disk_cache=~/.cache/feijoa-bazel
```

Set it before the first build and leave it: adding or removing it later rebuilds everything once.

## How it works

- **[lean/extensions.bzl](lean/extensions.bzl)** downloads the Lean release that `lean-toolchain` names, pinned by hash in [lean/versions.bzl](lean/versions.bzl). A Lean upgrade needs its hashes added there.
- **[lean/graph.bzl](lean/graph.bzl)** runs `lean --deps-json` on every source and writes the import graph that the build uses. No BUILD file repeats an `import`, and a new file under `Feijoa/` or `FeijoaTests/` needs no edit.
- **[lean/defs.bzl](lean/defs.bzl)** has the rules. Each module is one target and one `lean` process, told exactly which files its imports may be read from.
- **[buildifier.bzl](buildifier.bzl)** runs [buildifier](https://github.com/bazelbuild/buildtools), the Bazel project's formatter and linter, at the release pinned in `MODULE.bazel`. A new package must call `bazel_files()`, or the check fails to build.
- **[fj_graph.bzl](fj_graph.bzl)** reads the `import` lines of the `.fj` files, so every module of `lib/` and `examples/` is a target, named as the module, that depends only on what it imports. A new file needs no edit.
- **[feijoa.bzl](feijoa.bzl)** checks a `.fj` module (`fj_module`), and extracts an entry of one as a native program (`feijoa_binary`).

Three properties follow from that, and a change to the rules should keep them:

1. **An edit stops spreading where Lean's output stops changing.** A `module` file receives only the public `.olean` of its imports. After an edit that leaves that file the same, such as a comment or a proof, its importers are not compiled again. An ordinary file reads its imports' private data and is.
2. **A file that a module reads but does not declare is an error.** The sandbox hides it. `include_str` files are listed in `data` in the root [BUILD.bazel](../BUILD.bazel).
3. **The outputs are Lake's.** The setup file and the compiler flags are those that Lake 5 passes, including the package name in native symbols.

Every Lean module is compiled with warnings as errors, as gate `[2/7]` of `scripts/verify.sh` requires of the mainline targets.

## Assumptions

`feijoa check` accepts an `axiom` and reports which declarations rest on it. A target of `fj_module` is stricter: it fails unless its `allowed_assumptions` names every axiom that the module or anything it imports rests on ([tools/FjCheck.lean](../tools/FjCheck.lean) reads the report). Today no target allows any. To allow one, name it in the package's `BUILD.bazel`:

```python
fj_modules(
    name = "modules",
    allowed_assumptions = {"V2.Demo": ["V2.Demo.choice"]},
    modules = MODULES,
)
```

A module that imports `V2.Demo` must allow the axiom too, and an entry that nothing rests on is an error.

## What is missing

- Reuse of a checked import. `feijoa` checks a module's imports from source each time, so checking all 111 modules one by one takes 13 minutes of processor time, where `Lib.fj` alone takes one. Bazel only skips a module when nothing it imports has changed.
- The `.fj` files outside `lib/` and `examples/`, and `lib/statements/`, which `scripts/verify_lib.py` checks in another way.
- The gates that are Python inside `scripts/verify.sh` (the axiom policy, the source scan, the document checks), and `tests/*.sh`, `scripts/verify-lib.sh` and `scripts/bench.sh`. They call Lake or expect `.lake`.
- `feijoa-audit --replay`.
- Lean plugins, precompiled modules and dependencies on other Lake packages. Feijoa uses none.
- A test on macOS or on ARM. The hashes and platforms are there, and nothing has run on them.
