"""Runs a script in tests/ or scripts/ as a Bazel test, so that its result is reused until its inputs change."""

load("//bazel:feijoa.bzl", "FjInfo")
load("//bazel/lean:defs.bzl", "LeanInfo")
load("//bazel/lean:toolchain.bzl", "LEAN_TOOLCHAIN")

def _gate_test_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, """\
#!/bin/sh
exec bash "{runner}" "{dist}" "{feijoa}" "{script}" "$@"
""".format(
        dist = toolchain.dist.short_path,
        feijoa = ctx.executable.feijoa.short_path,
        runner = ctx.file._runner.short_path,
        script = ctx.file.script.short_path,
    ), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [toolchain.dist, ctx.executable.feijoa, ctx.file._runner, ctx.file.script] +
            ctx.files.data,
            transitive_files = depset(transitive = [
                m[LeanInfo].all_files
                for m in ctx.attr.modules
            ] + [m[FjInfo].srcs for m in ctx.attr.fj_modules] + [
                files
                for m in ctx.attr.fj_object_files
                for files in [m[FjInfo].srcs, m[FjInfo].cores, m[FjInfo].interfaces, m[FjInfo].times]
            ]),
        ),
    )]

gate_test = rule(
    implementation = _gate_test_impl,
    doc = """Passes when `script` exits with 0.

The script runs in a copy of `data` and of the files of `fj_modules`, with `feijoa` where Bazel
puts it, and `modules` in the folder FEIJOA_BUILD. It sees no other file of the repository, so a
missing file fails the test instead of leaving a stale pass. It does use the machine's own python3
and shell tools, which Bazel does not track; the weekly runs that reuse nothing cover those.""",
    attrs = {
        "data": attr.label_list(allow_files = True, doc = "Every file that the script reads."),
        "feijoa": attr.label(cfg = "target", default = "//:feijoa", executable = True),
        "fj_modules": attr.label_list(
            doc = "`.fj` modules that the script reads, with everything they import.",
            providers = [FjInfo],
        ),
        "fj_object_files": attr.label_list(
            doc = "As `fj_modules`, with the interface file, the core file and the elaboration time of each module beside them.",
            providers = [FjInfo],
        ),
        "modules": attr.label_list(doc = "Modules that the script imports.", providers = [LeanInfo]),
        "script": attr.label(allow_single_file = [".sh"], mandatory = True),
        "_runner": attr.label(allow_single_file = True, default = "//bazel:gate_test.sh"),
    },
    test = True,
    toolchains = [LEAN_TOOLCHAIN],
)
