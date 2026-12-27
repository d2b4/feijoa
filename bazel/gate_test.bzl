"""Runs a script in tests/ as a Bazel test, so that its result is reused until its inputs change."""

load("//bazel/lean:defs.bzl", "LeanInfo")
load("//bazel/lean:toolchain.bzl", "LEAN_TOOLCHAIN")

def _gate_test_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, """\
#!/bin/sh
exec bash "{runner}" "{dist}" "{feijoa}" "{lake}" "{script}" "$@"
""".format(
        dist = toolchain.dist.short_path,
        feijoa = ctx.executable.feijoa.short_path,
        lake = ctx.file._lake.short_path,
        runner = ctx.file._runner.short_path,
        script = ctx.file.script.short_path,
    ), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [toolchain.dist, ctx.executable.feijoa, ctx.file._lake, ctx.file._runner, ctx.file.script] +
            ctx.files.data,
            transitive_files = depset(transitive = [m[LeanInfo].all_files for m in ctx.attr.modules]),
        ),
    )]

gate_test = rule(
    implementation = _gate_test_impl,
    doc = """Passes when `script` exits with 0.

The script runs in a copy of `data`, with `feijoa` and `modules` where a Lake build would put them.
It sees no other file of the repository, so a file missing from `data` fails the test instead of
leaving a stale pass. It does use the machine's own python3 and shell tools, which Bazel does not
track; the weekly runs that reuse nothing cover those.""",
    attrs = {
        "data": attr.label_list(allow_files = True, doc = "Every file that the script reads."),
        "feijoa": attr.label(cfg = "target", default = "//:feijoa", executable = True),
        "modules": attr.label_list(doc = "Modules that the script imports.", providers = [LeanInfo]),
        "script": attr.label(allow_single_file = [".sh"], mandatory = True),
        "_lake": attr.label(allow_single_file = True, default = "//bazel:lake/lake"),
        "_runner": attr.label(allow_single_file = True, default = "//bazel:gate_test.sh"),
    },
    test = True,
    toolchains = [LEAN_TOOLCHAIN],
)
