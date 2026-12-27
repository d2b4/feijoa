"""A test that is a Python script using only the standard library."""

def _python_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, """\
#!/bin/sh
exec python3 -B -W ignore::ResourceWarning "{}"
""".format(ctx.file.src.short_path), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles([ctx.file.src] + ctx.files.data),
    )]

python_test = rule(
    implementation = _python_test_impl,
    doc = "Passes when `src` exits with 0. It runs the machine's own python3, as scripts/verify.sh does.",
    attrs = {
        "data": attr.label_list(allow_files = [".py"]),
        "src": attr.label(allow_single_file = [".py"], mandatory = True),
    },
    test = True,
)
