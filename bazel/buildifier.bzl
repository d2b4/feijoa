"""buildifier, the formatter and linter for Bazel files, from the pinned releases in MODULE.bazel."""

def bazel_files(name = "bazel_files"):
    """Names this package's Bazel files and those of the packages below it.

    Every package calls this. One that does not breaks `//:buildifier_test`, so none is missed.

    Args:
      name: leave the default, which the package above expects.
    """
    package = native.package_name()
    native.filegroup(
        name = name,
        srcs = native.glob(
            ["*.bazel", "*.bzl"],
            allow_empty = True,
        ) + [
            "//{}:bazel_files".format("/".join([p for p in [package, sub] if p]))
            for sub in native.subpackages(include = ["**"], allow_empty = True)
        ],
        visibility = ["//visibility:public"],
    )

def _script(ctx, content):
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(script, "#!/bin/sh\nset -eu\n" + content, is_executable = True)
    return [DefaultInfo(
        executable = script,
        runfiles = ctx.runfiles([ctx.file.buildifier] + ctx.files.srcs),
    )]

def _paths(ctx):
    return " ".join(["'" + f.short_path + "'" for f in ctx.files.srcs])

_ATTRS = {
    "buildifier": attr.label(allow_single_file = True, mandatory = True),
    "srcs": attr.label_list(allow_files = True, mandatory = True),
}

def _buildifier_fix_impl(ctx):
    return _script(ctx, """\
buildifier="$PWD/{}"
cd "$BUILD_WORKSPACE_DIRECTORY"
exec "$buildifier" -mode=fix -lint=fix {}
""".format(ctx.file.buildifier.short_path, _paths(ctx)))

buildifier_fix = rule(
    implementation = _buildifier_fix_impl,
    doc = "`bazel run` formats `srcs` in the workspace and fixes the lint findings it can.",
    attrs = _ATTRS,
    executable = True,
)

def _buildifier_test_impl(ctx):
    return _script(ctx, """\
"./{}" -mode=diff -lint=warn {} || {{
  echo "To fix: bazel run //:buildifier (some lint findings need an edit by hand)" >&2
  exit 1
}}
""".format(ctx.file.buildifier.short_path, _paths(ctx)))

buildifier_test = rule(
    implementation = _buildifier_test_impl,
    doc = "Passes when buildifier would change nothing in `srcs` and has no lint warning.",
    attrs = _ATTRS,
    test = True,
)
