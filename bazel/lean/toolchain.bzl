"""The Lean toolchain: `lean`, and the `leanc` and `clang` that come with it."""

LEAN_TOOLCHAIN = "//bazel/lean:toolchain_type"

def _lean_toolchain_impl(ctx):
    dist = ctx.file.dist
    return [platform_common.ToolchainInfo(
        dist = dist,
        lean = dist.path + "/bin/lean",
        leanc = dist.path + "/bin/leanc",
        version = ctx.attr.version,
    )]

lean_toolchain = rule(
    implementation = _lean_toolchain_impl,
    attrs = {
        "dist": attr.label(allow_single_file = True, mandatory = True),
        "version": attr.string(mandatory = True),
    },
)
