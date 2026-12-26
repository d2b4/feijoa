"""Rules that run `feijoa` itself on `.fj` files."""

load("//bazel/lean:defs.bzl", "LeanInfo", "lean_binary", "lean_module", "lean_test")
load("//bazel/lean:toolchain.bzl", "LEAN_TOOLCHAIN")

_FEIJOA = "//:feijoa"
_LIB = "//:lib"

def feijoa_check_test(name, src, data = []):
    """Passes when `feijoa check --root lib` accepts `src`.

    `data` lists the modules beside `src` that it imports. Bazel runs the check again only after a
    change to `feijoa`, `lib/`, `src` or `data`.
    """
    lean_test(
        name = name,
        args = ["check", "--root", "lib", src],
        binary = _FEIJOA,
        data = [src, _LIB] + data,
    )

def _feijoa_extract_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".lean")
    ctx.actions.run(
        executable = ctx.executable._feijoa,
        arguments = [
            "extract",
            "--root",
            "lib",
            ctx.file.src.path,
            "--entry",
            ctx.attr.entry,
            "--output",
            out.path,
        ],
        inputs = [ctx.file.src] + ctx.files._lib,
        outputs = [out],
        mnemonic = "FeijoaExtract",
        progress_message = "Extracting " + ctx.attr.entry,
    )
    return [DefaultInfo(files = depset([out]))]

_feijoa_extract = rule(
    implementation = _feijoa_extract_impl,
    attrs = {
        "entry": attr.string(mandatory = True),
        "src": attr.label(allow_single_file = [".fj"], mandatory = True),
        "_feijoa": attr.label(cfg = "target", default = _FEIJOA, executable = True),
        "_lib": attr.label(default = _LIB),
    },
)

def feijoa_binary(name, src, entry):
    """Checks `src`, extracts `entry` as Lean source, and compiles that to a native program."""
    _feijoa_extract(name = name + "_extracted", src = src, entry = entry)
    lean_module(name = name + "_lean", src = name + "_extracted")
    lean_binary(name = name, main = name + "_lean")

def _env_audit_test_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, """\
#!/bin/sh
# Without --module, feijoa-audit runs every check, but only on the build in .lake/build/lib/lean of
# its working directory, where it also lists Feijoa/Cost. (With --module it skips the cost audit.)
# So give it a directory where both are this test's compiled modules and sources.
set -eu
files=$PWD
export LEAN_SYSROOT="$files/{sysroot}" LEAN_PATH=.lake/build/lib/lean
cd "$(mktemp -d "$TEST_TMPDIR/audit.XXXXXX")"
mkdir -p .lake/build/lib
ln -s "$files" .lake/build/lib/lean
ln -s "$files/Feijoa" Feijoa
exec "$files/{audit}" "$@"
""".format(
        audit = ctx.executable._audit.short_path,
        sysroot = toolchain.dist.short_path,
    ), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [ctx.executable._audit, toolchain.dist] + ctx.files.cost_srcs,
            transitive_files = depset(transitive = [
                m[LeanInfo].all_files
                for m in ctx.attr.modules
            ]),
        ),
    )]

env_audit_test = rule(
    implementation = _env_audit_test_impl,
    doc = "Runs `feijoa-audit` as gate [5/7] of scripts/verify.sh does.",
    attrs = {
        "cost_srcs": attr.label_list(allow_files = [".lean"], mandatory = True),
        "modules": attr.label_list(mandatory = True, providers = [LeanInfo]),
        "_audit": attr.label(cfg = "target", default = "//:feijoa-audit", executable = True),
    },
    test = True,
    toolchains = [LEAN_TOOLCHAIN],
)

def _output_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, """\
#!/bin/sh
actual=$("./{binary}" "$1") || exit 1
[ "$actual" = "$2" ] || {{ echo "expected $2, got $actual" >&2; exit 1; }}
""".format(binary = ctx.executable.binary.short_path), is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles([ctx.executable.binary]))]

output_test = rule(
    implementation = _output_test_impl,
    doc = "Runs `binary` on the first of its two `args` and expects the second on stdout.",
    attrs = {"binary": attr.label(cfg = "target", executable = True, mandatory = True)},
    test = True,
)
