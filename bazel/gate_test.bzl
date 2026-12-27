"""Runs a script in tests/ or scripts/ as a Bazel test, so that its result is reused until its inputs change."""

load("//bazel:feijoa.bzl", "FjInfo")
load("//bazel/lean:defs.bzl", "LeanInfo")
load("//bazel/lean:toolchain.bzl", "LEAN_TOOLCHAIN")

def _path(file):
    return file.short_path

def _source_path(file):
    return file.short_path if file.is_source else None

def _gate_test_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    if [f for f in ctx.files.data + ctx.files.feijoa if f.basename == "feijoa-unproved"]:
        fail("a gate must not use //:feijoa-unproved, whose checker need not be sound")
    fj_files = depset(transitive = [m[FjInfo].srcs for m in ctx.attr.fj_modules] + [
        files
        for m in ctx.attr.fj_object_files
        for files in [m[FjInfo].srcs, m[FjInfo].cores, m[FjInfo].interfaces, m[FjInfo].times]
    ])

    files = ctx.actions.declare_file(ctx.label.name + ".files")
    content = ctx.actions.args()
    content.set_param_file_format("multiline")
    content.add_all([ctx.file.script] + ctx.files.data, map_each = _source_path, uniquify = True)
    content.add_all(fj_files, map_each = _path)
    ctx.actions.write(files, content)

    names = ctx.actions.declare_file(ctx.label.name + ".names")
    content = ctx.actions.args()
    content.set_param_file_format("multiline")
    content.add_all(ctx.files.names, map_each = _path)
    ctx.actions.write(names, content)

    feijoa = [ctx.executable.feijoa] if ctx.attr.feijoa else []
    exe = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(exe, """\
#!/bin/sh
exec bash "{runner}" "{dist}" "{feijoa}" "{files}" "{names}" "{script}" "$@"
""".format(
        dist = toolchain.dist.short_path,
        feijoa = "".join([f.short_path for f in feijoa]),
        files = files.short_path,
        names = names.short_path,
        runner = ctx.file._runner.short_path,
        script = ctx.file.script.short_path,
    ), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [toolchain.dist, ctx.file._runner, ctx.file.script, files, names] + feijoa + ctx.files.data,
            transitive_files = depset(transitive = [fj_files] + [
                m[LeanInfo].all_files
                for m in ctx.attr.modules
            ]),
        ),
    )]

gate_test = rule(
    implementation = _gate_test_impl,
    doc = """Passes when `script` exits with 0.

The script runs in a copy of the source files in `data` and of the files of `fj_modules`, with
`feijoa` where Bazel puts it. The folder FEIJOA_BUILD has `modules` and the files in `data` that
Bazel makes. It sees no other file of the repository, so a missing file fails the test instead of
leaving a stale pass. It does use the machine's own python3 and shell tools, which Bazel does not
track; the weekly run that reuses nothing covers those.""",
    attrs = {
        "data": attr.label_list(allow_files = True, doc = "Every file that the script reads."),
        "feijoa": attr.label(cfg = "target", doc = "The program, if the script runs it.", executable = True),
        "fj_modules": attr.label_list(
            doc = "`.fj` modules that the script reads, with everything they import.",
            providers = [FjInfo],
        ),
        "fj_object_files": attr.label_list(
            doc = "As `fj_modules`, with the interface file, the core file and the elaboration time of each module beside them.",
            providers = [FjInfo],
        ),
        "modules": attr.label_list(doc = "Modules that the script imports.", providers = [LeanInfo]),
        "names": attr.label_list(
            allow_files = True,
            doc = "Files that the script only looks for. Those not in `data` are there but empty.",
        ),
        "script": attr.label(allow_single_file = [".py", ".sh"], mandatory = True),
        "_runner": attr.label(allow_single_file = True, default = "//bazel:gate_test.sh"),
    },
    test = True,
    toolchains = [LEAN_TOOLCHAIN],
)

def _env_audit_gate_impl(name, visibility, not_audited, **kwargs):
    programs = {
        r["name"]: r["main"].removeprefix(":")
        for r in native.existing_rules().values()
        if r["kind"] == "lean_binary"
    }
    for program in not_audited:
        if program not in programs:
            fail("no such program: " + program)
    gate_test(
        name = name,
        args = [",".join(sorted([m for p, m in programs.items() if p not in not_audited]))],
        visibility = visibility,
        **kwargs,
    )

env_audit_gate = macro(
    implementation = _env_audit_gate_impl,
    doc = """A `gate_test` of env_audit.sh for every `lean_binary` of the package but `not_audited`.

As a finalizer it runs after the rest of the BUILD file, so it sees every program.""",
    attrs = {
        "data": attr.label_list(),
        "modules": attr.label_list(),
        "not_audited": attr.string_list(configurable = False),
        "script": attr.label(),
        "size": attr.string(configurable = False),
        "tags": attr.string_list(configurable = False),
    },
    finalizer = True,
)

def _proof_dependency_gate_impl(name, visibility, program, proofs, unproved, **kwargs):
    # `proofs` if `program` needs it, and otherwise nothing.
    native.genquery(
        name = name + "_waits",
        testonly = True,
        expression = "filter('^{}$', deps({}))".format(proofs, program),
        scope = [program],
    )

    # A genquery cannot list the users: it would load everything that each target needs.
    users = [
        target
        for target, rule in native.existing_rules().items()
        if any(["\"{}\"".format(unproved) in repr(rule[attr]) for attr in rule])
    ]
    gate_test(
        name = name,
        args = ["$(rootpath :{}_waits)".format(name)] + users,
        data = [name + "_waits"],
        visibility = visibility,
        **kwargs,
    )

proof_dependency_gate = macro(
    implementation = _proof_dependency_gate_impl,
    doc = """A `gate_test` of proof_dependency.sh on the targets of the package.

As a finalizer it runs after the rest of the BUILD file, so it sees every target but those that
finalizers make. Those are all `gate_test`s, which refuse the unproved program themselves.""",
    attrs = {
        "program": attr.string(configurable = False),
        "proofs": attr.string(configurable = False),
        "script": attr.label(),
        "size": attr.string(configurable = False),
        "tags": attr.string_list(configurable = False),
        "unproved": attr.string(configurable = False, doc = "As `:name`."),
    },
    finalizer = True,
)
