"""Rules that run `feijoa` itself on `.fj` files."""

load("//bazel/lean:defs.bzl", "LeanInfo", "lean_binary", "lean_module")
load("//bazel/lean:toolchain.bzl", "LEAN_TOOLCHAIN")

FjInfo = provider(
    doc = "A `.fj` module with everything it imports.",
    fields = {
        "checked": "The checked interfaces of the module and of everything it imports.",
        "checks": "For each of the same modules, a struct of its checked interface and its check record.",
        "cores": "The core files of the module and of everything it imports.",
        "interfaces": "The interface files of the same modules.",
        "records": "The check records of the same modules.",
        "report": "The declarations of the same modules, with their assumptions. It exists only if all of them passed.",
        "roots": "The `--root` directories where `feijoa` finds these modules.",
        "src": "The module's own file.",
        "srcs": "The files of the module and of everything it imports.",
        "times": "For each of the same modules, a file with the processor time that elaborating it took.",
    },
)

# Runs "$2" and what follows it, stops it after 600 s of processor time, and writes the user and system
# time that it took, in seconds, to "$1".
_TIMED = """\
time=$1
shift
ulimit -t 600
export LC_ALL=C TIMEFORMAT="%U %S"
{ time "$@" 2>&3; } 3>&2 2> "$time" || {
  status=$?
  [ $status -lt 128 ] || echo "stopped by signal $((status - 128)). The limit is 600 s of processor time." >&2
  exit $status
}
"""

# Runs its arguments with the same limit.
_LIMITED = """\
ulimit -t 600
"$@" || {
  status=$?
  [ $status -lt 128 ] || echo "stopped by signal $((status - 128)). The limit is 600 s of processor time." >&2
  exit $status
}
"""

def _root_args(ctx, roots):
    args = ctx.actions.args()
    args.add_all(roots, before_each = "--root")
    return args

def _check_args(check):
    return ["--module", check.checked.path, check.record.path]

def _rewrites_action(ctx, module, interface, core, imported, all):
    out = ctx.actions.declare_file(module + (".all-rewrites" if all else ".rewrites"))
    args = ctx.actions.args()
    if all:
        args.add("--all")
    args.add_all([out, ctx.file.src, interface, core, ctx.file._rewrites_refused])
    args.add_all(imported)
    ctx.actions.run(
        executable = ctx.executable._rewrites,
        arguments = [args],
        inputs = depset([ctx.file.src, interface, core, ctx.file._rewrites_refused], transitive = [imported]),
        outputs = [out],
        mnemonic = "FeijoaRewrites",
        progress_message = "Rewriting the declarations of " + module,
    )
    return out

def _fj_module_impl(ctx):
    deps = [d[FjInfo] for d in ctx.attr.deps]
    srcs = depset([ctx.file.src], transitive = [d.srcs for d in deps])
    roots = depset([ctx.attr.root], transitive = [d.roots for d in deps])
    module = ctx.attr.module or ctx.label.name
    report = ctx.actions.declare_file(module + ".checked")
    interface = ctx.actions.declare_file(module + ".fji")
    core = ctx.actions.declare_file(module + ".fjo")
    time = ctx.actions.declare_file(module + ".time")

    # What importers see is made first, from the statements and definitions alone. Modules that import
    # this one can then be elaborated while its proofs are.
    imported = depset(transitive = [d.interfaces for d in deps])
    args = ctx.actions.args()
    args.add_all([ctx.executable._feijoa, "elaborate", "--statements", ctx.file.src])
    args.add_all(imported, before_each = "--interface")
    args.add_all(["--write-interface", interface])
    ctx.actions.run_shell(
        command = _LIMITED,
        arguments = [args],
        inputs = depset([ctx.file.src], transitive = [imported]),
        outputs = [interface],
        tools = [ctx.executable._feijoa],
        mnemonic = "FeijoaInterface",
        progress_message = "Elaborating the statements of " + module,
    )

    # The whole module, proofs included. It fails if the proofs change what importers see.
    args = ctx.actions.args()
    args.add_all([time, ctx.executable._feijoa, "elaborate", ctx.file.src])
    args.add_all(imported, before_each = "--interface")
    args.add_all(["--same-interface", interface, "--write-core", core])
    args.add_all(["--program-digest-file", ctx.file._feijoa_digest])

    # The library gate counts the time towards its budget. A slower `feijoa` is another program, so it
    # elaborates every module again and the times are its own.
    ctx.actions.run_shell(
        command = _TIMED,
        arguments = [args],
        inputs = depset([ctx.file.src, interface, ctx.file._feijoa_digest], transitive = [imported]),
        outputs = [core, time],
        tools = [ctx.executable._feijoa],
        mnemonic = "FeijoaElaborate",
        progress_message = "Elaborating " + module,
    )

    # The matcher and the kernel run on this module, and take what the checks of its imports wrote as
    # given. Those checks have to pass before this one can start.
    checked = ctx.actions.declare_file(module + ".fjk")
    record = ctx.actions.declare_file(module + ".fjr")
    imported_checked = depset(transitive = [d.checked for d in deps])
    args = ctx.actions.args()
    args.add_all(["check-module", "--core", core])
    args.add_all(imported_checked, before_each = "--checked")
    args.add_all(["--write-checked", checked, "--write-record", record, ctx.file.src])
    ctx.actions.run(
        executable = ctx.executable._feijoa,
        arguments = [args],
        inputs = depset([ctx.file.src, core], transitive = [imported_checked]),
        outputs = [checked, record],
        mnemonic = "FeijoaCheck",
        progress_message = "Checking " + module,
    )

    # The separate checks of the module and of everything it imports have to fit together.
    checks = depset(
        [struct(checked = checked, record = record)],
        transitive = [d.checks for d in deps],
    )
    all_checked = depset([checked], transitive = [imported_checked])
    records = depset([record], transitive = [d.records for d in deps])
    args = ctx.actions.args()
    args.add_all([ctx.executable._feijoa, report, module])
    args.add_all(ctx.attr.allowed_assumptions, before_each = "--allow")
    args.add("--")
    args.add_all(checks, map_each = _check_args)
    ctx.actions.run(
        executable = ctx.executable._join,
        arguments = [args],
        inputs = depset(transitive = [all_checked, records]),
        outputs = [report],
        tools = [ctx.executable._feijoa],
        mnemonic = "FeijoaJoin",
        progress_message = "Joining the checks of " + module,
    )

    # `check --goals` agrees with the elaboration above. Building the target runs this too, and nothing
    # waits for it. It takes the core file, so a wrong proof fails the elaboration first and is not
    # reported as a disagreement. It also tests that names can be given to the variables in that core.
    goals = ctx.actions.declare_file(module + ".goals")
    args = ctx.actions.args()
    args.add_all([goals, ctx.file.src, interface, core])
    args.add_all(imported)
    ctx.actions.run(
        executable = ctx.executable._goals,
        arguments = [args],
        inputs = depset([ctx.file.src, interface, core], transitive = [imported]),
        outputs = [goals],
        mnemonic = "FeijoaGoals",
        progress_message = "Checking the goal pass on " + module,
    )

    # Rewrites that must not change the verdict (tools/FjRewrites.lean): one for each declaration with every
    # build, and all of them in the output group `rewrites`, which only the weekly run asks for.
    rewrites = [
        _rewrites_action(
            ctx,
            module,
            interface,
            core,
            depset(transitive = [imported, imported_checked]),
            all,
        )
        for all in [False, True]
    ]
    return [
        # The object files are here so that they are on disk after a build that finds them in the shared
        # cache. `feijoa lsp --objects` reads them.
        DefaultInfo(files = depset([report, interface, core])),
        OutputGroupInfo(
            _validation = depset([goals, rewrites[0]]),
            rewrites = depset([rewrites[1]]),
        ),
        FjInfo(
            checked = all_checked,
            checks = checks,
            cores = depset([core], transitive = [d.cores for d in deps]),
            interfaces = depset([interface], transitive = [imported]),
            records = records,
            report = report,
            roots = roots,
            src = ctx.file.src,
            srcs = srcs,
            times = depset([time], transitive = [d.times for d in deps]),
        ),
    ]

fj_module = rule(
    implementation = _fj_module_impl,
    doc = """Writes the interface of one `.fj` module with `feijoa elaborate --statements`, elaborates the whole
module with `feijoa elaborate`, checks it with `feijoa check-module`, and
joins its check with those of its imports with `feijoa join`.

The target fails to build if the check of the module or of an import fails, or if any declaration of
the module or of its imports rests on an axiom that `allowed_assumptions` does not name. An allowed
axiom is not inherited: each module that rests on one says so. `fj_modules` declares these targets from the import graph.""",
    attrs = {
        "allowed_assumptions": attr.string_list(
            doc = "Full names of axioms, such as Surface.Demo.choice. One that nothing uses is an error.",
        ),
        "deps": attr.label_list(doc = "The modules it imports.", providers = [FjInfo]),
        "module": attr.string(doc = "The name in its `module` line; by default the target's."),
        "root": attr.string(
            doc = "The directory where `feijoa` looks the module up, from the workspace.",
            mandatory = True,
        ),
        "src": attr.label(allow_single_file = [".fj"], mandatory = True),
        "_feijoa": attr.label(cfg = "target", default = "//:feijoa", executable = True),
        "_feijoa_digest": attr.label(allow_single_file = True, default = "//:feijoa-digest"),
        "_goals": attr.label(cfg = "target", default = "//:fj-goals", executable = True),
        "_join": attr.label(cfg = "target", default = "//:fj-join", executable = True),
        "_rewrites": attr.label(cfg = "target", default = "//:fj-rewrites", executable = True),
        "_rewrites_refused": attr.label(allow_single_file = True, default = "//:tests/rewrites_refused.txt"),
    },
)

def fj_modules(name, modules, allowed_assumptions = {}):
    """Declares an `fj_module` for every `.fj` file of this package.

    Args:
      name: a target for all of them together.
      modules: `MODULES` of a repository made by `fj.graph`.
      allowed_assumptions: module name -> axioms that it may rest on.
    """
    own = modules[native.package_name()]
    for module in allowed_assumptions:
        if module not in own:
            fail("no such module: " + module)
    native.filegroup(name = name, srcs = own.keys())
    fj_rewrites_test(
        name = name + "_rewrites_test",
        modules = own.keys(),
        tags = ["manual"],
    )
    for module, m in own.items():
        fj_module(
            name = module,
            src = m["src"],
            allowed_assumptions = allowed_assumptions.get(module, []),
            root = m["root"],
            visibility = ["//visibility:public"],
            deps = m["deps"],
        )

def _fj_rewrites_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n", is_executable = True)
    passes = depset(transitive = [m[OutputGroupInfo].rewrites for m in ctx.attr.modules])
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(transitive_files = passes))]

fj_rewrites_test = rule(
    implementation = _fj_rewrites_test_impl,
    doc = """Passes when every rewrite of every declaration of `modules` is accepted, or refused as
`tests/rewrites_refused.txt` says (`tools/FjRewrites.lean`). It takes several times as long as elaborating them.""",
    attrs = {"modules": attr.label_list(mandatory = True, providers = [FjInfo])},
    test = True,
)

def _fj_accepted_test_impl(ctx):
    reports = [m[FjInfo].report for m in ctx.attr.modules]
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, """\
#!/bin/sh
for report in {reports}; do
  for assumption in {assumptions}; do
    grep -qF "[$assumption]" "$report" || {{ echo "nothing in $report rests on $assumption" >&2; exit 1; }}
  done
done
""".format(
        assumptions = " ".join(ctx.attr.assumptions),
        reports = " ".join([r.short_path for r in reports]),
    ), is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(reports))]

fj_accepted_test = rule(
    implementation = _fj_accepted_test_impl,
    doc = "Passes when every one of `modules` builds, and has a declaration that rests on each of `assumptions` alone.",
    attrs = {
        "assumptions": attr.string_list(mandatory = True),
        "modules": attr.label_list(mandatory = True, providers = [FjInfo]),
    },
    test = True,
)

_FjJoinInfo = provider(
    doc = "The step of an `fj_module` that compares the assumptions with the allowed ones.",
    fields = ["argv", "inputs"],
)

def _fj_join_aspect_impl(target, _ctx):
    joins = [a for a in target.actions if a.mnemonic == "FeijoaJoin"]
    if len(joins) != 1:
        fail("{} has {} steps that join its checks, not one".format(target.label, len(joins)))
    return [_FjJoinInfo(argv = joins[0].argv, inputs = joins[0].inputs)]

_fj_join_aspect = aspect(implementation = _fj_join_aspect_impl)

def _fj_refused_test_impl(ctx):
    join = ctx.attr.module[_FjJoinInfo]
    log = ctx.actions.declare_file(ctx.label.name + ".log")

    # The command as the module's own target runs it. That target cannot be built, because it must fail.
    # A report that the command writes all the same is lost with the sandbox.
    ctx.actions.run_shell(
        command = """\
log=$1 message=$2
shift 2
if "$@" > "$log" 2>&1; then
  echo "accepted, but it must be refused: $message" >&2
  exit 1
fi
grep -qF -- "$message" "$log" || { cat "$log" >&2; echo "refused without the message: $message" >&2; exit 1; }
""",
        arguments = [log.path, ctx.attr.message] + join.argv,
        inputs = join.inputs,
        outputs = [log],
        mnemonic = "FeijoaRefused",
        progress_message = "Checking that {} is refused".format(ctx.attr.module.label),
    )
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n", is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles([log]))]

fj_refused_test = rule(
    implementation = _fj_refused_test_impl,
    doc = """Passes when the target `module`, an `fj_module`, fails to build because of its assumptions, with `message`.

Give that target the tag `manual`, so that `//...` does not build it.""",
    attrs = {
        "message": attr.string(mandatory = True),
        "module": attr.label(aspects = [_fj_join_aspect], mandatory = True, providers = [FjInfo]),
    },
    test = True,
)

def _feijoa_extract_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".lean")
    module = ctx.attr.module[FjInfo]
    ctx.actions.run(
        executable = ctx.executable._feijoa,
        arguments = [
            "extract",
            _root_args(ctx, module.roots),
            module.src.path,
            "--entry",
            ctx.attr.entry,
            "--output",
            out.path,
        ],
        # With the report, nothing is extracted from a module whose own target fails.
        inputs = depset([module.report], transitive = [module.srcs]),
        outputs = [out],
        mnemonic = "FeijoaExtract",
        progress_message = "Extracting " + ctx.attr.entry,
    )
    return [DefaultInfo(files = depset([out]))]

_feijoa_extract = rule(
    implementation = _feijoa_extract_impl,
    attrs = {
        "entry": attr.string(mandatory = True),
        "module": attr.label(mandatory = True, providers = [FjInfo]),
        "_feijoa": attr.label(cfg = "target", default = "//:feijoa", executable = True),
    },
)

def feijoa_binary(name, module, entry):
    """Extracts `entry` from the `fj_module` `module`, and compiles it to a native program."""
    _feijoa_extract(name = name + "_extracted", entry = entry, module = module)
    lean_module(name = name + "_lean", src = name + "_extracted")
    lean_binary(name = name, main = name + "_lean")

def _fj_counted_test_impl(ctx):
    module = ctx.attr.module[FjInfo]
    log = ctx.actions.declare_file(ctx.label.name + ".log")
    ctx.actions.run_shell(
        command = 'log=$1; shift; "$@" > "$log" 2>&1 || { cat "$log" >&2; exit 1; }',
        arguments = [
            log.path,
            ctx.executable._feijoa.path,
            "extract",
            _root_args(ctx, module.roots),
            module.src.path,
            "--entry",
            ctx.attr.entry,
            "--counted-by",
            ctx.attr.counter,
        ],
        # With the report, a module whose own target fails is not looked at.
        inputs = depset([module.report], transitive = [module.srcs]),
        tools = [ctx.executable._feijoa],
        outputs = [log],
        mnemonic = "FeijoaCounted",
        progress_message = "Checking that {} counts the steps of {}".format(ctx.attr.counter, ctx.attr.entry),
    )
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n", is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles([log]))]

fj_counted_test = rule(
    implementation = _fj_counted_test_impl,
    doc = """Passes when `counter` counts the steps of the extracted program of `entry`, for every input (ADR-33).

`module` is an `fj_module` that imports both, such as the one with the bound on `counter`. When the test
fails after a change of the program or of Feijoa, write the module of `counter` again with
`feijoa extract --steps-module`.""",
    attrs = {
        "counter": attr.string(mandatory = True),
        "entry": attr.string(mandatory = True),
        "module": attr.label(mandatory = True, providers = [FjInfo]),
        "_feijoa": attr.label(cfg = "target", default = "//:feijoa", executable = True),
    },
    test = True,
)

def _env_audit_test_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, """\
#!/bin/sh
export LEAN_SYSROOT="$PWD/{sysroot}" LEAN_PATH="$PWD"
exec "{audit}" "$@"
""".format(
        audit = ctx.executable._audit.short_path,
        sysroot = toolchain.dist.short_path,
    ), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [ctx.executable._audit, toolchain.dist],
            transitive_files = depset(transitive = [
                m[LeanInfo].all_files
                for m in ctx.attr.modules
            ]),
        ),
    )]

env_audit_test = rule(
    implementation = _env_audit_test_impl,
    doc = "Passes when `feijoa-audit` with these `args` accepts `modules`.",
    attrs = {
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
