"""Rules for Lean 4: one target and one compile action per module.

- `lean_modules` declares a target for every module of an import graph (see graph.bzl).
- `lean_module` compiles one module.
- `lean_library` names a set of modules.
- `lean_binary` links the modules a `main` needs.
- `lean_build_test` passes when its modules compile.
- `lean_warnings_test` passes when every module is compiled with warnings as errors.
- `lean_proof_dependency_test` passes when a program is linked only after Lean accepted its proofs.
- `lean_env` runs a command that finds `lean` and compiled modules.
"""

load(":toolchain.bzl", "LEAN_TOOLCHAIN")

LeanInfo = provider(
    doc = """What importers of a module, and the linker, need.

Each depset holds structs with the `name` of a module and its files. An importer gets only the files
Lean reads for that kind of import, so an edit that leaves those files unchanged rebuilds nothing
further.""",
    fields = {
        "all": "The module and everything it imports, for an importer that reads private data.",
        "all_files": "The files of `all`.",
        "direct": "The module's own struct.",
        "exported": "The module and its `public import`s, transitively, for a `module` importer.",
        "exported_files": "The `.olean` files of `exported`: public data only.",
        "objects": "Object files of the module and everything it imports.",
    },
)

def _json_paths(files):
    return "[" + ",".join(['"' + f.path + '"' for f in files]) + "]"

def _all_arts(m):
    parts = [_json_paths(m.olean)]
    if m.ir:
        parts.append(_json_paths(m.ir))
    return '"{}":[{}]'.format(m.name, ",".join(parts))

def _exported_arts(m):
    return '"{}":[{}]'.format(m.name, _json_paths(m.olean[:1]))

# A `resource_set` must be a top-level function, so memory comes in a few sizes. Bazel then runs
# fewer compilations at once instead of exhausting the machine.
def _mem_1g(_os, _inputs):
    return {"cpu": 1, "memory": 1024}

def _mem_2g(_os, _inputs):
    return {"cpu": 1, "memory": 2048}

def _mem_4g(_os, _inputs):
    return {"cpu": 1, "memory": 4096}

_MEMORY = {"1g": _mem_1g, "2g": _mem_2g, "4g": _mem_4g}

def _lean_module_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    name = ctx.attr.module or ctx.label.name
    base = name.replace(".", "/")
    out = ctx.actions.declare_file

    # Lean writes the other parts of a `module` file beside its .olean.
    olean = [out(base + ".olean")]
    ir = []
    if ctx.attr.is_module:
        olean += [out(base + ".olean.server"), out(base + ".olean.private")]
        ir = [out(base + ".ir.sig"), out(base + ".ir")]
    ilean = out(base + ".ilean")
    c = out(base + ".c")

    exported_deps = [d[LeanInfo] for d in ctx.attr.exported_deps]
    private_deps = [d[LeanInfo] for d in ctx.attr.private_deps]
    plain_deps = [d[LeanInfo] for d in ctx.attr.deps]
    deps = exported_deps + private_deps + plain_deps

    # An ordinary file reads all data of all its imports. So does, here, a `module` file with an
    # `import all` or a `meta import`: Lean would accept less, but a missing file is an error.
    if ctx.attr.is_module and not private_deps:
        arts = depset(transitive = [d.exported for d in deps])
        art_files = depset(transitive = [d.exported_files for d in deps])
        arts_json = _exported_arts
    else:
        arts = depset(transitive = [d.all for d in deps])
        art_files = depset(transitive = [d.all_files for d in deps])
        arts_json = _all_arts

    # What Lake passes too. The paths are expanded when the action runs, not held in memory.
    setup = out(base + ".setup.json")
    content = ctx.actions.args()
    content.set_param_file_format("multiline")
    content.add_joined(
        arts,
        map_each = arts_json,
        join_with = ",",
        format_joined = json.encode({
            "dynlibs": [],
            "isModule": ctx.attr.is_module,
            "name": name,
            "options": {},
            "package": ctx.attr.package,
            "plugins": [],
        }).replace("%", "%%").removesuffix("}") + ',"importArts":{%s}}',
        omit_if_empty = False,
    )
    ctx.actions.write(setup, content)

    args = ctx.actions.args()
    args.add(ctx.file.src)
    args.add("-o", olean[0])
    args.add("-i", ilean)
    args.add("-c", c)
    args.add("--setup", setup)
    args.add("-DwarningAsError=true")

    log = []
    action = dict(
        inputs = depset(
            [ctx.file.src, setup, toolchain.dist] + ctx.files.data,
            transitive = [art_files],
        ),
        mnemonic = "LeanCompile",
        progress_message = "Compiling Lean module " + name,
        resource_set = _MEMORY[ctx.attr.memory],
        toolchain = LEAN_TOOLCHAIN,
    )
    if ctx.attr.log:
        log = [out(base + ".log")]
        ctx.actions.run_shell(
            command = 'log=$1; shift; "$@" > "$log" 2>&1 || { cat "$log" >&2; exit 1; }',
            arguments = [log[0].path, toolchain.lean, args],
            outputs = olean + ir + [ilean, c] + log,
            **action,
        )
    else:
        ctx.actions.run(
            executable = toolchain.lean,
            arguments = [args],
            outputs = olean + ir + [ilean, c],
            **action,
        )

    o = out(base + ".o")
    ctx.actions.run(
        executable = toolchain.leanc,
        arguments = ["-c", "-o", o.path, c.path, "-O3", "-DNDEBUG", "-DLEAN_EXPORTING"],
        inputs = [c, toolchain.dist],
        outputs = [o],
        mnemonic = "LeanC",
        progress_message = "Compiling C of Lean module " + name,
        toolchain = LEAN_TOOLCHAIN,
    )

    direct = struct(name = name, olean = tuple(olean), ir = tuple(ir))
    return [
        DefaultInfo(files = depset(olean + log)),
        LeanInfo(
            all = depset([direct], transitive = [d.all for d in deps]),
            all_files = depset(olean + ir, transitive = [d.all_files for d in deps]),
            direct = direct,
            exported = depset([direct], transitive = [d.exported for d in exported_deps]),
            exported_files = depset(
                olean[:1],
                transitive = [d.exported_files for d in exported_deps],
            ),
            objects = depset([o], transitive = [d.objects for d in deps]),
        ),
        OutputGroupInfo(
            c = [c],
            ilean = [ilean],
            log = log,
            object = [o],
            setup = [setup],
        ),
    ]

lean_module = rule(
    implementation = _lean_module_impl,
    doc = "Compiles one Lean module. `lean_modules` declares these from the import graph.",
    attrs = {
        "data": attr.label_list(
            allow_files = True,
            doc = "Files the module reads while it compiles, as with `include_str`.",
        ),
        "deps": attr.label_list(
            doc = "Modules that a `module` file imports without `public`.",
            providers = [LeanInfo],
        ),
        "exported_deps": attr.label_list(
            doc = "Modules it imports with `public import`; every import of an ordinary file.",
            providers = [LeanInfo],
        ),
        "is_module": attr.bool(doc = "Whether the file starts with `module`."),
        "log": attr.bool(doc = "Write Lean's messages to <module>.log, not to the terminal."),
        "memory": attr.string(default = "1g", values = _MEMORY.keys()),
        "module": attr.string(doc = "The module's name; by default the target's."),
        "package": attr.string(doc = "The package name that Lean puts into native symbols."),
        "private_deps": attr.label_list(
            doc = "Modules it imports with `import all` or `meta import`.",
            providers = [LeanInfo],
        ),
        "src": attr.label(allow_single_file = [".lean"], mandatory = True),
    },
    toolchains = [LEAN_TOOLCHAIN],
)

def lean_modules(modules, package, data = {}, log = [], memory = {}, **kwargs):
    """Declares a `lean_module` for every module of an import graph.

    Args:
      modules: `MODULES` of a repository made by `lean.graph`.
      package: the Lean package name.
      data: module name -> files that the module reads while it compiles.
      log: modules whose messages go to a file.
      memory: module name -> memory to reserve, where the default is too little.
      **kwargs: attributes for every module.
    """
    for option in [data, log, memory]:
        for name in option:
            if name not in modules:
                fail("no such module: " + name)
    for name, m in modules.items():
        deps = {"exported": [], "private": [], "": []}
        for imp, kind in m["imports"].items():
            if "private" in kind:
                deps["private"].append(imp)
            if "exported" in kind:
                deps["exported"].append(imp)
            elif not kind:
                deps[""].append(imp)
        lean_module(
            name = name,
            src = m["src"],
            data = data.get(name, []),
            deps = deps[""],
            exported_deps = deps["exported"],
            is_module = m["is_module"],
            log = name in log,
            memory = memory.get(name, "1g"),
            package = package,
            private_deps = deps["private"],
            **kwargs,
        )

def _lean_library_impl(ctx):
    return [DefaultInfo(files = depset(
        transitive = [d[DefaultInfo].files for d in ctx.attr.modules],
    ))]

lean_library = rule(
    implementation = _lean_library_impl,
    doc = "A name for a set of modules.",
    attrs = {"modules": attr.label_list(mandatory = True, providers = [LeanInfo])},
)

def _lean_binary_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]

    # In bin/, because `feijoa` and the directory `Feijoa` are one name on macOS.
    exe = ctx.actions.declare_file("bin/" + ctx.label.name)
    objects = ctx.attr.main[LeanInfo].objects

    # Inputs that the linker does not read, so the program's bytes do not depend on them.
    proofs = [f for m in ctx.attr.proofs for f in m[LeanInfo].direct.olean]
    args = ctx.actions.args()
    args.use_param_file("@%s", use_always = True)
    args.add("-o", exe)
    args.add_all(objects)
    if ctx.attr.support_interpreter:
        args.add("-rdynamic")
    ctx.actions.run(
        executable = toolchain.leanc,
        arguments = [args],
        inputs = depset([toolchain.dist] + proofs, transitive = [objects]),
        outputs = [exe],
        mnemonic = "LeanLink",
        progress_message = "Linking %{label}",
        toolchain = LEAN_TOOLCHAIN,
    )
    return [DefaultInfo(
        executable = exe,
        files = depset([exe]),
        runfiles = ctx.runfiles([exe]),
    )]

lean_binary = rule(
    implementation = _lean_binary_impl,
    attrs = {
        "main": attr.label(
            doc = "The module that defines `main`.",
            mandatory = True,
            providers = [LeanInfo],
        ),
        "proofs": attr.label_list(
            doc = "Modules that Lean must accept before the program is linked, though it uses none of them.",
            providers = [LeanInfo],
        ),
        "support_interpreter": attr.bool(doc = "As Lake's `supportInterpreter`."),
    },
    executable = True,
    toolchains = [LEAN_TOOLCHAIN],
)

def _lean_build_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n", is_executable = True)
    files = depset(transitive = [d[DefaultInfo].files for d in ctx.attr.modules])
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(transitive_files = files))]

lean_build_test = rule(
    implementation = _lean_build_test_impl,
    doc = "Passes when its modules compile: for tests that Lean checks, such as `#guard`.",
    attrs = {"modules": attr.label_list(mandatory = True, providers = [LeanInfo])},
    test = True,
)

_LaxInfo = provider(
    doc = "Whether a module is compiled without the option that makes a warning an error.",
    fields = ["lax"],
)

def _warnings_aspect_impl(target, _ctx):
    compilations = [a for a in target.actions if a.mnemonic == "LeanCompile"]
    strict = [a for a in compilations if "-DwarningAsError=true" in a.argv]
    return [_LaxInfo(lax = not compilations or len(strict) < len(compilations))]

_warnings_aspect = aspect(implementation = _warnings_aspect_impl)

def _lean_warnings_test_impl(ctx):
    lax = [str(m.label) for m in ctx.attr.modules if m[_LaxInfo].lax]
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n" + (
        "echo '{} of {} Lean modules let warnings pass: {}' >&2; exit 1\n".format(
            len(lax),
            len(ctx.attr.modules),
            " ".join(lax[:5]),
        ) if lax else ""
    ), is_executable = True)
    return [DefaultInfo(executable = exe)]

lean_warnings_test = rule(
    implementation = _lean_warnings_test_impl,
    doc = "Passes when every one of `modules` is compiled with warnings as errors. It reads the commands and compiles nothing.",
    attrs = {"modules": attr.label_list(
        allow_empty = False,
        aspects = [_warnings_aspect],
        mandatory = True,
        providers = [LeanInfo],
    )},
    test = True,
)

_LinkInfo = provider(
    doc = "What the step that links a program reads.",
    fields = ["inputs"],
)

def _link_aspect_impl(target, _ctx):
    links = [a.inputs for a in target.actions if a.mnemonic == "LeanLink"]
    return [_LinkInfo(inputs = depset(transitive = links))]

_link_aspect = aspect(implementation = _link_aspect_impl)

def _lean_proof_dependency_test_impl(ctx):
    proofs = ctx.attr.proofs[LeanInfo].direct.olean
    errors = []
    read = {f: None for f in ctx.attr.program[_LinkInfo].inputs.to_list()}
    if not proofs or [f for f in proofs if f not in read]:
        errors.append("{} is built without waiting for {}".format(ctx.attr.program.label, ctx.attr.proofs.label))

    # The answer for this program must be no, which tests the question.
    read = {f: None for f in ctx.attr.unproved[_LinkInfo].inputs.to_list()}
    if not read or [f for f in proofs if f in read]:
        errors.append("{} waits for {}".format(ctx.attr.unproved.label, ctx.attr.proofs.label))
    if ctx.attr.users:
        errors.append("these targets use {}: {}".format(ctx.attr.unproved.label, " ".join(ctx.attr.users)))
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, "#!/bin/sh\n" + "".join([
        "echo 'PROOF DEPENDENCY FAILED: {}' >&2\n".format(e)
        for e in errors
    ]) + ("exit 1\n" if errors else ""), is_executable = True)
    return [DefaultInfo(executable = exe)]

_lean_proof_dependency_test = rule(
    implementation = _lean_proof_dependency_test_impl,
    attrs = {
        "program": attr.label(aspects = [_link_aspect], mandatory = True),
        "proofs": attr.label(mandatory = True, providers = [LeanInfo]),
        "unproved": attr.label(aspects = [_link_aspect], mandatory = True),
        "users": attr.string_list(doc = "The targets that use `unproved`."),
    },
    test = True,
)

def _lean_proof_dependency_test_macro_impl(name, visibility, unproved, **kwargs):
    # Bazel writes a label of this package as ":name" here, however the BUILD file spells it.
    label = "\":{}\"".format(unproved.name)
    _lean_proof_dependency_test(
        name = name,
        unproved = unproved,
        users = [
            target
            for target, attrs in native.existing_rules().items()
            if any([label in repr(attrs[a]) for a in attrs])
        ],
        visibility = visibility,
        **kwargs,
    )

lean_proof_dependency_test = macro(
    implementation = _lean_proof_dependency_test_macro_impl,
    doc = """Passes when the step that links `program` reads `proofs`, and nothing uses `unproved`.

`unproved` is the same program without that wait, and private to its package. As a finalizer this runs
after the rest of the BUILD file, so it sees every target of the package but those that finalizers make.
Those are `gate_test`s, which refuse that program themselves. It reads the build and compiles nothing.""",
    attrs = {
        "program": attr.label(mandatory = True, configurable = False),
        "proofs": attr.label(mandatory = True, configurable = False),
        "size": attr.string(configurable = False),
        "tags": attr.string_list(configurable = False),
        "unproved": attr.label(mandatory = True, configurable = False),
    },
    finalizer = True,
)

def _lean_env_impl(ctx):
    toolchain = ctx.toolchains[LEAN_TOOLCHAIN]
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.write(exe, """\
#!/bin/sh
# Written by the rule lean_env. `bazel run` starts it in the runfiles, which hold the modules.
set -eu
LEAN_PATH=$PWD
LEAN_SYSROOT=$(cd "{dist}" && pwd -P)
PATH=$LEAN_SYSROOT/bin:$PATH
export LEAN_PATH LEAN_SYSROOT PATH
cd "${{BUILD_WORKING_DIRECTORY:-.}}"
exec "$@"
""".format(dist = toolchain.dist.short_path), is_executable = True)
    return [DefaultInfo(
        executable = exe,
        runfiles = ctx.runfiles(
            [toolchain.dist] + ctx.files.programs,
            transitive_files = depset(transitive = [m[LeanInfo].all_files for m in ctx.attr.modules]),
        ),
    )]

lean_env = rule(
    implementation = _lean_env_impl,
    doc = """Runs a command with `lean` on the PATH and compiled modules on the LEAN_PATH.

Its runfiles hold exactly these modules, what they import, and `programs`. `bazel-bin` is no
substitute: Bazel leaves out of it what it found in a cache, and keeps outputs of deleted files.""",
    attrs = {
        "modules": attr.label_list(mandatory = True, providers = [LeanInfo]),
        "programs": attr.label_list(doc = "Programs to put in bin/."),
    },
    executable = True,
    toolchains = [LEAN_TOOLCHAIN],
)
