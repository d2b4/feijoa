"""Repository rule: the import graph of the Lean sources, read by Lean's own header parser.

No BUILD file repeats an `import`. Bazel watches every source file, and after an edit this rule runs
again; the build graph changes only if an import did.
"""

def _find_sources(rctx, module, path, found):
    """Adds `path.lean` and the files under `path/` to `found` (module name -> path)."""
    stack = [(module, path)]
    for _ in range(1000000):  # Starlark has no `while`
        if not stack:
            return
        name, base = stack.pop()
        src = rctx.path(str(base) + ".lean")
        if src.exists:
            found[name] = src
        if base.is_dir:
            children = {}
            for child in base.readdir(watch = "yes"):
                stem = child.basename.removesuffix(".lean")
                if child.is_dir or stem != child.basename:
                    children[stem] = True
            stack.extend([(name + "." + c, base.get_child(c)) for c in children])
    fail("too many directories under " + str(path))

def _lean_graph_impl(rctx):
    root = str(rctx.workspace_root)
    found = {}
    for module, src_dir in rctx.attr.roots.items():
        top = rctx.workspace_root if src_dir == "." else rctx.workspace_root.get_child(src_dir)

        # Also notices a root file or directory that is added or removed.
        rctx.watch(str(top) + "/" + module + ".lean")
        before = len(found)
        _find_sources(rctx, module, top.get_child(module), found)
        if len(found) == before:
            fail("no Lean source for root module {} in {}".format(module, src_dir))
    modules = sorted(found)
    for module in modules:
        rctx.watch(found[module])

    result = rctx.execute(
        [rctx.path(rctx.attr.lean), "--deps-json"] + [str(found[m]) for m in modules],
        quiet = True,
    )
    if result.return_code != 0:
        fail("lean --deps-json failed:\n" + result.stderr)
    headers = json.decode(result.stdout)["imports"]
    if len(headers) != len(modules):
        fail("lean --deps-json described {} of {} files".format(len(headers), len(modules)))

    graph = {}
    for module, header in zip(modules, headers):
        # With a malformed header the module has no imports here, and its compilation reports why.
        parsed = header.get("result") or {"imports": [], "isModule": False}
        imports = {}
        for imp in parsed["imports"]:
            if imp["module"] not in found:
                continue  # from the toolchain, or missing: then its compilation says so
            old = imports.get(imp["module"], struct(exported = False, private = False))
            imports[imp["module"]] = struct(
                exported = old.exported or imp["isExported"],
                # `import all` and `meta import` read more than the public interface.
                private = old.private or imp["importAll"] or imp["isMeta"],
            )
        graph[module] = {
            "imports": {
                m: ("exported" if i.exported else "") + (" private" if i.private else "")
                for m, i in sorted(imports.items())
            },
            "is_module": parsed["isModule"],
            "src": str(found[module]).removeprefix(root + "/"),
        }
    rctx.file("BUILD.bazel", "")
    rctx.file("modules.bzl", "MODULES = " + json.encode_indent(graph, indent = "  ")
        .replace(": true", ": True").replace(": false", ": False") + "\n")

lean_graph = repository_rule(
    implementation = _lean_graph_impl,
    attrs = {
        "lean": attr.label(mandatory = True),
        "roots": attr.string_dict(mandatory = True),
    },
)
