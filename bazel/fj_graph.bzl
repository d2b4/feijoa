"""Module extension: reads the import graph of `.fj` files, as `lean.graph` does for Lean.

`feijoa` cannot list imports here, because Bazel has not built it yet, so this reads the `module` and
`import` lines itself. It cannot cause a wrong verdict: `feijoa` still resolves every import, and an
import missed here is a file that the sandbox hides, which is an error.
"""

def _words(line):
    return [w for w in line.partition("--")[0].replace("\t", " ").split(" ") if w]

def _header(text):
    """The module that a file declares, and the modules it imports."""
    module = None
    imports = []
    for line in text.replace("\r", "").split("\n"):
        words = _words(line)
        if not words:
            continue
        if words[0] == "module" and len(words) > 1 and not module:
            module = words[1]
        elif words[0] == "import" and len(words) > 1:
            words = [w for w in words[1:] if w != "qualified"]
            if words:
                imports.append(words[0].partition("(")[0])
        else:
            break  # the first declaration
    return module, imports

def _fj_files(rctx, top):
    files = []
    stack = [top]
    for _ in range(1000000):  # Starlark has no `while`
        if not stack:
            return files
        for child in stack.pop().readdir(watch = "yes"):
            if str(child) in [str(rctx.workspace_root) + "/" + e for e in rctx.attr.exclude]:
                continue
            if child.is_dir:
                stack.append(child)
            elif child.basename.endswith(".fj"):
                files.append(child)
    fail("too many directories under " + str(top))

def _fj_graph_impl(rctx):
    workspace = str(rctx.workspace_root) + "/"
    found = {}
    for package in rctx.attr.packages:
        for path in _fj_files(rctx, rctx.workspace_root.get_child(package)):
            src = str(path).removeprefix(workspace)
            module, imports = _header(rctx.read(path, watch = "yes"))
            if not module:
                fail("{} does not start with a `module` line".format(src))
            if module in found:
                fail("{} and {} both declare module {}".format(found[module].src, src, module))
            found[module] = struct(imports = imports, package = package, src = src)

    packages = {package: {} for package in rctx.attr.packages}
    for module, m in sorted(found.items()):
        # The `--root` where feijoa looks this module up: A.B is root/A/B.fj or root/B.fj.
        suffix = "/" + module.replace(".", "/") + ".fj"
        root = m.src.removesuffix(suffix) if m.src.endswith(suffix) else m.src.rpartition("/")[0]
        packages[m.package][module] = {
            "deps": [
                "//{}:{}".format(found[i].package, i)
                for i in sorted({i: True for i in m.imports})
                if i in found  # otherwise the check says that the module is missing
            ],
            "root": root,
            "src": m.src.removeprefix(m.package + "/"),
        }
    rctx.file("BUILD.bazel", "")
    rctx.file("modules.bzl", "MODULES = " + json.encode_indent(packages, indent = "  ") + "\n")

_fj_graph = repository_rule(
    implementation = _fj_graph_impl,
    attrs = {
        "exclude": attr.string_list(),
        "packages": attr.string_list(mandatory = True),
    },
)

def _fj_impl(mctx):
    for module in mctx.modules:
        for tag in module.tags.graph:
            _fj_graph(name = tag.name, exclude = tag.exclude, packages = tag.packages)

fj = module_extension(
    implementation = _fj_impl,
    tag_classes = {
        "graph": tag_class(attrs = {
            "exclude": attr.string_list(doc = "Files and directories to leave out."),
            "name": attr.string(mandatory = True),
            "packages": attr.string_list(
                doc = "Directories with a BUILD file that calls `fj_modules`.",
                mandatory = True,
            ),
        }),
    },
)
