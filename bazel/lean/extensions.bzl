"""Module extension: downloads Lean and reads the import graph of the sources."""

load(":graph.bzl", "lean_graph")
load(":versions.bzl", "PLATFORMS", "SHA256")

_TOOLCHAIN_BUILD = """\
load("@@{rules}//bazel/lean:toolchain.bzl", "lean_toolchain")

package(default_visibility = ["//visibility:public"])

# One directory rather than 18,000 files: Bazel then links one path into each sandbox. The
# repository's name holds the Lean version, so another version is another path and rebuilds.
lean_toolchain(
    name = "toolchain",
    dist = "dist",
    version = "{version}",
)
"""

def _lean_dist_impl(rctx):
    platform = PLATFORMS[rctx.attr.platform]
    rctx.download_and_extract(
        url = "https://github.com/leanprover/lean4/releases/download/v{v}/lean-{v}-{a}.tar.zst".format(
            v = rctx.attr.version,
            a = platform.archive,
        ),
        sha256 = rctx.attr.sha256,
        strip_prefix = "lean-{}-{}".format(rctx.attr.version, platform.archive),
        output = "dist",
    )
    rctx.file("BUILD.bazel", _TOOLCHAIN_BUILD.format(
        rules = Label("//bazel/lean").repo_name,
        version = rctx.attr.version,
    ))
    return rctx.repo_metadata(reproducible = True)

_lean_dist = repository_rule(
    implementation = _lean_dist_impl,
    attrs = {
        "platform": attr.string(mandatory = True, values = PLATFORMS.keys()),
        "sha256": attr.string(mandatory = True),
        "version": attr.string(mandatory = True),
    },
)

def _lean_toolchains_impl(rctx):
    build = ""
    for platform, dist in rctx.attr.dists.items():
        build += """\
toolchain(
    name = "{platform}",
    exec_compatible_with = {constraints},
    target_compatible_with = {constraints},
    toolchain = "@@{dist}//:toolchain",
    toolchain_type = "{type}",
)
""".format(
            constraints = [str(Label(c)) for c in PLATFORMS[platform].constraints],
            dist = dist.repo_name,
            platform = platform,
            type = Label("//bazel/lean:toolchain_type"),
        )
    rctx.file("BUILD.bazel", build)

_lean_toolchains = repository_rule(
    implementation = _lean_toolchains_impl,
    attrs = {"dists": attr.string_keyed_label_dict(mandatory = True)},
)

def _host_platform(mctx):
    os = "macos" if mctx.os.name.startswith("mac") else mctx.os.name
    arch = {"amd64": "x86_64", "arm64": "aarch64"}.get(mctx.os.arch, mctx.os.arch)
    return "{}_{}".format(os, arch)

def _lean_impl(mctx):
    tags = [t for m in mctx.modules for t in m.tags.toolchain if m.is_root]
    if len(tags) != 1:
        fail("the root module must have exactly one lean.toolchain(...)")
    spec = mctx.read(tags[0].version_file).strip()
    version = spec.rpartition(":v")[2]
    if version not in SHA256:
        fail("{} asks for {}, whose archive hashes are not in bazel/lean/versions.bzl".format(
            tags[0].version_file,
            spec,
        ))

    # Only the archive of a platform that a build uses is downloaded.
    dists = {}
    for platform, sha256 in SHA256[version].items():
        name = "lean_{}_{}".format(version.replace(".", "_").replace("-", "_"), platform)
        _lean_dist(name = name, platform = platform, sha256 = sha256, version = version)
        dists[platform] = name
    host = _host_platform(mctx)
    if host not in dists:
        fail("Lean {} has no archive for {}".format(version, host))
    _lean_toolchains(
        name = "lean_toolchains",
        dists = {p: "@{}//:toolchain".format(n) for p, n in dists.items()},
    )

    for module in mctx.modules:
        for tag in module.tags.graph:
            lean_graph(
                name = tag.name,
                lean = "@{}//:dist/bin/lean".format(dists[host]),
                roots = tag.roots,
            )

lean = module_extension(
    implementation = _lean_impl,
    tag_classes = {
        "graph": tag_class(attrs = {
            "name": attr.string(mandatory = True),
            "roots": attr.string_dict(
                doc = "Root module name -> source directory, relative to the workspace.",
                mandatory = True,
            ),
        }),
        "toolchain": tag_class(attrs = {
            "version_file": attr.label(
                doc = "A `lean-toolchain` file.",
                mandatory = True,
            ),
        }),
    },
)
