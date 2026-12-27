"""The Lean archives this build can download. To move to another Lean version, add its hashes."""

PLATFORMS = {
    "linux_aarch64": struct(
        archive = "linux_aarch64",
        constraints = ["@platforms//os:linux", "@platforms//cpu:aarch64"],
    ),
    "linux_x86_64": struct(
        archive = "linux",
        constraints = ["@platforms//os:linux", "@platforms//cpu:x86_64"],
    ),
    "macos_aarch64": struct(
        archive = "darwin_aarch64",
        constraints = ["@platforms//os:macos", "@platforms//cpu:aarch64"],
    ),
    "macos_x86_64": struct(
        archive = "darwin",
        constraints = ["@platforms//os:macos", "@platforms//cpu:x86_64"],
    ),
}

# Lean version -> platform -> SHA-256 of lean-<version>-<archive>.tar.zst from the Lean 4 releases.
SHA256 = {
    "4.36.0": {
        "linux_aarch64": "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726",
        "linux_x86_64": "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
        "macos_aarch64": "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd",
        "macos_x86_64": "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce",
    },
}
