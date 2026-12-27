# 2026-12-27 — The Saved Build from Lake's Artifact Cache

- **Change:** `scripts/pack-lake-cache.py` packs the outputs of a build made with `LAKE_ARTIFACT_CACHE=true`, without the two linked programs. `save-build.yml` publishes the archive beside `feijoa-build-*`. It is interim: the owner is moving toward a Bazel build with a shared cache.
- **Result:** the full `scripts/verify.sh` and `scripts/verify-lib.sh` pass on a tree restored from it, and neither recompiled a Lean module.
- **Measured** at `35aa18f` on a 4-core cloud worker with 15 GB, Lean 4.36.0, one run each:

| | `feijoa-build-*` | `feijoa-lake-cache-*` |
| --- | --- | --- |
| Size | 368 MB | 66 MB |
| Restore | 23 to 25 s, from an earlier session | 0.7 s to unpack and unstage, 6.2 s in `lake build` |
| `verify.sh` | not run | 16 min 20 s |

- **Same outputs:** every file under `.lake/build/{lib,ir}` equals the one from `feijoa-build-*`, apart from Lake's own `.trace` and `.setup.json` files. Lake unpacked all 249 modules and linked both programs.
- **After an edit:** in a second clone, a comment added to `Feijoa/CLI/Json/Defs.lean` rebuilt that one module, with none of the cache settings still set.
- **Not tested:** the workflow on GitHub. The build that fills the cache took 50 s here on 4 cores, which the `save` job would add after each merge.
- **Replay:** the commands in [testing.md](../testing.md), section 4.
