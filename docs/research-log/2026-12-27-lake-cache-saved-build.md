# 2026-12-27 — The Saved Build from Lake's Artifact Cache: Tried, Not Adopted

- **Question:** can cloud workers start from Lake's artifact cache instead of the `.lake` archive in the release `saved-build`?
- **Result:** yes. The full `scripts/verify.sh` and `scripts/verify-lib.sh` pass on a tree restored from it, and neither recompiled a Lean module.
- **Decision (owner, 2026-12-27):** do not adopt it. It would save each worker about 17 s, and the owner is moving toward a Bazel build with a shared cache, which would replace it. What cost real time was `feijoa-runner`'s daily download limit, which sent workers to build from scratch; it is being removed instead. Reconsider if the Bazel cache is dropped or long delayed.
- **Measured** at `35aa18f` on a 4-core cloud worker with 15 GB, Lean 4.36.0, one run each:

| | `.lake` archive, in use | Lake's cache |
| --- | --- | --- |
| Size | 368 MB | 66 MB |
| Restore, after the download | 23 to 25 s to unpack, from an earlier session | 0.7 s to unpack and unstage, 6.2 s in `lake build` |
| `verify.sh` afterwards | not run | 16 min 20 s |

- **Same outputs:** every file under `.lake/build/{lib,ir}` equals the one from the `.lake` archive, apart from Lake's own `.trace` and `.setup.json` files. Lake unpacked all 249 modules and linked both programs.
- **After an edit:** in a second clone, a comment added to `Feijoa/CLI/Json/Defs.lean` rebuilt that one module, with none of the cache settings still set.
- **Not tested:** packing on GitHub. Filling the cache, with a `lake build` over a tree that was already built, took 50 s here on 4 cores.
- **Replay:** commit `e3cb3b4` of pull request #460 (`git fetch origin pull/460/head`, since a squash merge leaves it out of `main`) has the packing script, the `save-build.yml` steps and the restore commands (in `docs/testing.md`).
