# 2026-12-27 — Lake is removed

- **Decision (owner, 2026-12-27):** "Let's completely replace lake, we don't need it anymore", editor support included, as fast as is safely possible, because slow checks held up merges ([the move of the merge check](2026-12-27-merge-checks-on-bazel.md)).
- **Change:** `lakefile.toml`, `lake-manifest.json` and the stand-in for the `lake` command are deleted. `scripts/bazel-env.sh` builds what the gates load and sets `FEIJOA_BUILD` to its folder. Nothing makes or reads a `.lake` any more.
- **What two gates check instead:**
  - Gate `[5/7]` compared the modules that `feijoa-audit` loads with the targets in `lakefile.toml`. It now compares them with the source files: the roots and every module under `Feijoa/Cost/` must be loaded, and their imports must reach every other module under `Feijoa/`. This is stricter, because a module that nothing imports used to pass unseen.
  - `feijoa-audit` refused a build that was not in the working directory's `.lake`. It now takes the list of cost modules from the build that it loads, and gate `[5/7]` compares that list with the sources.
- **Negative controls:** `scripts/test-verify-gates.sh` runs the new check of gate `[5/7]` with each root and each cost module left out, with a module that nothing imports, and with one that only a comment names. Each fails for its reason. By hand: an unused variable added to `Main.lean` fails the build of gate `[2/7]`. The option that let a module keep its warnings is gone.
- **Replay:** `bash scripts/verify.sh`.
