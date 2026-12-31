# ADR-38: Bazel is the only build

- **Status:** Accepted. The sponsor decided it on 2026-12-27. An agent wrote this record on 2026-12-31 from the research log, because the decision had none ([#608](https://github.com/d2b4/feijoa/issues/608)). It does not reopen the decision.
- **Decision:** Bazel builds Feijoa, runs its tests and checks every `.fj` module of `lib/` and `examples/`. Lake, Lean's own build tool, is removed: there is no `lakefile.toml`. The rules in [`bazel/`](../../bazel/README.md) are Feijoa's own.
- **Rationale:** Slow checks before a merge held up all work, and the sponsor asked to replace Lake completely because it was no longer needed ([the move of the merge check](../research-log/2026-12-27-merge-checks-on-bazel.md)). What Bazel brings:
  - A target for each `.fj` module and each test script. Lake has none for the `.fj` files, so any change checked the whole library again. This was the reason to prefer Bazel. A shared cache alone was not, because Lake has one for the Lean modules ([prototype, "After review"](../research-log/2026-12-26-bazel-prototype.md)).
  - A step that reads a file which it does not declare fails, because the sandbox hides that file.
- **Alternatives:**
  - *Lake alone,* with its artifact cache. It was tried for cloud workers. It would have saved each about 17 s, and it does nothing for the `.fj` modules and the test scripts ([trial](../research-log/2026-12-27-lake-cache-saved-build.md)).
  - *Lake beside Bazel,* as in the prototype. Every new program and option would be declared twice, and a comparison would have to show that the two builds agree. On the last day of both, all 953 compiled files were identical, so the second build told us nothing new.
  - *Bazel with rules for Lean that others maintain,* such as [pulseengine/rules_lean](https://github.com/pulseengine/rules_lean). The sponsor asked for a prototype without the community's rules ([prototype](../research-log/2026-12-26-bazel-prototype.md)). No reason is recorded, and nobody compared them with ours.
- **Consequences:**
  - Lean's editor support, which reads `lakefile.toml`, does not work in this repository. The sponsor accepted that, because nobody edits Feijoa in an editor ([the removal](../research-log/2026-12-27-lake-removed.md)).
  - Feijoa maintains its Lean rules, which a new Lean version may break. Nothing compares their output with Lake's any more.
  - A result from Bazel's cache is trusted: that the step ran with that result, and that it declared every file it reads. [The specification](../design/specification.md#what-a-passing-merge-check-rests-on) lists this, and a weekly run without a cache checks it.
  - Feijoa cannot depend on a Lake package without rules for it. It depends on none.
- **Revisit if:** somebody wants to edit Feijoa in an editor, the weekly run without a cache fails on sources that a merge check passed, or a new Lean version costs days of work on the rules.
