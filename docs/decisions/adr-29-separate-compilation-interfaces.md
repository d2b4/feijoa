# ADR-29: Separate module checking against checked interfaces

- **Status:** Owner decision, 2026-12-27 (recorded in [specification.md](../design/specification.md#generated-files), #459; composition proof not yet built).
- **Decision:** A build checks each module in steps using generated files (core file, interface file, and checked interface), where checking a module takes its imports' checked interfaces as given. Once the composition theorem below is proved for the checker that runs, no trailing whole-graph full check is required.
- **Rationale:** Checking each of the 111 `.fj` modules individually under Bazel currently rechecks every transitive import from source and costs ~13 CPU-minutes where `lib/Lib.fj` alone takes ~1 minute ([bazel/README.md](../../bazel/README.md#what-is-missing)). Scaling `lib/` to replace Quince ([vision.md](../vision.md#the-libraries)) requires incremental per-module checking that composes soundly.
- **Required proof before stopping the full check:** Show that if every module of a source passes against its imports' checked interfaces, then a full check's guarantees hold for the whole source ([specification.md](../design/specification.md#generated-files)):
  1. the declarations of all modules, joined, are derivable (invariant 1);
  2. the reported assumptions include every axiom a declaration depends on through any import (invariant 3);
  3. the matcher accepted every module against the same imports it was joined with, and no module has a hole or missing import (invariants 2 and 4).
- **Consequences:**
  - Until that theorem is proved for the running checker, a full check MUST still run, and only a full check makes a source *checked*, *accepted*, or *verified*; a per-module pass is reported as *passes against its imports*.
  - The build wiring and storage (giving each step the right files and returning unchanged bytes) remain trusted like other local files ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
  - Elaboration isolation (#459: each module sees only its own import closure) is the first prerequisite already on `main`.
- **Revisit if:** The composition proof requires changes to the core language or trusted base whose cost outweighs whole-graph checking, or if a simpler whole-library check suffices at Quince's scale.
