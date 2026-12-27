# ADR-28: Check each module once, against its imports' checked interfaces

- **Status:** Owner decision, 2026-12-27, being built. [The specification](../design/specification.md#generated-files) says what each file guarantees, and [the design for object files](../design/object-files.md) owns the formats, the steps and the order of work.
- **Decision:** A build checks a module by taking the statements and definitions of its imports as given, from their checked interfaces. Once this is proved correct for the checker that runs, no full check has to follow. Until then a full check still runs, and only a full check makes a source *checked*.
- **Rationale:** Checking a module today processes everything it imports again, from source. That repeats most of the work whenever little has changed, and the cost grows with the library that the [vision](../vision.md#the-libraries) asks for. If each module's own check covers its proofs, a change to one proof means checking one module.
- **How it works:** Elaborating a module `M` writes an interface file (`M.fji`) and a core file (`M.fjo`). Checking it writes a checked interface (`M.fjk`) and a check record (`M.fjr`), which holds digests of `M.fjk` and of the checked interfaces that the check took as given. A last step, the *join*, compares those digests with the checked interfaces being joined. It fails if some check used another version of an import, and it lists the axioms.
- **What must be proved first:** if every module of a source passes against its imports, and the join finds that the checks agree, then the guarantees of a full check hold for the whole source:
  1. the declarations of all the modules, joined, are derivable (invariant 1);
  2. the reported assumptions include every axiom that a declaration depends on through any import (invariant 3);
  3. the matcher accepted every module against the same imports that it is joined with, and no module has a hole or a missing import (invariants 2 and 4).
- **Consequences:**
  - A module that passes this way is reported as *passing against its imports*, never as *checked*, *accepted* or *verified*.
  - Feijoa still trusts the build to give each step the right source, and trusts stored files not to be forged ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)).
  - On `main` so far: a module sees only the modules it imports (#459), names are looked up among visible symbols only (#466), and `feijoa elaborate` and `feijoa check --core` write and read interface and core files (#476). Checked interfaces, check records and the join do not exist yet.
- **Revisit if:** the proof needs changes to the core language or the trusted base that cost more than checking the whole source, or a full check stays fast enough at the size the library reaches.
