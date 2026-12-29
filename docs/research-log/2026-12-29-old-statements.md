# 2026-12-29 — What the Statements about the Checker Kept with #544

- **Question:** #544 changes the evaluator, and some audited theorems are stated with relations that are built from it, such as `BidirSig` in `checkSig_complete`. Such a theorem says something else now, although its text is the same. Does each old statement, read with its old definitions, still hold?
- **Method:** [`old_statements.py`](../experiments/statement-changes/old_statements.py) copies the definitions of an earlier commit into the namespace `Feijoa.Old` and has Lean prove the old statements from the new ones:
  1. Each old function of the evaluator, conversion and the checker is the new one with `GlueCmp.asWritten`. Lean's kernel accepts `rfl` for each.
  2. Each derivation over an old relation gives one over the new relation, constructor by constructor.
  3. `checkDecl` accepts every declaration that the old one accepted, with the same fuel (`checkDecl_accepts`). So a module or a file that was accepted still is, with the same result (`checkModDecls_accepts`, `checkSurfaceValidatedModules_accepts`).
  4. So the relations that record an accepting run still hold wherever they held: `Joins`, `SeparateChecks` and `ModuleChecked` of the front end, and `CheckpointsValid`, `AcceptedSnapshotSound` and `ServerStateInv` of the language server.
- **Result:** 32 old statements hold: the 24 whose text changed, and eight that mention a changed relation under the same text. They have the old relations in them, and the program that runs now. 31 follow from the new statements, and `recordPreCheckDiagnostic_preserves_inv` has its old proof over the old relation. The base is `f7a22b2`. The script prints `[propext, Quot.sound]` for each theorem, or that and `Classical.choice` for the four about the language server's snapshots and state. The last lines of its output are these, with the names in the second shortened here:

  ```text
  19 relations are built from the evaluator
  Statements with such a relation that are not proved in the old words: Joins.nil, Joins.cons, SeparateChecks.sound, SeparateChecks, SeparateChecks, checkModule_sound, ModuleChecked, analyzeDocument_checkedOk_sound, handleMessage_checkedOk_sound, handleRawMessage_checkedOk_sound
  24 statements changed, 32 proved; lean exited with 0
  ```

- **Not proved in the old words:** the ten statements in that second line.
  - `SeparateChecks.sound`, `checkModule_sound` and the three of the language server conclude that a run of the checker accepted, and they conclude it now for the new checker. For the old checker, `checkModule_sound` would be false of a module that only the second way accepts, and so would the three.
  - `Joins.nil`, `Joins.cons` and the unfoldings of `SeparateChecks` and `ModuleChecked` only repeat the definitions.
- **Nothing is left out:** Lean follows each definition to those that it is built from. It finds 19 relations that are built from the evaluator, and the script fails unless it has copied each one and no copy uses the new evaluator. Three lists made by hand each missed some: `BidirDecl`, then the relations of the front end, then those of the language server. The reviewers found the last two groups with programs of this kind.
- **Controls:** with `.evaluated` in place of `.asWritten` in the first equation, Lean's kernel refuses it. Without the copy of `KernF2Norm`, the script's check reports that relation, and without the copy of `checkSurfaceValidatedModules` it reports `AcceptedSnapshotSound`.
- **What a refusal costs now:** a declaration that both ways refuse is checked twice. The `live` theorem of the [#493 entry](2026-12-27-nested-glue-tubes.md) still ends in `PATH_BOUNDARY_MISMATCH` (#517). `feijoa check --json --stats --root lib` on a copy of `examples/surface/LoopSpace.fj` that ends with it, one run each:

  | Loops | `f7a22b2` | With #544 |
  | --- | --- | --- |
  | 1 | 11,691,398 allocations | 22,497,642 allocations |
  | 2 | 1,399,003,782 allocations | 2,797,126,970 allocations |

- **Run time:** about 50 s for the script on a 4-core cloud worker, after the build.
- **Replay:** from the root of a checkout of `a2c4ff1`, the commit with the kernel part of #544. Later commits delete relations that the script needs ([ADR-30](../decisions/adr-30-one-evaluator.md)):

  ```bash
  bash scripts/bazel.sh build --remote_download_outputs=all //:FeijoaAudit
  python3 -I docs/experiments/statement-changes/old_statements.py f7a22b2 /tmp/old-statements "$(elan which lean)"
  ```

  The flag fetches every module's compiled file, which a build that uses the shared cache otherwise leaves out. The script reads `Feijoa/Audit.lean` as it is in the checkout, so a later change to the audited statements can need changes in the script too.
