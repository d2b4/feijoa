# 2026-12-29 — The Statements about the Checker before #544 Still Hold

- **Question:** #544 changes the evaluator, and some audited theorems are stated with relations that are built from it, such as `BidirSig` in `checkSig_complete`. Such a theorem says something else now, although its text is the same. Does each old statement, read with its old definitions, still hold?
- **Method:** [`old_statements.py`](../experiments/statement-changes/old_statements.py) copies the definitions of an earlier commit into the namespace `Feijoa.Old` and has Lean prove the old statements from the new ones:
  1. Each old function of the evaluator, conversion and the checker is the new one with `GlueCmp.asWritten`. Lean's kernel accepts `rfl` for each.
  2. Each derivation over an old relation gives one over the new relation, constructor by constructor.
  3. `checkDecl` accepts every declaration that the old one accepted, with the same fuel (`checkDecl_accepts`). So the check of a module gives the same result as before whenever that check accepted (`checkModDecls_accepts`), and every old `Joins`, `SeparateChecks` and `ModuleChecked` still holds (`joins`, `separateChecks`, `moduleChecked`).
- **Result:** all of it holds, for the 24 audited statements whose text changed and five more that mention a changed relation. The base is `f7a22b2`. After one line of axioms for each theorem, always `[propext, Quot.sound]`, the script prints:

  ```text
  24 statements changed, 29 proved; lean exited with 0
  ```

- **Control:** with `.evaluated` in place of `.asWritten` in the first equation, Lean's kernel refuses it.
- **Not proved in the old words:** the other audited statements about the front end's three relations. `SeparateChecks.sound` and `checkModule_sound` conclude such a relation, and conclude it now for the new checker. With the old checker inside, `checkModule_sound` would be false for a module that only the second way accepts. `Joins.nil`, `Joins.cons` and the unfoldings only repeat the definitions.
- **What the script does not find:** which statements mention a changed relation under unchanged text. They are listed by hand in it. The first list for #544 missed `BidirDecl`, and the second missed the three relations of the front end. The agent that judged the changed statements found those with a Lean program that follows the constants of each audited statement through their definitions.
- **What a refusal costs now:** a declaration that both ways refuse is checked twice. The `live` theorem of the [#493 entry](2026-12-27-nested-glue-tubes.md) still ends in `PATH_BOUNDARY_MISMATCH` (#517). `feijoa check --json --stats --root lib` on a copy of `examples/surface/LoopSpace.fj` that ends with it, one run each:

  | Loops | `f7a22b2` | With #544 |
  | --- | --- | --- |
  | 1 | 11,691,398 allocations | 22,497,642 allocations |
  | 2 | 1,399,003,782 allocations | 2,797,126,970 allocations |

- **Run time:** 45 s for the script on a 4-core cloud worker, after the build.
- **Replay:** from the root of a checkout with the change of #544:

  ```bash
  bash scripts/bazel.sh build --remote_download_outputs=all //:FeijoaAudit
  python3 -I docs/experiments/statement-changes/old_statements.py f7a22b2 /tmp/old-statements "$(elan which lean)"
  ```

  The flag fetches every module's compiled file, which a build that uses the shared cache otherwise leaves out. The script reads `Feijoa/Audit.lean` as it is in the checkout, so a later change to the audited statements needs changes in the script too.
