# 2026-12-29 — Do the Design Documents Match the Code, and What Could Be Simpler?

- **Question:** The owner asked for a review of the design documents against the code, and then for an opinion on the design: is it right, and what could be simplified or deleted? The conclusions are in [How Feijoa works](../design/how-it-works.md). This entry has the checks and trials behind them.
- **Base:** `12fd15f`, on a 4-core cloud worker.
- **Documents against code:** each living specification was read against the code it describes. These parts were checked by a script or by running the program:
  - The diagram of module dependencies in `docs/organization.md` has the same edges as the `import` lines.
  - The surface grammar names every word that the lexer and the parser know.
  - The JSON that `check`, `extract` and `resolve` print has the fields that the compatibility policy lists.
  - The core grammar was out of date. The new one in [language.md](../design/language.md) parses all 16 modules that `--emit-core-dir` wrote for 12 example files. Eight words of the grammar did not occur in them: `Glue`, `axiom`, `cList`, `coeId`, `forall`, `glue`, `lift` and `opaque`. Those were only compared with the printer by eye.
- **What was wrong:** names of definitions that no longer exist (`CheckedSig`, `CoreVal`, `MetaStore`, `SurfaceExprMatches`, `canActivateRec`), a `cache` stage in diagnostics, no injectivity rules for quotients and pushouts in the rule sheet, `ring` and `linarith` missing from the table of tactics, a core grammar from before quotients, and a list of deletions that two later decisions had overtaken. The large gap was the elaborator: about 10,000 running lines with no account of which file does what. [Elaborator §2.1](../design/elaborator.md#21-map-of-the-code) is new.
- **Sizes:** `measure.py` reads the dependencies that `Dump.lean` writes. Among its results: 29,540 lines run, 2,107 lines are reached by neither the program nor a pinned theorem, and 7,745 lines serve only the theorems that names keep their binders.
- **Names:** [`Capture.fj`](../experiments/design-review/Capture.fj) is a correct theorem that Feijoa refuses with `NAME_CAPTURE`. With the inner variable renamed it is accepted.
- **Suspensions from pushouts:**

  | File | Claim | Result |
  | --- | --- | --- |
  | [`SuspDef.fj`](../experiments/design-review/SuspDef.fj) | The recursor computes on both points and on the meridian by reflexivity | accepted |
  | [`PushoutPoint.fj`](../experiments/design-review/PushoutPoint.fj) | Coercion computes on a point by reflexivity | accepted |
  | [`PushoutMeridian.fj`](../experiments/design-review/PushoutMeridian.fj) | Coercion computes on the meridian by reflexivity | refused, `PATH_BOUNDARY_MISMATCH` |
  | [`PushoutMeridianPath.fj`](../experiments/design-review/PushoutMeridianPath.fj) | The same equation, proved by a path | accepted |
  | [`SuspMeridian.fj`](../experiments/design-review/SuspMeridian.fj) | The refused claim, for the primitive suspension | accepted |

- **Not tried:** core with numbers instead of names, any deletion, and rewriting the suspension examples over pushouts.
- **Replay:** after `bash scripts/bazel.sh build //:Feijoa //:feijoa`, from the root of the repository:

  ```sh
  LEAN_PATH=$PWD/.bazel/bin lean docs/experiments/design-review/Dump.lean   # writes deps.tsv here
  python3 docs/experiments/design-review/measure.py deps.tsv
  .bazel/bin/bin/feijoa check --root lib docs/experiments/design-review/SuspDef.fj   # and the other files
  ```
