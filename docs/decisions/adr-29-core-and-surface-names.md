# ADR-29: The two languages are called core and surface, and old names get no alias

- **Status:** Owner decision, 2026-12-26, for the two names: Dan chose "surface" and "core" because `V1` and `V2` suggest an older and a newer version of one language. That the old names get no alias, and that `V3` is dropped, are working decisions made in [issue #454](https://github.com/d2b4/feijoa/issues/454).
- **Decision:** What authors write is the *surface language*, and what the kernel checks is the *core language* ([terminology](../terminology.md#surface-language-and-core-language)). `V3` was never a language, so its parts are called the agent server and agent tooling. The renamed interfaces are:

| Before | Now |
| --- | --- |
| `feijoa check --emit-v1`, `--emit-v1-dir` | `--emit-core`, `--emit-core-dir` |
| `EMIT_V1_FAILED` | `EMIT_CORE_FAILED` |
| `V2_STMT_MISMATCH`, `V2_BODY_MISMATCH`, `V2_MODULE_HEADER_MISMATCH`, `V2_DECL_COUNT_MISMATCH`, `V2_MODULE_COUNT_MISMATCH` | the same codes with `SURFACE_` in place of `V2_` |
| `examples/v2/NatList.fj`, module `V2.NatList` | `examples/surface/NatList.fj`, module `Surface.NatList`, and likewise for the other examples there |

- **Rationale:** The [compatibility policy](../design/compatibility.md#1-versioning--scope) counts renaming a flag as a breaking change, which needs a decision record. Dan said on 2026-12-26 that language stability is not a concern while Feijoa has no outside users. An alias would keep the misleading name in use and add a second spelling to test.
- **Consequences:** A command that passes `--emit-v1` now fails with `USAGE_ERROR` and exit code `2`. Dated records keep the old names. In Lean, `V2` becomes `Surface` and `V1` becomes `Core`, as in `Feijoa/Frontend/Surface/` and `checkSurfaceFiles`. The core syntax tree's `SExpr`, `SDecl` and `SModule` become `CoreExpr`, `CoreDecl` and `CoreModule`. `SLvl`, `SDim`, `SCof` and `SDeclKind` keep their names, because both languages use them.
- **Revisit if:** Feijoa gains outside users before another such rename. Then an old flag should keep working for a while.
