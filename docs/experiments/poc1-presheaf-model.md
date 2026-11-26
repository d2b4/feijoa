# PoC 1 Report: Cartesian Cubical Presheaf Model in Lean 4

- **Date:** 2026-11-21
- **Artifact:** `Feijoa/Experiments/PresheafModel.lean` *(retired to git history after graduation)*
- **Replay:** retained in Git history. `Feijoa/Experiments/PresheafModel.lean` is in the tree at `50a425c` (the parent of the retirement commit `901d640`); build it there with `lake build FeijoaExperiments`.
- **Gated decisions:** [ADR-03](../decisions.md#adr-03-checking-architecture-standalone-verified-kernel-vs-lean-model-translation), [ADR-12](../decisions.md#adr-12-mathlib-dependency-policy)
- **Status:** Concluded (working preference confirmed, with a major representation refinement for [`docs/design/model.md`](../design/model.md))

## Findings and recommendation

1. **A Mathlib-free Lean 4 Cartesian cubical presheaf model is clean, fast, and constructive — *once `SemTy` coherence uses `HEq` instead of `Eq.rec` (`▸`)*.** The complete `F1`-style presheaf model (`CubeSub` with diagonals, `SemCtx`, `SemTy`, `SemTm`, `Empty`, `Bool`, `Nat`, `Σ`, Kripke `Π`, `Type`-valued `PathP`, diagonal path restriction, `funext`, a nontrivial interval path, and a miniature `F1` interpreter proving consistency and `add 2 3 = 5` by `rfl`) built in **3.5 s** (670 lines total, 587 non-blank/non-comment) with **zero `Classical.choice`** and **zero `sorry`**.
2. **Naive `Eq.rec` (`▸`) coherence in `SemTy` was a dead end.** Attempting to write `SemTy.res_id` and `SemTy.res_comp` using `Γ.res_id γ ▸ res CubeSub.id a = a` (as originally drafted in `docs/design/model.md`) caused severe dependent-elimination friction in `SemCtx.ext`, `SemTy.pi`, and `SemTy.pathP`, and clashed with Lean's own `Sigma.ext` (which expects `HEq`). Switching `SemTy.res_id` and `SemTy.res_comp` to `HEq` (`≍`) with two one-line helpers (`eqRec_heq`, `heq_eqRec`) collapsed `SemTy.pi` and `SemTy.pathP` to ~25 lines each.
3. **`@[reducible]` on presheaf combinators is essential in Lean 4.** Without `@[reducible]` on `SemTy.subst`, `SemTy.pi`, `SemTy.pathP`, `SemTy.const`, `interpClosedTy`, and `interpCtx`, Lean's elaborator refused to unfold `.fiber`/`.obj` during dot-projection and `OfNat` synthesis. With `@[reducible]`, `mini_adequacy_add` (`add 2 3 = 5`) reduced by `rfl`.
4. **Empirical confirmation of ADR-03's rationale:** Because `CubeSub.comp_id` holds propositionally (via `Dim.subst_id` + `funext`), `Γ.res CubeSub.id γ = γ` is propositional for general contexts `Γ`, so open `PathP` endpoint laws at `CubeSub.id` carry `HEq` / `Γ.res_id` transport (`SemTm.papp_zero`, `diagonal_path_restriction`). That transport is small and manageable inside a semantic consistency/adequacy model, but confirms that exposing raw presheaf terms as a user-facing conversion checker would leak transport noise.

**Working preference:** Keep ADR-03 (standalone verified syntactic kernel for `feijoa check`; presheaf model for consistency, adequacy, and extraction specification) and ADR-12 (stay Mathlib-free through `F1`–`F2`), and update [`docs/design/model.md`](../design/model.md) to adopt the `HEq`-coherence + `@[reducible]` encoding.

## Measurements

- **Toolchain:** Lean `4.36.0` (Mathlib-free, `Init` only).
- **Compile time (`lake env lean Feijoa/Experiments/PresheafModel.lean`):** `3.53 s` real (clean build, 0 warnings, 0 errors, 0 `sorry`).
- **Size breakdown (670 total / 587 non-blank non-comment lines):**
  - Cube category (`Dim`, `CubeSub`, diagonals): 79 total / 60 code
  - Core presheaf structures (`SemCtx`, `SemSub`, `SemTy`, `SemTm`): 116 total / 96 code
  - Type formers (`Empty`, `Bool`, `Nat`, `Σ`, `Π`, `PathP`): 165 total / 150 code
  - Path β/η, diagonal restriction, `funext`, nontrivial interval path: 142 total / 129 code
  - Miniature `F1` interpreter, consistency, and ground adequacy: 154 total / 140 code
- **Transport lines (`▸`, `HEq`, `eqRec_heq`, `heq_eqRec`):** 84 code lines (~14% of the file), concentrated in `SemTy.subst`, `SemTy.sigma`, `SemTy.pi`, and `SemTy.pathP`.
- **Verified `#print axioms` output:**
  - `diagonal_path_restriction`: `[propext, Quot.sound]`
  - `sem_funext_endpoints`: `[Quot.sound]`
  - `intervalLine_nontrivial`: `[propext]`
  - `mini_consistency`: `[Quot.sound]`
  - `mini_adequacy_add`: `[Quot.sound]`
  (Note: `Quot.sound` enters solely via `funext` for `CubeSub` function equality and Kripke `Π`.)

## Definitional vs. propositional accounting

| Law / operation | Observed status in PoC 1 | Notes |
| --- | --- | --- |
| `CubeSub.id_comp` | Definitional (`rfl`) | Plain function composition |
| `CubeSub.comp_id`, `CubeSub.comp_assoc` | Propositional (`Eq`) | Uses `Dim.subst_id`/`subst_comp` + `funext` |
| Constant ground types (`Empty`, `Bool`, `Nat`) `res_id`, `res_comp` | Definitional (`HEq.rfl`) | Constant presheaf; `res` is identity |
| Closed ground computation (`add 2 3 = 5`) | Definitional (`rfl`) | Once `@[reducible]` is placed on combinators |
| Open `PathP` endpoints (`papp_zero`, `papp_one`) | Propositional (`Eq` / `HEq`) | Stored as `Prop` fields on `PathVal` |
| Diagonal restriction of an open path (`diagonal_path_restriction`) | Propositional (`Eq` + `HEq`) | Endpoint transport over `Γ.res_id` |
| Nontrivial path distinction (`0 ≠ 1` on `intervalLine`) | Propositional (`Prop`, `[propext]`) | `PathVal.line` lives in `Type`, so Lean UIP does not collapse distinct paths |

## Open questions and alternatives to revisit later

- **Extending to `F2` Kan fibrations (`com`) and `F3` universes (`Glue`, `U l`):** PoC 1 intentionally omitted cofibrations and `com`. When `F2` adds fibrant families, `HEq`-based coherence may or may not scale cleanly through uniform composition naturality; a split category-with-families (CwF) encoding with strict substitution (`A[σ][τ] = A[σ ∘ τ]` on the nose via syntax-directed fibers or Yoneda lifting) remains a credible alternative if `F2` transport lines exceed ~25% of the model.
- **Mathlib re-evaluation at `F3`:** Staying Mathlib-free was an unambiguous win for `F1` (3.5 s builds, zero classical axioms). Re-evaluate adding Mathlib as an optional separate model library only if `F3` univalent universe construction needs Mathlib's category theory.
