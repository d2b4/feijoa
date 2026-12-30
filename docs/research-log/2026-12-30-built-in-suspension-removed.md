# 2026-12-30 — The Built-in Suspension Is Gone

- **Question:** [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md) defines suspensions from pushouts and drops the built-in type `Susp`. How much code goes, and is anything lost that the decision did not expect?
- **Answer:** `Feijoa/` loses about 7,250 lines, where the estimate was at least 3,000. The estimate counted only declarations named after the type. The cases for it inside shared definitions and proofs make up the rest. Nothing unexpected was lost: the three facts that the model proved about suspensions hold for the pushout.
- **Base:** commit `3aa786a`, after step 3 of [ADR-31](../decisions/adr-31-numbered-core-variables.md).

## What went

| Layer | What |
| --- | --- |
| Syntax and rules | `Ty.susp`; the terms `north`, `south`, `merid`, `suspRec` and `cSusp`; the abbreviation `coeSusp`; and their rules. `Feijoa/Syntax/Term.lean` and `Feijoa/Rules/Judgments.lean` only lose constructors, cases and helper definitions. No other rule changes |
| Kernel and extractor | The cases of the evaluator, the comparison and the checker, with the error `notSusp` |
| Model | `Kan/Susp.lean` and `Interp/Susp.lean`, the reduction steps, and the relation for the type |
| Surface language | The seven names above are ordinary identifiers now. `match` has no `north`, `south` and `merid` branches, and the code `NOT_SUSP` is gone |
| Object files | Format 5. The tags of the removed forms are not reused |

`Kan/Susp.lean` also held seven general lemmas about composing dimension substitutions. They are at the start of `Kan/Trunc.lean` now, which uses them.

## Pinned theorems

| Theorem | Now |
| --- | --- |
| `susp_empty_north_ne_south` | About `inlP tt` and `inrP tt` in `Pushout Unit Unit Empty (fun _ => tt) (fun _ => tt)`. It follows from `pushout_empty_inl_ne_inr` |
| `susp_s1_surf_ne_refl`, `susp_s1_surf_refl_path_empty` | The same statements in the text. The definitions under them, `s2Surf`, `s2SurfRefl` and `s2LoopTy`, are built from the pushout |
| `tsubstFastAt_suspRec`, `shiftDT_{susp,north,south,merid,suspRec,cSusp}` | Gone. They said that fast substitution and shifting agree with the slow versions on the removed forms |
| `suspRecFhcomReductFast_eq`, `comSuspReductFast_eq`, `coeSuspFhcomReductFast_eq` | Gone, for the same reason |

The proof that the sphere's surface is not constant counts signed crossings of the surface by triangles. It needed a new relation between terms and counts, for pushouts instead of suspensions, and the counting itself is unchanged. One case is new: for pushouts, a meridian's ends are `inlP` and `inrP` applied to a value of the map from `S¹` to `Unit`, which has to be evaluated first.

## Tests

Tests about the built-in type went with it. The same properties are tested on pushouts: functions on the points and the path, wrong boundaries, coercion, tampered core, `NOT_PUSHOUT`, and the refusal to extract a program with an open cubical term. Tests that used a suspension as an example of something else now use the pushout.

The two trial files that need the built-in type, [`SuspCoe.fj` and `SuspCoeNorth.fj`](../experiments/higher-inductive-types/run.sh), and [`SuspMeridian.fj`](../experiments/design-review/SuspMeridian.fj) say which version of Feijoa they need.
