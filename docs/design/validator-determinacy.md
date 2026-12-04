# Validator Determinacy (design note, #154, #225)

**Status:** proposal, 2026-12-04. It changes `V2Matches` and `ValCtx` and adds pinned theorems, so it goes to the owner before it lands ([organization.md](../organization.md#how-preferences-and-decisions-evolve)). Each claim below is a working hypothesis with the check that would confirm or overturn it.

## The gap

`Validate.lean` relates an author's `V2` declaration to the `V1` declaration the kernel checks (`V2Matches`, `V2ModsMatch`). The relation's pinned theorems say what it preserves: the seven clauses of `checkV2CharModules_sound` and binding structure (`v2Matches_preserves_binding`). No theorem says how much of the `V1` side the source determines, and the answer is wrong in at least one place:
- **#154.** `V2Matches.proj` lets the `V1` side pick any structure whose field has the right name and arity. Two structures with the same field types in the same order have convertible carriers, so the kernel accepts `Pair2_val` where the source means `Pair1_val`.
- **#225.** At an implicit argument, any kernel-accepted term matches. When the types do not determine the argument, a forged cache hint chose it, and a source that batch rejects checked.

Forged cache objects reached both gaps, and a third: a projection steered by an imported module's forged types. The command-line route is closed (ADR-16, 2026-12-04): the verified `--cache-dir` check reads no hints, and `--trust-cache` reads cached objects only for the modules it trusts. Both issues stay open, because the relation is unchanged and an elaborator bug could use the same freedom. That is why this work matters: forged files are out of scope ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)), but the validator is the check on the elaborator.

## What `V2Matches` leaves free today

This covers `V2Matches` and its helper relations (`V2ArgsMatch`, `V2OptMatch`, `V2MotiveMatch`, `ProjStepMatches`), from the constructors in `Validate.lean`.

| Group | Free on the `V1` side | Settled by the kernel? |
| --- | --- | --- |
| Wrappers | `el`, `lift`, `ann` and the annotation type (`elWrap`, `liftWrap`, `annWrap`) | They carry no computation; typing decides whether they fit |
| Type or code | Each `*Code` rule, `unOpUnwrap` (list, susp, trunc) and `binOpUnwrap` (sum) may give the code of a type instead of the type | Typing decides which fits |
| Names | Binder names for `arrow`, `prod`, `path`, `eqPath` and their codes; `lamWild`'s fresh name; the motive binder under `V2MotiveMatch.none`; the induction-hypothesis name in `matchNat`/`matchList`; `∀`-binders inside cofibrations (`scofAlphaEq`) | Names are bound, so they change nothing up to renaming |
| Levels | Any level list of the right length where the source gives none (`lvlsMatch _ _ none`); the levels in code leaves (`leafMatches`); a projection's structure levels and parameters (`ProjStepMatches`) | Typing, where it determines them |
| Omitted terms | A binder domain, `let` type or motive the author omitted (`V2OptMatch none`, `V2MotiveMatch none`); the `eqPath` carrier; `glueP`'s omitted `f?`/`g?`; `letBetaAnn`'s `B'` | Up to conversion, where typing determines them |
| Implicit arguments and `_` | `V2ArgsMatch.skipImp`; `wildcard`; how many trailing implicits appear (`dropTrailingModes`) | Only where typing determines them (#225 is a case where it does not) |
| Rule choice | A `let` by `letBeta`, `letBetaAnn` or `letZeta`; `varSame` or `varQual` for a uniquely imported name; `noImpApp` or `globalApp` on implicit insertion; possibly `recSelfCall` or `globalAppQual` when an import exports the name being defined (not checked end to end) | Each choice yields a term the author's source allows; whether all of them mean the same is part of what a proof would establish |
| **A projection's structure** | `proj` resolves the field in any structure (`sMod`, `sName`) | **No** (#154) |

Most rows are what the surface language means: the author leaves the choice to the elaborator, and the kernel's typing settles most of it. The last row is a gap, because the source names the receiver and the receiver's type names the structure.

Outside `V2Matches`, at the declaration level (`V2ModsMatch`):
- `theorem` and `opaque` bodies are not matched at all, by design: only the statement is the author's claim, and the kernel checks the proof.
- `V2SuffixPiMatch.cons` and `V2SuffixLamMatch.cons` leave a binder domain free.
- The root-level `match` forms (`nilNatRec`) differ from the nested ones in how the scrutinee appears in branches.

## Formulation

The working hypothesis is a characterization of `V2Matches` as the image of a lowering function, with every choice made explicit:
- `Choices` is a tree of the choices in the table, consumed in derivation order rather than keyed by source position. A `let` expanded at two uses (`letZeta`, `letVarZeta`) can then fill its `_` differently at each.
- `lowerWith (c : Choices) (ctx : ValCtx) (e : V2Expr) : Option SExpr` builds the `V1` term from the source, taking every free choice from `c` and nothing else. It does no type inference. It lowers `let` right-hand sides held in `ctx.letEnv`, so its termination measure is the source's size plus the sizes of those right-hand sides.

```lean
theorem v2Matches_lowered {ctx e v1} (h : V2Matches ctx e v1) :
    ∃ c, lowerWith c ctx e = some v1
```

There is no erasure in the conclusion. The theorem's content is what `Choices` cannot express: a global constant at a position the source names, or the structure of a projection. Two accepted terms for one source then differ only in what the table lists.

The projection row cannot be proved for the current rule, because `ValCtx` holds only names (`tctx : List Name`), and `lowerWith` has no structure to project from. That failure is intended: it is #154.

## Plan

1. **Definitions, and a check on real data (one batch).**
   - Define `Choices`, `lowerWith`, and an executable `choicesOf ctx e v1`, which reads the choices off a `V1` term.
   - Add the check `lowersBack ctx e v1 := lowerWith (choicesOf ctx e v1) ctx e == some v1`. Run it over every declaration in `lib/` and `examples/` without a projection, including projections in `let` right-hand sides.
   - Check: every honest pair passes. A failure is a missing row in the table or a bug in `lowerWith`, found before any proof.
2. **Proof without projections (several batches).**
   - Prove `v2Matches_lowered` by induction on `V2Matches`, for derivations with no `proj` in the source or in `ctx.letEnv`.
   - The binding proof (`Binding.lean`, `Binding/Defs.lean` and `Binding/Congr.lean`, 5,669 lines) has the same case structure. That is the estimate of the size.
   - Check: the theorem is pinned within `[propext, Quot.sound]`.
3. **Nominal projections (several batches).** This is #154's option 1.
   - `ValCtx` records the `V2` type of each binder, from annotations and from the expected type.
   - `V2Matches.proj` requires the receiver's structure, and `lowerWith` takes it from the context.
   - Check:
     - the projection case of the theorem;
     - `lowersBack` rejects the forged `steal`, `steal2` and `lie` of #154, whose structure disagrees with the receiver's;
     - `lib/`, `examples/` and the generated alpha-invariance corpus still pass, with every projection (1,335 in `lib/` and `examples/` at `6af1c64`);
     - the §52c.11 guard flips.
4. **Hints, separately.** With the theorem, a module whose choices are all settled by typing could again take its `V1` from the cache. This needs the declaration-level gaps above handled too, and is a separate decision with its own measurement.

## Decisions asked of the owner

- **Changing the relation.** Change `V2Matches` and `ValCtx` (step 3) and pin `v2Matches_lowered` (steps 2 and 3).
- **Choosing option 1.** Take #154's option 1, nominal projections, over the cheaper alternatives below.

## What would change the plan

- **Step 1 fails on honest declarations in ways the table cannot absorb.** Then `lowerWith` needs type information beyond projections, and the statement should be relative to a typing oracle.
- **Steps 2 and 3 cost much more than the binding proof.** Two cheaper alternatives:
  - prove only provenance: every global constant at a position the source names resolves from that name;
  - require annotations on projection receivers, #154's option 2, which changes the language.
