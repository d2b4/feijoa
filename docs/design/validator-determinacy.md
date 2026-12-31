# Validator Determinacy (design note, #154, #225)

**Status:** proposal, 2026-12-04, stopped on 2026-12-11 until honest input reaches a gap ([PLAN.md](../../PLAN.md)). It changes `SurfaceMatches` and `ValCtx` and adds pinned theorems. Making the matcher stricter would settle [open question 3 of the specification](specification.md#open-questions), so it needs a [design proposal](../statement-review-guidelines.md#design-decisions). An agent can look for honest input that reaches a gap, and begin the proposal with that evidence. The rules it names (`SurfaceMatches`, `ValCtx`) are those for core with names. [ADR-31](../decisions/adr-31-numbered-core-variables.md) replaced them on 2026-12-30 with `Numbered.Matches`, which leaves the same choices free. Each claim below is a working hypothesis with the check that would confirm or overturn it.

## The gap

`Validate.lean` relates an author's surface declaration to the core declaration the kernel checks (`SurfaceMatches`, `SurfaceModsMatch`). The relation's pinned theorems say what it preserves: the seven clauses of `checkSurfaceCharModules_sound` and what each name means (for `Numbered.Matches`, the [theorems about names](elaborator.md#binder-hygiene-defects-d4d5); before 2026-12-30, `surfaceMatches_preserves_binding`). No theorem says how much of the core side the source determines, and the answer is wrong in at least one place:
- **#154.** `SurfaceMatches.proj` lets the core side pick any structure whose field has the right name and arity. Two structures with the same field types in the same order have convertible carriers, so the kernel accepts `Pair2_val` where the source means `Pair1_val`.
- **#225.** At an implicit argument, any kernel-accepted term matches. When the types do not determine the argument, a forged cache hint chose it, and a source that batch rejects checked.

Forged cache objects reached both gaps, and a third: a projection steered by an imported module's forged types. The command-line route is closed (ADR-16, 2026-12-04): no command reads hints, and the disk cache was removed on 2026-12-27. Both issues stay open, because the relation is unchanged and an elaborator bug could use the same freedom. That is why this work matters: forged files are out of scope ([ADR-23](../decisions.md#adr-23-local-files-are-trusted-security-is-a-non-goal)), but the validator is the check on the elaborator.

## What `SurfaceMatches` leaves free today

This covers `SurfaceMatches` and its helper relations (`SurfaceArgsMatch`, `SurfaceOptMatch`, `SurfaceMotiveMatch`, `ProjStepMatches`), from the constructors in `Validate.lean`.

| Group | Free on the core side | Settled by the kernel? |
| --- | --- | --- |
| Wrappers | `el`, `lift`, `ann` and the annotation type (`elWrap`, `liftWrap`, `annWrap`) | They carry no computation; typing decides whether they fit |
| Type or code | Each `*Code` rule, `unOpUnwrap` (list, susp, trunc) and `binOpUnwrap` (sum) may give the code of a type instead of the type | Typing decides which fits |
| Names | Binder names for `arrow`, `prod`, `path`, `eqPath` and their codes; `lamWild`'s fresh name; the motive binder under `SurfaceMotiveMatch.none`; the induction-hypothesis name in `matchNat`/`matchList`; `∀`-binders inside cofibrations (`scofAlphaEq`) | Names are bound, so they change nothing up to renaming |
| Levels | Any level list of the right length where the source gives none (`lvlsMatch _ _ none`); the levels in code leaves (`leafMatches`); a projection's structure levels and parameters (`ProjStepMatches`) | Typing, where it determines them |
| Omitted terms | A binder domain, `let` type or motive the author omitted (`SurfaceOptMatch none`, `SurfaceMotiveMatch none`); the `eqPath` carrier; `glueP`'s omitted `f?`/`g?`; `letBetaAnn`'s `B'` | Up to conversion, where typing determines them |
| Implicit arguments and `_` | `SurfaceArgsMatch.skipImp`; `wildcard`; the arguments inserted after an annotated term, as many as its source type's leading implicit binders (`annImplicits`, #236); how many trailing implicits appear (`dropTrailingModes`); whether a bare global gets its implicits (`varSame`, `varQual`, `qvarSame`) | Only where typing determines them. #225 is a case where it does not. **At a global that does not head a full application: no** (#235): types carry no binder modes, so an explicit argument applied through a `let`, an annotation or the global's own type can fill the implicit slot |
| Rule choice | A `let` by `letBeta`, `letBetaAnn` or `letZeta`; `varSame` or `varQual` for a uniquely imported name; `noImpApp` or `globalApp` for a global with no implicit parameter | The same program in each case |
| **A projection's structure** | `proj` resolves the field in any structure (`sMod`, `sName`) | **No** (#154) |

### Probed (2026-12-06)

The entries below were probed with hand-written core through `checkSurfaceModMatches` and the kernel; the other rows are argued from the rules.
- **The self-call (#230), fixed 2026-12-06.** Inside `def f`, a recursive `f k` elaborated to an import's `f` when one was visible, and the validator accepted it, so honest input checked a theorem false for the definition as written. Neither `lib/` nor `examples/` has a declaration that shares a name with a direct import's. Now the declaration's own unqualified name, unless a local binder shadows it, never matches a global: `nameMatchable` requires `isOwnDeclName` to be false, from `ValCtx.declName`. The self-call is therefore only `recSelfCall`, and the row above no longer lists it.
- **`noImpApp` (#231), narrowed 2026-12-06.** For `def h : Bool -> Bool := constN true`, with `constN {b : Bool} (c : Bool)`, batch rejects the source. Core that put `true` in the implicit slot passed the validator and the kernel; the elaborator does not produce it. Now `noImpApp` requires `implicitGlobalHead` to be false, so an application headed by an unshadowed global with an implicit parameter, other than the declaration's own name, matches only by binder mode (`globalApp`, `globalAppQual`, `qualGlobalApp`).
- **Implicits at a global that does not head a full application (#235).** The review of the #231 fix found the same reading through a bare global (`def h : Bool -> Bool -> Bool := constN`), a `let` (`let c := constN in c true`), an annotation, and a partly applied global (`let c := k true in c false`, with `k (x : Bool) {b : Bool} (y : Bool)`). Batch rejects each source, and the validator and the kernel accept each core term. The elaborator emits such a reading itself: `def h : Bool -> Bool -> Bool := k true` elaborates to `k true`, so `b` is `h`'s first argument. A validator rule alone would reject that honest output. Since no honest input reaches the reading, it is listed as a free position decided by typing (#235's option 3, 2026-12-11).
- **Projections (#154).** Every projection in the honest core of `lib/` (3,034) and `examples/surface/Algebra.fj` (132) was tried against every other structure visible in that module that offers a field of the same name with the same parameter count. There were no candidates. Among the 45 structures, no visible pair has the same carrier up to binder names. Both measurements find the #154 pair in a control module. So no projection in the current corpus can be swapped; the gap concerns code that declares two structures with the same layout.

Most rows are what the surface language means: the author leaves the choice to the elaborator, and the kernel's typing settles most of it. The last row is a gap, because the source names the receiver and the receiver's type names the structure.

Outside `SurfaceMatches`, at the declaration level (`SurfaceModsMatch`):
- `theorem` and `opaque` bodies are not matched at all, by design: only the statement is the author's claim, and the kernel checks the proof.
- `SurfaceSuffixPiMatch.cons` and `SurfaceSuffixLamMatch.cons` leave a binder domain free.
- The root-level `match` forms (`nilNatRec`) differ from the nested ones in how the scrutinee appears in branches.

## Formulation

The working hypothesis is a characterization of `SurfaceMatches` as the image of a lowering function, with every choice made explicit:
- `Choices` is a tree of the choices in the table, consumed in derivation order rather than keyed by source position. A `let` expanded at two uses (`letZeta`, `letVarZeta`) can then fill its `_` differently at each.
- `lowerWith (c : Choices) (ctx : ValCtx) (e : SurfaceExpr) : Option CoreExpr` builds the core term from the source, taking every free choice from `c` and nothing else. It does no type inference. It lowers `let` right-hand sides held in `ctx.letEnv`, so its termination measure is the source's size plus the sizes of those right-hand sides.

```lean
theorem surfaceMatches_lowered {ctx e v1} (h : SurfaceMatches ctx e v1) :
    ∃ c, lowerWith c ctx e = some v1
```

There is no erasure in the conclusion. The theorem's content is what `Choices` cannot express: a global constant at a position the source names, or the structure of a projection. Two accepted terms for one source then differ only in what the table lists.

The projection row cannot be proved for the current rule, because `ValCtx` holds only names (`tctx : List Name`), and `lowerWith` has no structure to project from. That failure is intended: it is #154.

## Plan

1. **Probe the rows the review marked unchecked, and measure the projection row (done, 2026-12-06).** The results are above. They replace the earlier step 1, a lowering function checked on honest declarations: `choicesOf` would have been the checker returning its derivation and `lowerWith` would have replayed it, so honest input could not have shown the statement wrong.
2. **Fix the two gaps the probes found.**
   - #230 (done, 2026-12-06): the elaborator treats the declaration's own name as a self-call, and the validator rejects the import reading.
   - #231 (done for the direct spine, 2026-12-06): `noImpApp` excludes a global head with an implicit parameter. The reading through a bare or aliased global remains (#235).

   #230 strengthened `nameMatchable` and #231 added a premise to `noImpApp`. Both kept the theorem on binders of that time and the checker's soundness proof, and each added negative tests and theorems about the relation (`FeijoaTests/Surface.lean` §62, §63).
3. **Nominal projections (#154's option 1), deferred.** `ValCtx` would record each binder's surface type, and `SurfaceMatches.proj` would require the receiver's structure. Measured exposure in the corpus is zero (above). It is worth its cost, several batches, when the library or a user has two visible structures with the same layout. A cheaper syntactic rule is not sound: a parameterized structure can match another's layout at one instantiation.
4. **The characterization theorem (formulation above), on request.** Its content would be that the table is complete, which the review of this note audited rule by rule. It is built if the sponsor wants that pinned.
5. **Hints, separately.** Since ADR-23 cached objects are trusted files, so reading them as hints again is a speed question (ADR-16, 2026-12-04 entry), not one for this note.

## Decisions

- **Step 2.** Done (2026-12-06), as bug fixes in the style of #16 and #38: #230 through `nameMatchable`, #231 through a premise on `noImpApp`.
- **Stopped (2026-12-11).** No honest input reaches what remains, so this work stops until some does ([PLAN.md](../../PLAN.md#immediate-next-step) item 7):
  - #235 is listed as a free position decided by typing, its option 3;
  - steps 3 and 4 wait for the same signal.
- **Needs a design proposal of its own:** binder modes in types, #235's option 1, because it changes a foundational type former.

## What would change the plan

- **Two visible structures with the same layout appear in the library or in user code.** Then the projection row has exposure, and step 3 comes next.
- **A step-2 premise rejects an honest declaration.** Then the elaborator emits that reading on purpose, and the rule needs the case named rather than closed.
- **The sponsor wants the table's completeness proved.** Then step 4 is built. Its cheaper alternative is a provenance theorem: every global constant at a position the source names resolves from that name.
