# Validator Determinacy (design note, #154, #225)

**Status:** proposal, 2026-12-04. It changes `V2Matches` and adds pinned theorems, so it goes to the owner before it lands ([organization.md](../organization.md#how-preferences-and-decisions-evolve)). Each claim below is a working hypothesis with the check that would confirm or overturn it.

## The gap

`Validate.lean` relates an author's `V2` declaration to the `V1` declaration the kernel checks (`V2Matches`, `V2ModsMatch`). The relation's pinned theorems say what it preserves: the seven clauses of `checkV2CharModules_sound` and binding structure (`v2Matches_preserves_binding`). None of them says how much of the `V1` side the source determines.

That question has an answer, and the answer was wrong in one place:
- **#154.** `V2Matches.proj` lets the `V1` side pick any structure whose field has the right name and arity. Two structures with the same field types in the same order have convertible carriers, so the kernel cannot tell `Pair1_val` from `Pair2_val`.
- **#225.** A forged cache hint used the freedom at an implicit argument to make a source check that batch rejects.

Both are closed at the command line (ADR-16, 2026-12-04). The verified `--cache-dir` check reads no hints, and `--trust-cache` reads cached objects only for the modules it trusts. The relation itself is unchanged, so an elaborator bug could still use the same freedom.

## The property to state

**A `V2` source determines its `V1` translation, up to an explicit list of free positions.**

Today the rules leave the `V1` side free at these positions:

| Free position | Rule | Pinned by the kernel? |
| --- | --- | --- |
| The `el`, `lift` and `ann` wrappers; the annotation type of `ann` | `elWrap`, `liftWrap`, `annWrap` | They carry no computation; typing decides whether they fit |
| A binder's domain type, a `let` type or a motive the author omitted | `lam`/`lamWild` and `letBeta*` through `V2OptMatch none`; eliminators through `V2MotiveMatch none` | Up to conversion, where typing determines them |
| An implicit argument | `V2ArgsMatch.skipImp` | Only where typing determines it; #225 is a case where it does not |
| A wildcard `_` | `wildcard` | As for implicit arguments |
| **The structure of a projection** | `proj` | **No** (#154) |

The first four are what the surface language means. The author leaves them to the elaborator, and the kernel's typing decides most of them. The last one is a gap: the source names the receiver, and the receiver's type names the structure.

## Formulation

The working hypothesis is a characterization theorem over a lowering function with an oracle:
- `Oracle` supplies a term for each free position, by position.
- `lowerWith (o : Oracle) (ctx : ValCtx) (e : V2Expr) : Option SExpr` builds the `V1` term from the source, taking free positions from `o`. It does no type inference.
- `strip : SExpr → SExpr` removes `el`, `lift` and `ann` wrappers.

```lean
theorem v2Matches_determined {ctx e v1} (h : V2Matches ctx e v1) :
    ∃ o v1', lowerWith o ctx e = some v1' ∧ strip v1 = strip v1'
```

Every `V1` term the validator accepts is then one that the source builds, with only the free positions chosen. Two accepted terms for one source differ only through the oracle. Nothing else needs to be compared.

The projection case cannot be proved for the current rule, because `lowerWith` has no structure to project from. That failure is intended: it is #154.

## Plan

1. **Statement with teeth (one batch).**
   - Define `Oracle`, `lowerWith` and `strip`, and state the theorem without proving it.
   - `#guard`s show that the honest `steal` of #154 is in the image and the forged one is not, so the statement rules out the forgery.
   - Check: the forged module still passes `checkV2ModMatches`, which shows the gap is in the relation and not in the statement.
2. **Proof for every rule but `proj` (several batches).**
   - Prove the theorem by induction on `V2Matches`, with `proj` as a stated exception.
   - The existing binding proof (`Binding/`, about 5,700 lines across three files) has the same case structure. That is the estimate of the size.
   - Check: the theorem, pinned within `[propext, Quot.sound]`.
3. **Nominal projections (several batches).** This is #154's option 1.
   - `ValCtx` records the `V2` type of each binder, from annotations and from the expected type.
   - `V2Matches.proj` requires the receiver's structure.
   - The elaborator records what it already infers.
   - Check:
     - the projection case of the theorem;
     - #154's faithfulness lemma;
     - `lib/`, `examples/` and the alpha-invariance corpus still pass, including all 1,335 projections;
     - the §52c.11 guard flips.
4. **Hints, separately.** With the theorem in place, a hinted module whose free positions are all pinned by typing could again take its `V1` from the cache. That is a separate decision, with its own measurement.

## What would change the plan

- **`lowerWith` needs type information beyond projections.** Then the statement should be relative to a typing oracle, and the projection case is no longer special.
- **Steps 2 and 3 cost more than the binding proof.** Two cheaper alternatives:
  - prove only provenance: every global constant at a non-free position resolves from a name in the source;
  - require annotations on projection receivers, #154's option 2, which changes the language.
