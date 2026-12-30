# Restricted instance arguments (ADR-19 step 2)

Design note (2026-12-19, issue #350) for the trial that [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) and the [stage-3 review](../experiments/stage-3-review.md) name as the last prerequisite before widening `lib/` into the Dedekind reals. It specifies the restricted form, the change to `Validate.lean` that form needs and the theorem that change must carry. It also reports a spike that rewrote three `lib/Hierarchy` modules in that form. The spike changes nothing in the validator, the kernel or `lib/`.

- **Measurements and replay:** [research log, 2026-12-19](../research-log/2026-12-19-adr19-instance-args-trial.md). The spike was `Feijoa/Experiments/InstanceArgs/`: `instargs.py` and the rewritten `src/Hierarchy/{Ring,OrderedRing,OrderedField}.fj`. Stage 3 deleted it: its three modules are in [`tests/instance-args/Hierarchy/`](../../tests/instance-args/Hierarchy/) unchanged, and the real elaborator replaces `instargs.py`. It remains in the tree at the commit that closes #350.
- **Status (2026-12-19, #383):** stage 1 is built: rules 1, 2 and 5 to 8 for tier 1, the validator's first two `SurfaceInstFill` cases and `checkSurfaceInstFill_sound`. `tests/instance-args/check.py` checks `Ring`, `OrderedRing` and `OrderedField` ported to instance binders through the real elaborator, with `ApartRing` and `Field` passing instances to them as `{{e}}`; every emitted core statement is unchanged. Methods (rule 3) and declared instances (rule 4) are stages 2 (#384) and 3 (#385).
- **Status (2026-12-19, #384):** stage 2 is built: rule 3 and the validator's method case `SurfaceMatches.methodApp`, checked by `checkSurfaceMethodApp` and covered by `checkSurfaceMatches_sound` with no statement changed. The spike's `OrderedRing` and `OrderedField` check through the real elaborator unchanged, and `Ring` with the spike's methods; what `Ring` keeps from stage 1 is stage 3 (`instance def`, tier 2 and 3) or a call to a `lib/` lemma whose class binder is still explicit. A field name that several visible structures declare names no method: the elaborator reports `METHOD_AMBIGUOUS`, and `e.f` is the form.
- **Status (2026-12-20, #385):** stage 3 is built: rule 4 (`instance def`, `SurfaceDecl.isInstance`, `SurfaceMetaEntry.isInstance`), tiers 2 and 3 of rule 5 in the elaborator's search, and the validator's third `SurfaceInstFill` case `inst`, covered by `checkSurfaceInstFill_sound` with no statement changed. The spike's `Ring`, `OrderedRing` and `OrderedField` check through the real elaborator unchanged, over `Monoid` and `Group` ported to instance binders, with every emitted core statement unchanged ([research log, 2026-12-20](../research-log/2026-12-20-adr19-declared-instances.md)).
- **Status (2026-12-30, [ADR-31](../decisions/adr-31-numbered-core-variables.md)):** core has numbered variables, and the rules in `Validate/Numbered.lean` replaced those that this note names. The rule for a slot is `Numbered.instOk` (here `SurfaceInstFill`), the rule for arguments is `Numbered.args` (here `SurfaceArgsMatch`), and the rule for methods is in `Numbered.call` (here `SurfaceMatches.methodApp`).

## Recommendation

**Build it.** The order is: binders and slots, then methods, then declared instances. The validator rule needed the owner's approval, as ADR-19 point 3 and [organization.md](../organization.md#how-preferences-and-decisions-evolve) require. The owner gave it on 2026-12-19 (#351), and [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) records the decision.

- **It removes the hierarchy paths in lemma proofs.** In the three modules, outside the `ishprop_*` proofs and two constructor arguments, hand-written paths fall from 59 to 5. In `OrderedField` they fall from 23 to 0. Code lines go from 620 to 575, which is 1.42 to 1.32 per Rocq line.
- **It needs no kernel change.** The spike's output is today's `.fj`. Every statement in its emitted core is identical to the original's. All of `lib/` checks over the resolved modules, with no assumptions. Check time is unchanged.
- **The trusted change is one binder mode in the validator.** That change is a new case of `SurfaceArgsMatch` with a proved Boolean check, described [below](#the-trusted-change).

The owner set two results that would stop this: a slot check that needs a kernel change, or a hierarchy-path share that barely moves (#350). The spike found neither.

## The restricted form

This is the form ADR-19 point 2 describes, with what the spike showed it needs.

1. **Instance binders.** A binder `[R : IsRing.{u} plus mult z o neg]` in a declaration or a section `variable` line. In core it is an ordinary `Pi` binder. At a call site its argument is not written; the elaborator fills it. A caller can pass it explicitly as `f {{e}}`, or with `@f` and every argument.
2. **Classes.** A class is a `structure`. Its fields whose type is a class, and its `extends` parents, are its parent projections.
3. **Methods.** Each field `f` of a class `S` can be used as a function `f` whose structure argument is an instance slot. The spike writes `monoid_unit_l z`, which it resolves to `IsMonoid_monoid_unit_l R.ring_plus_group.toIsGroup.toIsMonoid z`. The names must be unique across classes; the 65 field names of the 24 `lib/Hierarchy` classes are. The spike used methods only where the original crossed a parent (`R.ring_plus_group.monoid_unit_l`) and kept one-hop projections such as `R.ring_distr_l`.
4. **Declared instances.** `instance def name [P1 : C1 …] … : C …` declares a candidate whose premises are instance binders. A coercion such as `iscommutativemonoid_isabgroup` is a declared instance with one premise.
5. **Candidates, in tiers.** Tier 1 is the hypotheses in scope and their parent projections. Tier 2 is the declared instances without premises. Tier 3 is the declared instances with premises, applied to tier-1 candidates (one level). The search takes the first tier that has a matching candidate. Within that tier exactly one candidate may match. There are no priorities and no user notation.
6. **Matching is unification up to conversion,** after the rest of the declaration is elaborated. A slot's goal is known only once unification has run. In the spike, 2 goals arrived with an unreduced index (`IsMonoid plus (of_nat plus z o 0)` where the candidate has `z`). Those matched only up to conversion, so a syntactic matcher is not enough. Instances are resolved in rounds: filling one slot can solve another slot's metavariables. Two rounds sufficed. A slot that unification fixes to a hypothesis or a declared instance before the search reaches it has its type unified with that fill's type, since unifying the terms that mention the slot compares a projection's structure argument and not the class parameters (issues #398 and #404). The search takes only a candidate of the slot's class by name, since two classes of one field layout are convertible (issue #407, `instOfClass` in `Feijoa/Frontend/Surface/Elab.lean`). Neither a slot that unification fixes nor the validator is held to that.
7. **Recursive self-calls.** In a structurally recursive declaration, an instance slot of a self-call is the declaration's own instance parameter, not a search result. The `match` compilation requires fixed parameters to be passed unchanged (`recSelfCall`), and a hole there made the goal pass give up.
8. **Overlap among equal types (proposed; the spike measured both ways).** `IsOrderedField` reaches `IsRing` twice: through `ordered_field_decfield` and through `ordered_field_strict_ordered_ring`. Two slots in `inv_pos` therefore had two candidates of the same type. Under "exactly one" they need `{{…}}`. The working proposal allows the overlap when every matching candidate has the same type and the class is declared a proposition (it has an `ishprop_*` proof): the search then takes the shortest path. Any two fills are then equal up to a path. The validator does not depend on this choice, because it checks membership, not uniqueness (below). *As built (#383, a working reading):* the search takes a shortest matching candidate, the first in context order on a tie, unless two hypotheses themselves match, which stays ambiguous as the `ishprop_*` proofs with `p q` below require. The lib modules' idiom `(fun (OR : IsOrderedRing …) => …) SOR.strict_ordered_ring_ordered_ring` needs this: `OR` and the projection of `SOR` have one type, and `inv_pos` ties two projections of different hypotheses at one depth. Under the two stricter readings tried first (rule 8 only within one hypothesis; a tie only within one hypothesis), `of_nat_pos` and then `inv_pos` in `OrderedField` stopped with `INSTANCE_AMBIGUOUS`.
9. **Operators (not trialled; deferred on 2026-12-28, [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)).** One fixed table maps tokens to operation slots, for example `x + y` to `?p x y` with `?p : Plus A` filled by the same search. The spike did not trial it. `*`, `<`, `-` and `/` already mean `Σ`, `<i>`, `--`/`->` and `/\` in the surface lexer, so the table needs new tokens or type-directed parsing. The operator share M12.2 measured (92.9% of statements in `OrderedField`) is still the evidence for it.

What the search cannot do, from the spike:

- **A field whose type does not mention the class's indices.** `sg_set : isSet A` is a field of `IsSemiGroup op`. In a ring, the additive and multiplicative semigroups both supply it, and nothing in `isSet A` says which. Three uses in `Ring` keep `D.ring_plus_group.sg_set`.
- **Two hypotheses of one class.** The `ishprop_*` proofs take `p q : IsRing …` and project both. They keep their 35 paths: by rule 5 neither `p` nor `q` may be chosen.

## The trusted change

Nothing changes in `Feijoa/Kernel/`. The fills are ordinary core terms, and the kernel checks their types like any other argument. The validator gains the following.

- **A binder mode.** `BinderMode.inst` (`Feijoa/Frontend/Surface/AST.lean`). The parser reads `[x : T]` in a telescope, where `[` does not occur today: it is used only after cofibration keywords. The parser also reads `instance` and `{{e}}`. `SurfaceMetaEntry` gains an `isInstance` flag for declared instances.
- **A slot rule.** `SurfaceArgsMatch` (`Feijoa/Frontend/Surface/Validate/Sound.lean`) gains a third binder case:

  ```text
  | fillInst {ctx ms v2s a1 v1s} :
      SurfaceInstFill ctx a1 → SurfaceArgsMatch ctx ms v2s v1s →
      SurfaceArgsMatch ctx (.inst :: ms) v2s (a1 :: v1s)
  ```

  Here `SurfaceInstFill ctx a` holds when one of the following holds:
  - `a` is a variable bound in `ctx`, a hypothesis in scope;
  - `a` is a structure projection applied to its implicit arguments and a term with `SurfaceInstFill`, where the projection's field is a parent or a class-typed field (`findStructOfProj`);
  - `a` is a global with `isInstance` applied to arguments that satisfy `SurfaceInstFill` at its `.inst` modes, with the other arguments left to the kernel's typing, as `skipImp` does.

  *As built (#385):* `SurfaceInstFill.inst` (`Feijoa/Frontend/Surface/Validate/Sound.lean`). The global is of the current or an imported module (`InstAppMatches`), takes one argument per binder mode, and every mode is implicit or instance (`SurfaceInstArgs`): a declared instance with an explicit binder fills no slot, and the elaborator refuses to declare one (`INSTANCE_DECL_SHAPE`). The search tries a premise only with tier-1 candidates of the premise's class.

  The nesting depth is bounded by a fuel parameter, as `checkSurfaceProjLoop` is. An explicit `{{e}}` matches `e` through `consExp`.
- **A method rule.** `SurfaceMatches` gains a case for an unqualified method name `f` that lowers to `S_f` applied to its implicits and an `.inst` fill. It reuses the projection-chain machinery behind `.proj` (`resolveStructField`).
  *As built (#384):* `SurfaceMatches.methodApp`, since 2026-12-30 a case of `call` in `Feijoa/Frontend/Surface/Validate/Numbered.lean`. `f` is no binder, `let` or global, not even an ambiguous one (`noGlobalUnqual`). Exactly one structure in the current or an imported module declares `f` as an own or parent field (`resolveMethod`, beside `resolveStructField` in `Feijoa/Frontend/Surface/Struct.lean`). The core head is that structure's projection, with the arity `projStepArity?` gives it. Its arguments match under the projection's binder modes with the receiver turned into `.inst` (`methodModes`), so the receiver holds `{{e}}` or a `SurfaceInstFill` fill. The core spine must reach the receiver: without that, `f M` could match `S_f ps M`, an author argument in the receiver's place, through `noImpApp`.
- **Costs.** None beyond the soundness case: `checkSurfaceArgs` is plain code since #362.

**The theorem.** `checkSurfaceArgs_sound` keeps its statement and gains a case. It needs `checkSurfaceInstFill_sound : checkSurfaceInstFill ctx a = true → SurfaceInstFill ctx a`, which must print `[propext, Quot.sound]`. Through the unchanged statement of `checkSurfaceCharModules_sound`, every instance slot of an accepted module then holds a hypothesis, a parent projection of an admitted term, or a declared instance applied to admitted terms. The statement's text in `Feijoa/Audit.lean` does not change, but its meaning does, because `SurfaceArgsMatch` is part of the specification. That is why ADR-19 sends the change to the owner.

**What the validator does not check.**

- **Uniqueness.** It admits any permitted fill, so two elaborators may choose differently at a diamond. Rule 8 restricts overlap to propositions, where any two choices are equal up to a path, so the choice cannot change a statement's truth.
- **Slots under a bare global.** A global that does not head an application (`let c := ring_mult_0_l in c x`) has no binder modes in its type. Like the implicits of #235 ([validator-determinacy.md](validator-determinacy.md)), its instance argument is a free position decided by typing. The elaborator inserts slots only at applied globals, so honest input does not reach that position.

## What would change this

- **Stop:** a class the reals need whose instances overlap with different types, that is, a genuine choice. That would mean reconsidering priorities, as ADR-19 says.
- **Stop:** a slot check that needs the kernel. The spike found none.
- **Revisit rule 8:** a non-propositional class with a diamond. That would fall back to `{{…}}` at each such site.
- **Revisit the cost:** a validator rule much larger than the `checkSurfaceProjLoop` machinery it reuses.
- **Revisit the benefit:** the analysis modules mostly projecting from two hypotheses of one class, as the `ishprop_*` proofs do. Then the 35 paths those proofs keep would dominate.
