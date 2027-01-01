# Proving That the Comparison Does Not Refuse Equal Types

**Status:** proposal, 2027-01-01, for [#671](https://github.com/d2b4/feijoa/issues/671). A trial has the first 54 theorems. It changes no promise and no code that runs, so it has no ADR.

**The decision.** What should we prove about the [comparison of types and terms](kernel.md), so that a comparison that refuses equal types no longer passes?

**The recommendation:**

1. **One theorem for each rule of the comparison:** if it does not tell the parts apart, it does not tell the whole apart. The trial proves these for 51 of the 75 rules that matter. Begin with the rules that look for a level, because step 2 needs them.
2. **A theorem that the level of a code is found,** for each well-typed code of a stated shape. For all well-typed codes it is false today: looking for a counterexample gave a correct program that the kernel refuses ([#777](https://github.com/d2b4/feijoa/issues/777)). So repair that and prove this together.
3. **The theorem that #671 asks for:** if the rules make two types of a stated class equal, the comparison never answers no. Prove it directly, by induction on fuel, from steps 1 and 2 and one more statement that #671 asks for: the evaluator brings equal terms of the class to the same kind of head.

Beside them goes a test that replaces a part of a term by an equal one and asks for the same answer. It looks for faults of the recorded kinds from the first day.

## The problem

**`checkDecl_complete` does not say what it seems to.** It says that the checker accepts every declaration that the bidirectional rules derive. But where those rules need two types to be equal, they ask `ConvTyOk`, which means "the comparison answers yes with some fuel". So if the comparison refuses more, the rules derive less, and the theorem still holds. This was noticed [in #27 and #4](https://github.com/d2b4/feijoa/issues/27) in 2026: the rules mirror the algorithm, so the theorem can't show a rule that the algorithm lacks.

**We measured how far this goes.** On a copy, the comparison asked three functions about which nothing is known whether to refuse two types, terms or stuck terms that are not the same text. 513 of the 515 theorems that were pinned at `1f5676e` kept their proofs, after one new case, "it refused", in six places. The other two are `convTm_cPi_codeRed_complete` and its twin for types, which are about codes of function types. One comparison that the 513 allow refuses every two types that are not the same text. It accepts 4 of the 63 example files that we had then.

**Tests cover most of the rest.** We switched off each of 84 rules in turn. Examples, tests or the library noticed 62. Nine can't matter, as far as we can argue. Nothing noticed the other 13, and small correct programs need each of them. [`Conversion.fj`](../../examples/surface/Conversion.fj) now has those programs. A test holds for its own terms, though. The [log entry](../research-log/2027-01-01-comparison-gaps.md) has the method and the counts.

## The design

**What is claimed.** Two types are *never told apart* if no run of the comparison answers no:

```lean
def TyNeverApart (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : Prop :=
  ∀ w fuel, convTyWith w fuel S Φ Γ A B ≠ .ok false
```

`TmNeverApart` is the same for two terms at a type. `NeNeverApart` is for stuck terms, where the comparison also returns a type.

**Step 1, a theorem for each rule.** For function types:

```lean
theorem TyNeverApart.pi (hA : TyNeverApart S [] Γ A1 A2) (hB : TyNeverApart S [] (.snoc Γ A1) B1 B2) :
    TyNeverApart S [] Γ (.pi A1 B1) (.pi A2 B2)
```

We gave every rule a switch, and each of the 47 theorems that speak of a rule then fails. So a fault in a rule breaks the build, and the theorem that breaks names the rule. Two things should change before the theorems are pinned:

- **State them for one amount of fuel:** parts at `f`, whole at `f + 1`. Step 3 needs that form, and the form above follows from it. The proofs already give it, as `TyNotApartAt.pi` in the trial shows.
- **Exclude errors.** The checker treats an `.error` from the comparison as a refusal, and "does not answer no" would allow it. The comparison has no `.error` today and the evaluator is proved never to give one (`whnfTy_noError`), so one more theorem says that the comparison never errs.

**Step 2, what the theorems assume.** The theorem for a code of function types asks that the level of each part is found (`LvlFound`), and the rules for stuck terms ask that both sides have the same head. The faults that are [on record](../defect-history.md) were nearly all there:

| Fault | What failed |
| --- | --- |
| #4 (D16), #588, #777 | The level of a code inside another was not found, so the comparison gave up |
| #494, #517, #544 | The evaluator left a term stuck that should have computed, so the two sides had different heads |
| #544 as well | The rule for two stuck `unglue` terms asked for equivalences with the same text. Step 1 would have shown this one |

In #777 a part is `fst (Nat -> Nat, 0)`. The repair of #588 reads a level from the body of a function that is applied, and nobody had asked about the other terms that compute. A theorem for every well-typed code would have asked.

The rules that look for a level are those for codes of function types (`cPi`, done in the trial), of sums, pairs, quotients and pushouts (`cSum`, `cSigma`, `cQuot`, `cPushout`), and `lift`, of which the trial has the case where the level is written as a successor.

**Step 3, the theorem itself.** For well-typed `A` and `B` of a stated class, if `TyEq S [] Γ A B` then no run of `convTyWith` answers no. The induction is on fuel: bring both sides to their heads, learn from the rules that the heads are of the same kind and that their parts are equal, and use step 1. That needs three facts about the rules, and one about the evaluator:

- Equal types have equal parts. For most types this is [a rule already](rule-sheet.md#32-predicative-tarski-universes-decoding-and-lifts-adr-10) (`pi_inj_dom` and its companions), which our [model](model.md) satisfies. `Glue` has none, and for path types there is one for the type and none for the ends.
- Types with different heads, such as `Nat` and a function type, are not equal. We have this only for two universes, closed and in a signature without assumptions.
- The same two for terms in head normal form, at types without an η rule. They may follow from the first two: [Felicissimo et al.](../bibliography.md#felicissimo-et-al-2026) prove that for a smaller theory (Corollary 8.1).
- Two equal terms of the class reach the same kind of head. For all terms this is false today: some compositions [stay stuck](kernel.md#the-faces-of-a-side-517) that the rules make equal to a value. The faults in #494, #517 and #544 were of this kind.

We know already that our comparison tells some equal types apart (#671), so the class has to leave those out.

**What it does not promise.** A comparison that always runs out of fuel tells nothing apart, so these theorems hold for it. The tests have to show that it answers. They say nothing about speed. And the checker can refuse a correct term without asking the comparison, when the evaluator stops before it reaches, say, a function type (`WhnfTyOk` in the bidirectional rules). That needs its own theorem, and #671 asks for it too.

**What the trial covers.** [`NeverApart.lean`](../experiments/comparison-gaps/NeverApart.lean) has 54 theorems on 51 rules: eleven type formers, fourteen values and codes that are compared by their parts, seven codes that are compared by level or under `lift` (`lift` only at a level that is written as a successor), the five η rules, twelve kinds of stuck term, and comparison on faces for types and for terms. They include the 13 rules that nothing noticed. Two more carry what the trial shows from the comparison without a table of answers, `convTyWith` and `convTmWith`, to `convTy` and `convTm`, which the checker calls. They use `propext` and `Quot.sound`, and the file takes half a minute to check.

**What is left of step 1** is 24 rules: one for types, twelve for stuck terms, six for values, with literals among them, and five for codes. Most should follow the pattern. We know two that do not:

- **Numbers.** With a literal in either term, the comparison evaluates both to numbers first. So `TmNeverApart.succ` also assumes that this gives equal numbers, and the other rules at `Nat` will too.
- **`unglue`.** It compares two equivalences only at their heads, or in the first of the [four ways](kernel.md#when-unglue-computes-on-glue) as text. The plain theorem is false for it, so it needs a weaker one.

One thing is missing between the rules: that a term is never told apart from its head normal form. For types this is proved (`TyNeverApart.step`). For terms it needs a lemma about the evaluator, that unfolding a definition first does not change the result.

## Alternatives

| Way | Why not, or not alone |
| --- | --- |
| Do nothing | The next rule that is added or changed can refuse correct programs with every theorem proved. In favour of waiting: no recorded fault was a missing rule, and only half of one was a rule that is too strict |
| Only test with terms rewritten to equal ones | It is cheap and aims at the recorded faults: about ten such variants of one program, by hand, found #777. It should be built, and it can't say that none is left |
| Do all of step 1 before step 2 | The faults were in what step 2 covers. It needs the theorem for codes of function types, which the trial has, four more, and the other case of `lift` |
| Only add tests for the rules | We add 13, and they cover today's rules on one term each. A rule added later has no test until someone thinks of it |
| Switch off each rule in every build | It finds a rule without a test, and we kept [the script](../experiments/comparison-gaps/switches.py). It needs a second build of the program, and edits that follow the source. It says nothing about terms that no file has |
| An inductive relation between the rules and the program, which the bidirectional rules ask in place of `ConvTyOk` | This was our first idea for step 3. Such a relation has finite derivations only, so to show that all equal types are in it would in general bring back the proof that evaluation ends. [Lennon-Bertrand](../bibliography.md#lennon-bertrand-2025) has one, and does without it here |
| State the theorems as "answers yes with some fuel" | Then each needs to know that every attempt before the last one ends, such as the quick comparison of stuck terms. `convTm_cPi_codeRed_complete` is proved that way, for a small class of codes |
| Prove the comparison complete, as for [MetaRocq](../bibliography.md#metarocq) and [McTT](../bibliography.md#mctt) | It contains a proof that evaluation ends. MetaRocq assumes that and leaves out η. McTT proves it for a smaller theory without paths. For a cubical theory, [Sterling and Angiuli](../bibliography.md#sterling-and-angiuli-2021) prove that every term has a normal form, and [Sterling](../bibliography.md#sterling-2021) adds universes. Neither covers our numbers, sums, lists, `Id`, or higher inductive types other than the circle, nor is about a program that compares. For our rules it would be a project of its own |

## How others do it

**Partial completeness.** [Abel and Altenkirch](../bibliography.md#abel-and-altenkirch-2011) study a checker that cannot always end, because its theory has a type of all types. They prove that on a well-typed term in normal form it "does not fail finitely": it may run forever, but it does not report an error. We take over that part. They also show that it runs forever only if evaluating some type does not end (Corollary 5.3), and our claim does not say when fuel runs out. They compare by derivations that may be infinite. With fuel, induction is enough.

**Lennon-Bertrand** splits the correctness of a comparison into three parts: a yes is right, a no is right, and there is an answer. Feijoa has the first, and this proposal is about the second. [The paper](../bibliography.md#lennon-bertrand-2025) relates the program directly to the rules of equality (Proposition 15), as step 3 does. It assumes that the constructors of types and of terms are injective, that different ones are never equal, and a property of stuck terms, but not that evaluation ends. It also warns that a function which never answers meets the first two parts. Its theory has no paths and no unit type, and it says that a unit type with η, which we have, breaks the comparison of stuck terms.

**Felicissimo et al.** say when that matters. [They](../bibliography.md#felicissimo-et-al-2026) have a unit type with η, and prove three checkers complete on terms with a normal form. The checker that evaluates the type first covers the unit type, because it never looks at the terms there. The one that evaluates the terms first needs more, and the one that ignores types is covered only without a unit type. Ours is of the first kind: `convTmDirectCore` evaluates the type first, and the quick attempts before it, which look at the terms, never answer no. For that kind they also get "a no is right" without normalization, from injectivity and difference of type formers alone (§8). Two things keep us from using the result as it is. Their theory has no paths and compositions. And their key lemma, that a term equal to one in head normal form evaluates to the same head (Lemma A), is what fails for some of our compositions.

**Finding the gap** is mutation testing applied to proofs: [mCoq](../bibliography.md#celik-et-al-2019) does it for Coq, and [FAST](../bibliography.md#ji-2023) also runs the tests on each changed program that still verifies. [Philipp](../bibliography.md#philipp-2026) changed verified checkers and example programs at random. Of 96 changed programs that still verified, 32 only refused more. To put something unknown in place of a part is known from circuits: [Große et al.](../bibliography.md#große-et-al-2007) ask whether the proved properties fix an output that a free input could invert. We found no earlier use of it in proofs that people wrote, and no earlier trial of either kind on the checker of a proof assistant.

## Costs

- **Proofs:** the trial is about 900 lines for 51 rules. We expect up to 500 more for the rest of step 1. Steps 2 and 3 have no estimate that we trust.
- **Upkeep:** each rule is written a second time, as a statement. A change to a rule changes its theorem, which is the point.
- **Build:** about a minute more for the whole of step 1.
- **When the rules are written in another way,** the proofs follow. We have one case. [#742](https://github.com/d2b4/feijoa/pull/742) gave the comparison [a table of answers](conversion-table.md) while this page was in review, and wrote every rule in a form that runs with and without the table. The file then had 69 errors. None of its statements had to change. About 30 lines of its proofs did, nearly all to unfold the new names, and two new theorems cover the table.

## What is open

- Which class of types steps 2 and 3 can have.
- How to show that types with different heads are not equal, for open types. The [model](model.md) may give it for closed ones. [Felicissimo et al.](../bibliography.md#felicissimo-et-al-2026) §2 name a method that needs no normalization, for theories without paths. For the cubical types that they cover, the normal forms of [Sterling and Angiuli](../bibliography.md#sterling-and-angiuli-2021) may give it too.
- Whether `checkDecl_complete` should then be restated, so that its rules ask for equality and not for `ConvTyOk`. They also ask `ConvTmOk` and `WhnfTyOk`, so all three would have to go.
- Each step stands by itself if the next one fails.
