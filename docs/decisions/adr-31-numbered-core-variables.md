# ADR-31: Core has numbered variables

- **Status:** Working decision, 2026-12-29. Its first step is built. Until the second is, ADR-17 describes how Feijoa works. This record replaces [ADR-17](../decisions.md#adr-17-name-based-validation-with-explicit-binder-hygiene). The project's agents decided it on the merits. The owner had asked whether that was possible, and has not reviewed the decision itself.
- **Context:** Core names its bound variables, and so does the text that it is checked against. Each form in which core has a binder that the text lacks therefore needs a rule against one name capturing another. ADR-17 chose this in November and said what would count against it: a further capture found after the change. Eight more were found (#16), four of which let a false theorem check. The answer then was a proof that binding is preserved, which has 5,700 lines now.
- **Decision:**
  1. A bound variable of core, for terms and for dimensions, is a number that counts the binders between its use and its own binder. A binder keeps the author's name, for display only. A declaration is still referred to by its module and name, so object files stay independent of each other.
  2. The validator carries a list that says which binder each name of the text stands for. A binder that only core has makes the numbers one larger and cannot capture anything.
  3. The rules are written once, as a function that lists the ways in which core can say a piece of text. The relation and the checker both use it.
  4. Core and the elaborator's own terms become one type. The elaborator already works with numbers (`ETm`), and today it writes each finished term out with names and has proofs that this step loses nothing. That step goes. A finished term may not contain a hole that the elaborator left open: the resolver refuses one, as Lean 4's kernel does with its shared type `Expr` ("Metavariables are used during elaboration, and are not allowed in the kernel", [`Lean/Expr.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean#L339)).
  5. When core is shown to a reader, a binder whose name would clash gets a new one. Nothing reads the printed form back, so no theorem rests on this step.
- **Rationale:** All five provers for dependent types that we looked at use numbers for finished terms, for a reason that holds here too: terms that differ only in names become the same term. The [comparison](../design/how-it-works.md#names-in-core) says what we read. Feijoa adds a check of core against the text, for which we found no precedent among them, so this part was tried on [all forms of the language](../research-log/2026-12-29-numbered-core-all-forms.md). The rules got shorter, their proof avoids `Classical.choice`, and they accept the whole library.
- **Consequences:**
  - `SurfaceMatches` and `ElaboratesDecl` change, and both say what Feijoa promises. The pull request that changes them needs the [review of changed statements](../statement-review-guidelines.md).
  - No [invariant](../design/specification.md#invariants) is relaxed. Invariant 7 says that expansion is hygienic, and that Feijoa should avoid a refusal over a name where it can. Numbers bring it closer to that. So no written rule reserves this decision for the owner.
  - The theorems about preserving binding lose their subject, because core has no names left to compare. A short theorem takes their place: a name in the text that a binder in scope has can only mean that binder.
  - Feijoa accepts some programs that it refuses today with `NAME_CAPTURE`.
  - The steps `etmToCoreExpr` and `coreExprToETm` go, with the proofs in `ElabIR/{EmitSound,HintSound}.lean`, whose subject they are.
  - The object file format changes, so its version number goes up and old files are built again.
- **Order of work:** each step is a pull request.
  1. This record, the trial, and the rules with their checker and proofs in [`Validate/Numbered.lean`](../../Feijoa/Frontend/Surface/Validate/Numbered.lean). Nothing in the program uses them yet, only the tests: every test that hands today's validator a pair of text and core asks the new rules too, and fails if the two disagree.
  2. The switch: core's type, the elaborator's output, the resolver, the object file, the validator and the printing of core. They all share core's type, so they change together.
  3. Removal of what nothing uses any more: the old rules, the proof about names, and the steps between the elaborator's terms and named core.
- **Alternatives:**
  - *Keep names and the proof.* It works today. Every new form that adds a binder to core needs its own guard, and a case in the proof.
  - *Numbers only inside the validator,* made from named core just before the comparison. Object files and the resolver would stay as they are. But then the step from names to numbers, and the resolver's own reading of names, would both have to be trusted or proved to agree, which is the cost ADR-17 wanted to avoid.
  - *Numbers for variables bound in a term and names for free ones* ([Charguéraud](../bibliography.md#charguéraud-2012)), as Lean 4 does while it works on a term. Finished core has no free variables.
  - *A separate type for finished core with numbers,* beside the elaborator's. It would rule out open holes by its shape. The price is a second type with some 50 forms, a translation, and a proof about the translation.
  - *Write the rules once and keep names.* This gives part of the saving and none of the safety.
- **Revisit if:** step 2 shows that a form cannot be compared without names, the rules grow past today's 524 lines, or comparing the library takes more than a tenth of the time that elaborating it takes.
