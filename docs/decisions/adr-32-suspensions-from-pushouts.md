# ADR-32: Suspensions are defined from pushouts

- **Status:** Working decision, 2026-12-30. The examples follow it. The built-in type `Susp` is still there, and goes in a later pull request.
- **Who decided:** The project's agents, on the merits. Which types are built in is [the owner's decision](../statement-review-guidelines.md#theorems-about-feijoa-itself), so they wrote him a [proposal](../design/higher-inductive-types.md) and asked whether to remove the type. Dan, the owner, answered in the project's chat on 2026-12-30 at 03:28 UTC: "You've now written a design doc on the decision, why would you need outside input on this, what can you learn from the process we followed, and how can you persist that knowledge and make it useful in the future." The agents read that as leaving this decision to them, and told him so the same day in the thread where he had asked for the proposal. He has not himself said that the type should go.
- **Decision:**
  1. The suspension of `A` is `Pushout Unit Unit A (fun _ => tt) (fun _ => tt)`, in the library and in the examples. Its poles are `inlP tt` and `inrP tt`, and the meridian of `a` is `glueP a i`.
  2. The built-in type goes: `Susp`, `north`, `south`, `merid`, `suspRec`, `coeSusp` and the code `cSusp`, with their rules, their part of the kernel and the model, and the diagnostics about them.
  3. No way to declare higher inductive types is built now. Before a further built-in type of points and paths is added, one general type, the graph quotient, is tried first.
- **Rationale:** A suspension is a pushout, so the built-in type adds no type that Feijoa lacks. It costs at least 3,000 lines by estimate, and a case in every later change to the rules, the kernel and the model. The library does not use it, because Quince defines suspensions from pushouts. Coq-HoTT, agda-unimath and Lean 2 do the same. The [proposal](../design/higher-inductive-types.md) compares eight systems and papers.
- **Consequences:**
  - One exact equation becomes a path. `coeSusp` takes a meridian to a meridian exactly, and `coePushout` corrects its ends. Of the 59 declarations in `Suspension.fj` and `Hopf.fj`, one needed a longer proof for that reason, `coeSuspNegMerid`. Repeated coercion along a meridian is slower: 0.41 s against 0.03 s for eight in a row.
  - Functions on a suspension are written with `pushoutRec`, because `match` does not cover pushouts yet.
  - Three theorems about the model, `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl` and `susp_s1_surf_refl_path_empty`, lose their subject. The pull request that removes the type proves the same facts for the pushout, or says what is lost.
  - A program that uses `Susp` stops checking. `lib/` has none, and the examples no longer do.
- **Order of work:** each step is a pull request.
  1. This record, and the examples over pushouts.
  2. The removal, after the steps of [ADR-31](adr-31-numbered-core-variables.md) that change the same files. It brings the changes to the rule sheet, the grammar, the guide and the specification, and the [review of changed statements](../statement-review-guidelines.md).
- **Alternatives:** keep the type, one graph quotient for the circle, suspensions and pushouts, or declarations by authors. The [proposal](../design/higher-inductive-types.md#the-options) weighs them.
- **Revisit if:** the owner says that he meant something else, a planned proof needs `coeSusp` to be exact on meridians, or a program becomes too slow without it. Reverting the removal brings the type back, as long as later work on the kernel has not moved on.
