# Language and proof development

An author should be able to define an operation on an abstract type, prove a property of it once, and let clients use that theorem through the library interface. The front end's job is to turn this work into explicit declarations the kernel can check again. Use the same front end for batch builds, interactive editing and programmatic clients.

## From a source file to a declaration

1. **Parse and resolve.** Preserve source spans on declarations, binders, patterns, dimension abstractions and face clauses. Resolve local terms, dimensions and imported globals in their respective scopes. Give the user an ambiguity error if several opened modules offer the same name.
2. **Elaborate against an expected type.** Insert implicit arguments, universe levels, motives and coercions to the extent the expected type determines them. Track every metavariable with the telescope, dimensions, face and source location at its creation. A solution must type-check there. This prevents a solution discovered on a face or under a new binder from escaping its scope.
3. **Solve and expose obligations.** Start with scoped pattern unification and explicit annotations when inference is ambiguous. Surface matching and structural recursion compile to the declared dependent eliminators. Check coverage and constructor boundaries, infer or request the motive, and account for each recursive call. Later well-founded recursion can elaborate through an accessibility proof and its eliminator.
4. **Check and publish.** Resolve all holes, make binders and conversions checkable, and submit the resulting declaration to the kernel. Only a successful check extends the module's signature. While editing, a partial declaration and its goals live in a separate snapshot. A failed edit preserves the last completed build artifact and marks dependent editor results as stale.

Start the surface language with named definitions and theorems, typed parameters, functions, dependent pairs, data constructors and matching. Give dependent paths, dimension application, transport and partial systems readable syntax as their kernel rules land. Keep raw composition available for library authors. Most clients should reach it through checked lemmas for transport, path algebra and equivalences.

## Working on a proof

A goal consists of its expected type, term hypotheses, dimensions, active face assumptions and unresolved constraints. A hole selects that goal for inspection. The first proof operations should introduce binders, provide an exact term, apply a lemma and perform induction with an existing eliminator. Each operation refines the goal by constructing a candidate term and exposing its remaining holes.

Rewriting is where the interface must respect the foundation. Given a path in an index and a goal in a family over that index, the rewrite operation requests or infers the family and inserts transport in the chosen direction. If motive inference fails, show the index, both endpoint types and the family the user needs to supply. Simplification can combine kernel computation with named path lemmas, recording a proof of each propositional rewrite. A tactic timeout leaves an open goal.

The CLI and editor should let users inspect a declaration and its assumptions, show the type or goal at a location, check a candidate in that goal, and explain a failed judgment. Each query operates on a specified document revision. Return structured data including the source span, expected and inferred terms, relevant local assumptions and any failing face or universe constraint. For an incompatible system, point to both clauses and show their restrictions on the overlap. Pretty-printing should restore the author's names. Stable declaration references let a tool navigate without parsing diagnostic text.

## Libraries, imports and abstraction

Start with named modules, an acyclic import graph and qualified declarations. Use ordinary parameters and records of operations and laws for abstract interfaces. A client can prove a result once from such an interface, then instantiate it with any checked implementation. The first standard library should define basic path operations, equivalences, propositions and sets in the HoTT sense, and programming interfaces for the data types the kernel supports.

Distinguish three declaration forms in the module interface. A transparent definition exposes its checked body to conversion. An opaque definition has a checked body and a public type, with a fixed unfolding policy for conversion. An assumption has a type and no body. Report assumptions transitively even when used behind opaque declarations. Whether the execution backend can access an opaque implementation is an explicit part of its export contract. [Program extraction](extraction.md)

Store resolved core types and bodies, transparency, universe parameters, assumption references and dependency identities in a versioned module artifact. Retain source maps for diagnostics. On a fresh build, validate each imported module against its source and recheck its core in dependency order. Within a running process, reuse checked results for identical source bytes, imports, language options and checker version. A disk cache can supply candidates. Accepting one still requires validating its correspondence to the source and its core judgments. A clean build should recover the same declarations, including inferred arguments.

## Acceptance checks

| Capability | Observable result |
| --- | --- |
| Independent checking | A module produced by the front end is accepted by a fresh kernel instance. Changing the stored body to violate its declared type is detected on recheck. |
| Dependent elaboration | An annotation resolves an ambiguous motive. A metavariable that would capture a newer term or rely on a stronger face stays unsolved with its original context displayed. |
| Interactive proof | The editor can inspect an unfinished proof. The batch checker identifies the same hole and withholds the declaration from dependents. |
| Reproducible imports | Clean and incremental builds yield the same exported core after a dependency edit. A change to a transparent definition used by conversion invalidates the dependent result. |
| Extensible automation | A new proof procedure submits ordinary core terms. An ill-typed result is rejected through the same interface as any other invalid declaration. |
