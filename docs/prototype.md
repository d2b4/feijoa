# The first extraction prototype

**History.** The prototype was `F0`, the first fragment. Its code, `Feijoa/Cubical.lean`, was deleted on 2026-12-29 because the kernel and the extractor had replaced it and nothing used it. It is in the tree at `9fb4007`. The text below is as it was written then.

These notes record the design of Feijoa's first executable fragment. The [project plan](../PLAN.md) covers the full prover.

Feijoa will implement a Cartesian cubical type theory in Lean 4. Its first extraction target is a unary Boolean function whose definition uses a checked path. Later, the same interface should run programs that transport data along a path between types. Such a transport can change the answer: transporting a Boolean along the univalence path induced by Boolean negation should flip it. Erasing every path would lose that computation.

## The first executable

Use finite tabulation. Given a checked Feijoa program with one Boolean input and a Boolean result, apply it to false and true and evaluate both applications. Emit a standalone Lean function that selects the corresponding result. Lean can compile that function using the toolchain already in the repository. Both rows together specify the behavior on every input.

The source is a small syntax tree constructed in Lean. Its constructors distinguish term inputs, dimension variables, and path references. A dimension is zero, one, or a variable. A dimension abstraction forms a line, and applying that line substitutes the supplied dimension into its body. The syntax permits Boolean conditionals and applications of a path. It provides no operation that branches on a dimension.

Start with a single named homogeneous path in the discrete type Bool. A declaration supplies its body under a fresh dimension and its claimed left and right endpoints. Check each endpoint by substituting the corresponding dimension and reducing the Boolean and path computation rules. Keep the program input symbolic during this check. The two checks establish the declared boundary of this particular line. The body supplies its behavior at a free dimension. The result expression can apply the checked path or use it inside another line. Only a declaration with checked boundaries reaches extraction.

**Worked example.** In context `b : Bool`, define `neg b = if b then false else true`. Declare `p : Path Bool (neg b) (neg b)` with body `⟨i⟩ neg b`. Return `(⟨j⟩ p @ j) @ 1`. The emitted function must map false to true and true to false. Changing one claimed endpoint to `b` must fail even if the result only uses the other endpoint. The line is constant in the dimension and the program varies with its ordinary input.

**Completion criteria**

1. Represent the fragment with scoped syntax and implement Boolean reduction, dimension binding, path application, and boundary checking. Test nested binders, a symbolic dimension, both faces, and rejection of a false boundary.
2. Extract a reusable function from any checked declaration in the fragment. Prove in Lean that selecting the extracted row agrees with the source evaluator for every Boolean input. This theorem concerns Feijoa's evaluator and the table. Connecting the evaluator to the full cubical judgments requires additional metatheory.
3. Give the example a reproducible command that emits standalone Lean source. Compile or execute the emitted code in a clean directory and check both results. Exercise the public extraction API with a different program too.

**Implemented.** The [cubical module](https://github.com/d2b4/feijoa/blob/9fb4007/Feijoa/Cubical.lean) proves `Expr.reduce_correct` by induction over source expressions, `Checked.endpoints_correct` from the two accepted boundary equations, and `Checked.extract_correct` by splitting on the input Boolean. The first demo uses a dimension-constant line. Closed paths over Bool in this small syntax cannot exhibit the data-changing transport that motivates the broader core. `FeijoaTests/Core.lean` and `FeijoaTests/Negative.lean` check extraction and boundary rejection by `rfl`; no test compiles the emitted function.

## Questions raised by the prototype

| Next capability | What will exercise it |
| --- | --- |
| General path types, term contexts, dependent functions and pairs | Check a path between functions pointwise. Extract a data projection from a dependent pair while preserving paths used in the computation. |
| Cofibrations, composition and coercion | Check agreement on overlapping faces. Run closed transports with known results and keep open transports explicit until a reduction rule applies. |
| Universes, Glue and computational univalence | Construct the negation equivalence and its universe path. Recover Boolean negation by *transport*, then compare it with the first extracted function. |
| An unbounded data interface | Add natural numbers or lists and a structural recursor. Residualize a checked function with a symbolic input. Prove that evaluating the residual program agrees with source evaluation for every input. Finite tabulation alone cannot implement list append. |
| Higher inductive types and a surface language | Specify circle elimination and its computation on the loop. Have a parser and elaborator construct terms that pass the same core checks. Return to append with a length proof once lists, paths, and extraction support it. |

The first two-row program gives an executable reference for later extractors. Lean's compiler and the source-code emitter are part of the initial execution trust boundary. The kernel's typing and conversion rules will need their own specification and soundness argument as it grows.

## References

Loquat's C1a supplies Cartesian dimension syntax. Its C1b-SNe variant gives Boolean and path rules without Kan composition. Feijoa starts with a subset of that variant. Loquat's Rocq proofs describe its systems; Feijoa needs proofs about its Lean implementation. [Interval syntax](https://github.com/d2b4/loquat/blob/32d2e5f81501b4d1ea1882eca1b39bf214da0b15/theories/CartesianInterval/Syntax.v) · [C1b-SNe typing and computation](https://github.com/d2b4/loquat/blob/32d2e5f81501b4d1ea1882eca1b39bf214da0b15/theories/CartesianPaths_SNe/Typing.v) · [Loquat system map](https://github.com/d2b4/loquat/blob/32d2e5f81501b4d1ea1882eca1b39bf214da0b15/docs/system-map.md)

The longer-term design follows Angiuli, Brunerie, Coquand, Harper, Hou and Licata, especially the rules for dimensions, paths, Booleans and Glue. [Syntax and models of Cartesian cubical type theory](bibliography.md#angiuli-et-al-2021)
