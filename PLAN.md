# Feijoa implementation plan

Feijoa's first end-to-end example will append two lists, prove the length of the result, and extract the list-producing function from that definition. This narrows the design in the *Theorem Prover Features* session to a program small enough to follow through the kernel and compiler. Lean 4 hosts the implementation. Feijoa will define its own terms, typing rules, and evaluator.

## Starting point

The Lake project builds a library and executable. Its terms have variables, lambdas, and application. Scope tests distinguish bound and free variables. The next change is capture-avoiding substitution. For example, reducing `(λx. λy. x) z` must leave `z` free beneath the surviving lambda.

## 1. Check a dependent identity function

Write down the judgments for contexts, typing, and definitional equality. Start with explicit universe levels (`Type u : Type (u + 1)`), dependent function types, annotated terms, and beta reduction. Implement shifting and substitution over de Bruijn indices, then bidirectional checking against those rules. Keep the initial context empty and admit only definitions whose types and bodies the kernel has checked. The kernel's checker and its conversion rules are what users initially trust when Feijoa accepts a proof.

**Acceptance.** Check `λA. λx. x` against `(A : Type 0) → A → A`. Accept a type that becomes equal after beta reduction. Reject an unbound index, a non-function in function position, and `Type 0 : Type 0`. If conversion uses an evaluation budget, exhaustion must report an inconclusive check.

## 2. Check a program and its proof

Add natural numbers and lists with constructors and primitive recursors. Use the recursors for structural recursion and induction. Define addition, length, and append as Feijoa terms. Introduce a separate proposition sort, propositional equality, reflexivity, and equality elimination for reasoning in propositions. Specify each eliminator's typing and computation rules before implementing it.

**Acceptance.** Evaluate append on empty and nonempty lists. Kernel-check a proof of `length (append xs ys) = length xs + length ys` for arbitrary natural-number lists by induction. Reject a reflexivity proof that equates zero and its successor, and reject a definition that calls itself without a recursor. Keep these as direct kernel tests when the parser arrives.

## 3. Read and check a source file

Add names, explicit binders, declarations, and source locations. The elaborator resolves names and compiles structural recursion to core terms. Each declaration passes through the same kernel before subsequent declarations can use it. Start with explicit proof terms.

**Acceptance.** Run `feijoa check examples/append.fj` on the program and proof from milestone 2. Remove the second list's length from the theorem and rerun the same command. It should locate the failing proof and exit with a nonzero status.

## 4. Extract a checked definition

First specify which values survive erasure. A dependent pair carrying a list and a proof about its length should retain the list. A pair of two data values should retain both. Restrict elimination from propositions so that erased evidence cannot select runtime data. Keep classical principles and general recursion outside the initial computational language.

Define a small untyped functional intermediate language, its evaluator, and a translation from checked terms. Start with an OCaml emitter using the target's algebraic data types. When a closed source program evaluates to a data value, its extracted term should evaluate to the erasure of that value. Test this property first. A Lean proof would establish it for the intermediate language. The OCaml emitter and runtime need their own validation.

**Acceptance.** Package append and its length proof as one certified function in Feijoa. Check that the erased function returns the list directly. Compile the generated OCaml and compare its results with Feijoa's evaluator on empty and nonempty inputs. As a negative test, use the equality eliminator from milestone 2 with a data-valued motive. Checking must fail before code generation.

## After the first extraction

Try a verified insertion sort to exercise a larger program. Its result should be sorted and a permutation of the input, and the executable should come from the proved definition. Use that example to choose the next elaboration or proof-automation feature.

The proposed first foundation is constructive dependent type theory with primitive data families. General inductive declarations need positivity and termination checks. Computational paths, univalence, and higher inductive types need a separate design for equality and erasure. Universe polymorphism, additional backends, tactics, modules, and editor tooling can be planned once the first extracted program works.
