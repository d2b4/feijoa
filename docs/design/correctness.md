# Correctness of the theorem prover

The principal theorem should explain what a successful `feijoa check` tells an author about the **file they supplied**. For a fixed version of the language and its HoTT rules, each theorem in an accepted file must have a derivation of its declared statement, using only the assumptions reported for it. The proof should be machine-checked in Lean and apply to the checking function used by the binary.

## State the claim independently

Give the source grammar, source-to-core elaboration relation, and cubical typing judgments specifications in Lean. The grammar determines how tokens form declarations. The elaboration relation specifies which explicit terms can fill the gaps that surface notation leaves implicit. The core judgments specify what may be derived. These definitions give us a way to say what it would mean for the implementation to accept the wrong file.

Define a pure checking entry point over the root filename, a snapshot of the contents of its imports, and fixed language options. Its successful result includes the checked signature and a mapping from source declarations to checked declarations. The operating-system driver supplies the bytes, renders diagnostics and maps the result to an exit status. The proposed implication is

```text
checkFiles(options, files, root) = accepted(report)
  ⇒ the reachable files parse according to the source grammar,
    every source declaration in those files has a corresponding checked declaration,
    every such correspondence satisfies the source elaboration relation,
    their types and bodies are derivable in import and declaration order,
    and each derivation uses only the reported assumptions,
    all of which are declared in those files or named by the selected theory.
```

A declaration explicitly marked as an assumption contributes a well-formed type and an assumption of that type. A theorem requires a checked body. Open goals, missing imports, and interrupted checks cannot yield an accepted report. Assumption reporting may conservatively include extra declared dependencies. In an assumption-free library the resulting derivations are closed with respect to user axioms.

## Build the proof in layers

| Lean result to establish | What it buys the author |
| --- | --- |
| Face entailment and typed conversion are sound under the actual local context. | Every equality the checker uses as a conversion follows from the cubical rules at that face. |
| Checking a core declaration preserves well-formedness of the signature and assigns its body the declared type. | Proof search, tactics and candidate-producing tools can be fallible without admitting an underivable core judgment. |
| Interpreting a derivation yields a Lean object in the interpretation of its declared type, and restriction commutes with that interpretation. | A translated definition or proof can be used in the Lean model under the same hypotheses and dimension substitutions as in Feijoa. |
| Successful parsing and source validation relate the exact source text, name resolution, type annotations and bodies to the reported core declarations. | A well-typed proof of a different theorem cannot pass as a proof of the statement in the file. |
| Loading and checking the module graph preserves these results and computes a sound assumption summary. | Each theorem refers to the versions of its dependencies that the checker actually used. |
| Composing these results proves the implication for the pure command entry point. | The acceptance result applies to an ordinary file check. Its implementation can be shared by the CLI and editor. |

Begin with an annotated surface grammar for which parsing, resolution and elaboration are small enough to verify directly. More ambitious elaborators can emit explicit candidates together with evidence of their correspondence to the source. A Lean-verified validator can check that evidence and replay the kernel check. Either approach must compare the candidate's *type* with the elaboration of the author's statement. Rechecking the candidate body against a type supplied by the same heuristic leaves that gap open. Add surface conveniences to the proved domain as their elaboration rules and validation land.

Under the proposed model strategy, Lean checks the translated proof for each declaration. The general proof about Feijoa quantifies over every accepted file and establishes the correspondence above. In particular, a backend that can construct an arbitrary inhabitant of a semantic type still owes a Feijoa derivation for the submitted proof. [How the model is used](model.md)

## Other claims with different proofs

**Decidable checking.** Soundness explains acceptance. To claim that a checker decides a fragment, prove termination and that every declaratively well-typed input in its stated, sufficiently annotated domain succeeds. Report exhaustion of an implementation budget separately. A sound, incomplete tactic is compatible with a decision procedure for explicit core terms.

**Adequacy of the logic.** A checker can faithfully implement inconsistent rules. For the core theory without user assumptions, seek a consistency theorem such as the absence of a closed inhabitant of the empty type, and canonicity for observable data. Extending the theory with universes, Glue or higher inductives requires showing which metatheorems carry over. The object theory's rules, Lean's metatheory and any axioms used in the Lean proofs should be identifiable in a release.

**Faithful execution.** A proof checked by the kernel remains a statement about the source program. An extracted program needs a separate theorem that it produces related data on related inputs and terminates in the specified fragment. This theorem has different hypotheses from file acceptance. [Program extraction](extraction.md)

## What the binary actually runs

Keep acceptance decisions in pure Lean definitions. Make the successful command path call those definitions and revalidate externally supplied artifacts. Audit the Lean theorem dependencies, including with `#print axioms`, and exclude proof placeholders from the claimed results. Record the exact rules, implementation revision, toolchain and proof targets together. Before adding a feature to a language version advertised as verified, extend the source-file acceptance proof to cover that feature.

The native binary also relies on Lean's compiler and runtime, the OS reading the requested files, and the small driver reporting the correct exit status. Those are explicit assumptions when applying the pure theorem to a native run. Exercise that boundary with file-level integration tests covering acceptance, type errors, unresolved proofs, changed imports and incorrect cached declarations. Include a file whose last declaration fails so a checker that silently skips a declaration cannot pass the suite.
