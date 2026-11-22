# Designing Feijoa

Feijoa should be a standalone theorem prover for a logic based on homotopy type theory (HoTT). Authors write text files containing programs and proofs in Feijoa's own language. A command-line binary checks those files and extracts executable code from selected definitions. Lean 4 is the initial implementation language and the language in which we will prove that the prover is correct.

These documents propose Cartesian cubical type theory as the computational account of HoTT. The initial strategy under consideration is to translate source proofs and definitions into a cubical model in Lean, then convert computational definitions to executable Lean. A caller of an exported function should be able to run it without a proof assistant. [Current state](../../README.md) · [Planning sequence](../../PLAN.md)

## The command-line contract

The proposed public commands take source files as input. Here `Library.fj` is an author's file and `Library.operation` is a definition in its checked environment.

```sh
feijoa check Library.fj
feijoa extract Library.fj --entry Library.operation --output operation
./operation < input.json
feijoa extract Library.fj --entry Library.operation --emit lean --output Operation.lean
```

`check` reads the file and its imports, checks every declaration, and exits successfully only for a complete, well-typed module graph. Errors identify the file, source location and failed judgment. `extract` runs the same check, validates the selected export interface, and builds a runnable artifact. Its launcher reads and writes data through a documented codec. The artifact can be moved to another directory and run without the Feijoa sources. The source-emission form gives a caller generated Lean code for linking into another program. The extension, option names and JSON interface are proposed conventions. [Current commands](../../README.md)

| Design | Question it answers |
| --- | --- |
| [A cubical model in Lean](model.md) | How could Lean validate translated definitions and proofs, and how would executable Lean relate to them? |
| [Cubical kernel](kernel.md) | Which terms constitute a proof, when do two terms compute to the same thing, and how can Lean check that decision? |
| [Language and proof development](language.md) | How do authors build, query and share proofs and programs without writing kernel syntax? |
| [Program extraction](extraction.md) | Which definitions can a caller execute, what can the compiler discard, and what guarantee covers the result? |
| [Correctness of the prover](correctness.md) | What does a successful check of a text file mean, and which Lean proofs connect that claim to the binary? |

## How the parts fit

The central interface is a **checked declaration in a versioned signature**. A declaration has a global name, universe parameters, an explicit type, and a body or a declared assumption. A signature records the declarations available when each body was checked. A library may export a theorem, a function, or both. The user designates the operations that need an executable representation.

| Proposed Lean component | Takes | Produces |
| --- | --- | --- |
| Core specification | Scoped syntax, a signature and local contexts | Declarative typing, equality and computation relations with which to state Lean theorems |
| Kernel | A checked signature and a fully explicit candidate declaration | An extended checked signature with evidence of derivability, or a diagnostic locating the failed judgment |
| Cubical interpretation | A checked declaration and the interpretation of its imports | A Lean object at the interpreted type, justified by the interpretation of its derivation |
| Front end | Source modules, checked imports and optional editor input | Candidate declarations for the kernel, or goals with local context |
| Extractor | A checked signature, an export name and a data interface | A runnable artifact or a reason the definition falls outside the backend's domain |

The signature lets the kernel run independently of the source language. A tactic, editor or future importer can submit the same candidate. The compiler consumes the accepted body, so there is one definition to verify and maintain. Source locations and user names travel alongside the terms for diagnostics.

## Extending the first fragment

After a file can be checked and an export compiled, library development needs imports, typed holes, dependent eliminators and structural recursion. The foundational extensions have different dependencies. Uniform composition needs computation laws for each type former. Glue and universes make it possible to construct paths from equivalences and then prove the univalence theorem. A first higher inductive type will test whether elimination, conversion and composition also compute on higher constructors.

For each extension, record which source rules Feijoa checks, which rules have a sound Lean interpretation, and which operations the backend can execute. The [project plan](../../PLAN.md) gives the first decisions, their dependencies and the evidence needed to select an implementation strategy.
