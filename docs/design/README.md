# Designing Feijoa

Feijoa should be a standalone theorem prover for a logic based on homotopy type theory (HoTT). Authors write text files containing programs and proofs in Feijoa's own language. A command-line binary checks those files and extracts executable code from selected definitions. Lean 4 is the initial implementation language and the language in which we will prove that the prover is correct.

These documents propose Cartesian cubical type theory as the computational account of HoTT. Authors can use paths and equivalences in both programs and proofs. A caller of an exported function should be able to run it without a proof assistant. Today's executable covers a small Boolean fragment. [Current implementation](../../README.md)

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
| [Cubical kernel](kernel.md) | Which terms constitute a proof, when do two terms compute to the same thing, and how can Lean check that decision? |
| [Language and proof development](language.md) | How do authors build, query and share proofs and programs without writing kernel syntax? |
| [Program extraction](extraction.md) | Which definitions can a caller execute, what can the compiler discard, and what guarantee covers the result? |
| [Correctness of the prover](correctness.md) | What does a successful check of a text file mean, and which Lean proofs connect that claim to the binary? |

## How the parts fit

The central interface is a **checked declaration in a versioned signature**. A declaration has a global name, universe parameters, an explicit type, and a body or a declared assumption. A signature records the declarations available when each body was checked. A library may export a theorem, a function, or both. The user designates the operations that need an executable representation.

| Proposed Lean component | Takes | Produces |
| --- | --- | --- |
| Core specification | Scoped syntax, a signature and local contexts | Declarative typing, equality and computation relations with which to state Lean theorems |
| Kernel | A checked signature and a fully explicit candidate declaration | An extended checked signature, or a diagnostic locating the failed judgment |
| Front end | Source modules, checked imports and optional editor input | Candidate declarations for the kernel, or goals with local context |
| Extractor | A checked signature, an export name and a data interface | A runnable artifact or a reason the definition falls outside the backend's domain |

The signature lets the kernel run independently of the source language. A tactic, editor or future importer can submit the same candidate. The compiler consumes the accepted body, so there is one definition to verify and maintain. Source locations and user names travel alongside the terms for diagnostics.

## Implementation order

| Stage | Deliverable | Evidence required to move on |
| --- | --- | --- |
| 1. Check a source file with a proved kernel | Implement an annotated text language and checker for a fragment with a ground type, dependent functions, pairs and dependent paths. Define both kinds of substitution and Cartesian face entailment. | Run the check command on valid and invalid files. Prove substitution laws and checker soundness against independent judgments. Track exactly how far the proof extends into the text front end. |
| 2. Make libraries usable | Add imports, typed holes, built-in data eliminators and structurally recursive definitions. Give closed data a reference evaluator and a file-to-executable export command. | Recheck a multi-module library from its source and explicit core. Prove the source acceptance contract for the supported annotated language. Build an artifact and run it on inputs supplied after the build. |
| 3. Compute with higher structure | Specify uniform composition, its action at each supported type, a predicative universe hierarchy and Glue. Define equivalences, transport along a universe path, and univalence in the object language as far as the rules allow. | Establish the conversion algorithm's domain, overlap and substitution laws, and the computation of transport induced by an equivalence. Establish the univalence theorem separately from the existence of an equivalence-to-path operation. |
| 4. Compile verified libraries | Give the intermediate language a semantics, lower an explicit fragment of checked terms, and connect its results to source evaluation. | Prove preservation of observable data for arbitrary representable inputs in that fragment. Compare source, intermediate and native execution through the public data interface. |
| 5. Extend the theory and tools | Add a first higher inductive type, then consider schemes for user-defined inductive families and higher inductives. Extend proof automation and interactive tooling through the declaration interface. | For each new former, specify elimination, its computation on every constructor, composition and conversion. Record which libraries can use it and which backends can execute it. |

Stage 1 can ship as a path fragment before it supports arbitrary transport. At stage 2 the front end and evaluator can develop against the same kernel. Work on compilation can also proceed there for ordinary data while the rules for Glue and universes develop. Full decidable conversion, a general higher inductive schema, and automatic proof erasure each need their own argument before becoming a language promise.

The first implementation task is to fix the representation of contexts and substitutions and write the judgments for one declaration under a face assumption. Build the first file checker around that interface and prove its acceptance theorem before extending the language.
