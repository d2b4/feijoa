# Planning Feijoa

The product is a file checker for programs and proofs in a HoTT-based language, together with an extractor for verified programs. The immediate planning question is whether a Lean model of Cartesian cubical type theory can serve both as the meaning of a checked declaration and as the specification for its executable implementation. We propose investigating that route first. [Project vision and current state](README.md) · [Model and translation design](docs/design/model.md)

## Starting point

We have a working Lean build, a binary, a small expression language with dimension variables, and machine-checked proofs about its evaluator and Boolean extractor. We also have designs for the full system's kernel, front end, file-level correctness theorem and extraction contract. The prototype takes its input from Lean constructors. The first architectural milestone is a Feijoa file whose declarations can be traced through checking, interpretation and export. [Prototype record](docs/prototype.md) · [System design](docs/design/README.md)

## How to divide the work

| Part | Design it owns | What the next part can rely on |
| --- | --- | --- |
| Object theory | Specify contexts, substitution, typing, judgmental equality and computation for a named fragment. Identify exactly which rules are taken from Loquat or the Cartesian literature. | A statement of what constitutes a Feijoa derivation, independent of any particular implementation. |
| Cubical model in Lean | Give types and terms an interpretation over cubes. Define restriction, dependent paths and the laws each supported operation must satisfy. | A Lean type for a translated statement and a construction interpreting each permitted proof rule. |
| Source translation and checking | Define annotated text syntax, name resolution and translation of statements, definitions and proof bodies. Retain the explicit core term and evidence of its typing. | A checked declaration tied to a source location and its assumptions, together with its interpretation in the model. |
| Correctness of the prover | Relate the actual file checker's success to the grammar, elaboration and cubical judgments. Prove that interpretation respects those judgments. | A precise account of what Lean has verified about the submitted file and which assumptions the author used. |
| Executable code | Select exports with concrete data representations. Translate their computational content to executable Lean and prove agreement with the model at that interface. | A callable function or binary, its input and output contract, and the scope of the preservation proof. |

The model and file front end can be designed against the same judgments. The extractor needs the model's notion of observable data and the checked definition's structure. It can start on ordinary recursive data while the theory work proceeds on composition, universes and univalence.

## Next planning and design work

1. **Write the first rule sheet.** Choose an annotated fragment with separate dimension and term binders, a ground data type, dependent functions and dependent paths. For each former, write formation, introduction, elimination, conversion and substitution rules. State how a face restriction changes a judgment. Mark which operations need general composition in the following fragment. The result should be specific enough for two implementations to agree on a disputed conversion.
2. **Design one concrete model of those rules.** Specify the Lean types for a cube substitution, context, dependent family, term and restriction. Work through path abstraction and application in a generic dimension. Identify which laws compute by Lean reduction and which require a Lean proof. The outcome is a choice of representation with the outstanding obligations recorded. [Model proposal](docs/design/model.md)
3. **Specify the translator's evidence and the file theorem.** Give the grammar for one module, the checked output for a declaration, and the Lean proposition connecting that output to the statement actually present in the file. Trace an open dependent declaration through the interfaces. Show where an invalid boundary or a translator that changes the stated theorem would be caught. [Language design](docs/design/language.md) · [Correctness design](docs/design/correctness.md)
4. **Define the first executable subset.** Add natural numbers and structural recursion to the planned export fragment. Write its target grammar, the representation of data, and the agreement theorem for inputs of arbitrary size. Decide how to explain a checkable declaration whose live computation the backend cannot yet translate. [Extraction design](docs/design/extraction.md)
5. **Use the first implementation to decide the architecture.** Once these contracts are written, build a small model, translator and exporter for the selected rules. Require evidence from each boundary below before committing the wider prover to this route.

| Question for that implementation | Evidence for the decision |
| --- | --- |
| Can the model express open cubical computation? | Restrict an open dependent path along a dimension substitution, including a diagonal. Prove the substitution and endpoint equations in Lean. |
| Does checking preserve the author's claim? | Check files containing both definitions and proofs. Produce a Feijoa derivation and its Lean interpretation. Reject a malformed proof and a false boundary, with the source location. |
| Can checked mathematics run as ordinary code? | Translate a structurally recursive export to a Lean function. Prove its result agrees with the interpreted declaration on every representable input. Compile it and run it on inputs supplied after the build. |

If the model expresses the rules but its general objects have no useful executable representation, retain it as a specification and compile the checked syntax with a separate correctness proof. If conversion in the model identifies more terms than Feijoa's rules permit, use an explicit conversion checker that produces derivations. Both choices preserve the file and export contracts. Record the choice and supporting evidence before expanding to full Kan composition, Glue, univalent universes or higher inductive types.
