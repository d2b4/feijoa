# Extracting programs from a cubical theory

An export names a checked definition and specifies which inputs and outputs an external caller can observe. The compiler must preserve those observations for every representable input. Inside the definition, the author can use dependent types, abstractions and proofs. An externally visible result can depend on transport along a path, including one constructed from an equivalence between types. That dependence constrains what the compiler may erase.

## The export contract

Start with pure functions between closed data types. Define a representation for each exported type, beginning with booleans, unbounded natural numbers, finite sums and products as they enter the core. Add lists by encoding their constructors recursively. A function may consume a different input on each call, including values larger than any available at compile time. Polymorphic and higher-order library functions may appear internally. Instantiate their parameters at an export with a concrete interface.

An export records the entry declaration, checked dependency identities, argument and result representations, and backend version. Define encoding and decoding in Lean and prove a round trip on valid data. Specify tags, field order and the treatment of malformed inputs at the host boundary. An exported natural number retains its mathematical range. A machine-word specialization requires a stated bound and a proof or a checked conversion. Start with a callable Lean function and a thin host adapter. I/O, allocation failures and foreign library behavior belong to the adapter's contract.

| Source construct | What the extractor needs to establish |
| --- | --- |
| A function with a separate correctness theorem | Export the function directly. A caller can inspect the theorem's type, assumptions and exact reference to the checked function. |
| A dependent pair `Σ x : A, B x` | A checked projection can expose the witness alone. Exporting the whole pair requires a representation for each observable field, including any dependence of the second on the first. |
| A path or an equivalence | Preserve operations that consume it to compute data. Transport along a universe path may apply a nonidentity equivalence even when the source and destination types coincide. |
| An abstract operation or assumption | Traverse the dependencies of the entry's type and body. Require a checked body for each referenced definition and evaluator support for the primitives in use. An opaque definition can run if the exporter has its checked implementation. Report the dependency chain to any missing body. A proved relevance analysis can later narrow this requirement. |

A theorem may depend on classical assumptions and remain usable as a theorem with those assumptions. If an exported function chooses a witness by such an assumption, the initial backend reports the missing computational implementation. A separately proved theorem about an assumption-free function can be listed alongside the export with its own assumptions. This keeps the runtime guarantee and the mathematical claim individually inspectable.

## First backend

Package the entry and its checked dependencies with a Lean implementation of the object language's evaluator. Generate a wrapper that encodes the caller's input, applies the checked definition, evaluates to a data value, and decodes the result. This produces a reusable executable implementation without solving general erasure or ahead-of-time specialization. Its costs are the bundled evaluator and interpretation at runtime.

Define the source evaluation relation independently of that executable evaluator. Begin with a fragment that computes on ordinary inductive data by structural recursion. Admit a cubical operation to the backend when the evaluator implements its type-directed computation and can justify returning canonical data at the export boundary. A checked library can be larger than this executable fragment. Report an unsupported term or opaque dependency before publishing the artifact. A reference interpreter that stops at a resource limit returns a distinct execution error. A claim of total extraction requires a termination argument over the supported fragment.

## Compiling away the evaluator

Introduce a typed intermediate language in Lean with algebraic data, functions, let bindings, case analysis and structural recursion. Give it an evaluator and a typing relation. Translate the entry at symbolic inputs. Reduce computations determined by the checked program, and emit residual code for decisions and recursion that depend on future input. Preserve let sharing so a large computation used twice can run once. Bind or specialize internal type parameters as required by the representation.

Proof erasure is a correctness result for a particular translation. An object-level proof that a type is a proposition expresses a fact about paths between its inhabitants. It does not supply a compiler rule for deleting all uses of those inhabitants. Begin with reductions already justified in the source theory, such as projection from a constructed pair. To drop a field or argument more generally, show that all its well-typed instantiations yield related observable results in each permitted elimination context. Keep live transport and composition until source computation, a proved translation, or an explicit runtime operation accounts for them. An unsupported residual operation is an export diagnostic.

Emit Lean from the intermediate language first and use the pinned Lean toolchain for native execution. Codecs, emission, and the host compiler and runtime remain part of the executable trust boundary until separately justified. Additional native or WebAssembly backends can share the intermediate language and must validate their own lowering and representations.

## The correctness claim

For a closed checked export `f : A → B`, let `R_A` and `R_B` relate source data to runtime values. Specify these relations by constructor and prove that the codecs implement them. Write the compiler's intended theorem before optimizing any pass.

> If compilation of an admitted export succeeds and a runtime input represents a source value of `A`, evaluating the source application and running the compiled intermediate program both terminate with results related by `R_B`.

The theorem quantifies over inputs supplied *after* compilation. Prove it for the pure semantics, with sufficient resources, and identify the lemmas that establish source termination and target termination. A simulation that assumes both executions finish would permit a compiler that loops on valid inputs. To transfer a source-level postcondition to a host value, also show it respects the representation relation. Claims about time, memory, I/O or foreign code require additional specifications.

Use the same contract at each development stage. For the reference backend prove its evaluator returns a value related to source evaluation. For compiled code prove the translation preserves the relation into the intermediate language, then state precisely how far the argument reaches into emission and native execution. Differential tests can compare source, intermediate and native results on recursive data, witness-producing terms and path-dependent computations. Negative tests should cover an unsupported interface, an assumption reached through an opaque dependency, and a backend missing the rule for a live transport. Report formal results separately from those executable checks.
