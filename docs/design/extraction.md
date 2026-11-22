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
| An abstract operation or assumption | Traverse the dependencies of the entry's type and body. Require a checked body for each referenced definition and executable support for the primitives in use. An opaque definition can run if the exporter has its checked implementation. Report the dependency chain to any missing body. A proved relevance analysis can later narrow this requirement. |

A theorem may depend on classical assumptions and remain usable as a theorem with those assumptions. If an exported function chooses a witness by such an assumption, the initial backend reports the missing computational implementation. A separately proved theorem about an assumption-free function can be listed alongside the export with its own assumptions. This keeps the runtime guarantee and the mathematical claim individually inspectable.

## First backend to investigate

Lower a checked definition to an executable subset of Lean. For the first fragment, map data constructors, eliminators, and structural recursion to their Lean counterparts. Produce a callable definition and an agreement proof that refers to that very definition and the entry's interpretation in the cubical model. Compile the checked Lean definition and its dependencies with the pinned toolchain. A successful native build exercises code generation. The agreement proof accounts for the mathematical result. [Model and translation design](model.md)

Keep a source evaluator as a reference for testing and as an alternative backend. Packaging an entry with such an evaluator could deliver a runnable artifact for operations that are expensive to translate directly, at the cost of interpretation on each call. This route needs the same termination and agreement argument for the supported fragment. If neither backend implements a live operation, extraction reports its location and the dependency through which it was reached.

## Extending the compiler

Introduce a typed intermediate language in Lean with algebraic data, functions, let bindings, case analysis and structural recursion. Give it an evaluator and a typing relation. Translate the entry at symbolic inputs. Reduce computations determined by the checked program, and emit residual code for decisions and recursion that depend on future input. Preserve let sharing so a large computation used twice can run once. Bind or specialize internal type parameters as required by the representation.

Proof erasure is a correctness result for a particular translation. An object-level proof that a type is a proposition expresses a fact about paths between its inhabitants. It does not supply a compiler rule for deleting all uses of those inhabitants. Begin with reductions already justified in the source theory, such as projection from a constructed pair. To drop a field or argument more generally, show that all its well-typed instantiations yield related observable results in each permitted elimination context. Keep live transport and composition until source computation, a proved translation, or an explicit runtime operation accounts for them. An unsupported residual operation is an export diagnostic.

Emit Lean from the intermediate language first and use the pinned Lean toolchain for native execution. Codecs, emission, and the host compiler and runtime remain part of the executable trust boundary until separately justified. Additional native or WebAssembly backends can share the intermediate language and must validate their own lowering and representations.

## The correctness claim

For a closed checked export `f : A → B`, let `R_A` and `R_B` relate source data to runtime values. Specify these relations by constructor and prove that the codecs implement them. Write the compiler's intended theorem before optimizing any pass.

> If compilation of an admitted export succeeds and a runtime input represents a source value of `A`, evaluating the source application and running the target function both terminate with results related by `R_B`.

The theorem quantifies over inputs supplied *after* compilation. Prove it for the pure semantics, with sufficient resources, and identify the lemmas that establish source termination and target termination. A simulation that assumes both executions finish would permit a compiler that loops on valid inputs. To transfer a source-level postcondition to a host value, also show it respects the representation relation. Claims about time, memory, I/O or foreign code require additional specifications.

For direct translation to Lean, prove the target function agrees with the model's interpretation. To obtain the stated source-execution theorem, show that a closed source computation evaluates to a canonical result with that interpretation, and that the representation distinguishes the observable constructors and their fields. Otherwise agreement in a coarse model could hide a wrong answer. A later intermediate language needs a preservation theorem for its lowering passes. Compare source, target Lean and native outputs on recursive data and path-dependent computations. Include failures for an unsupported interface, a missing dependency and a live transport with no executable rule.
