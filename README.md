# Feijoa

Feijoa is a theorem prover under development in Lean 4, based on Cartesian cubical type theory. The intended system checks text files containing programs and proofs, and extracts executable code from checked definitions. The [system design](docs/design/README.md) describes the proposed language, kernel, extraction contract and proof of correctness.

The current prototype compiles unary Boolean programs with a checked Boolean path into standalone Lean functions. Its [implementation notes](PLAN.md) describe this fragment and the theorems already proved about it.

## Build and extract

Install [Elan](https://lean-lang.org/install/) and open a shell in the repository root. Elan reads `lean-toolchain` to select the pinned compiler. Lake ships with Lean.

```sh
lake build
lake test
lake exe feijoa extract
tests/extraction.sh
```

The example uses a path to compute Boolean negation. The extractor checks both path endpoints, runs the result on each possible input, and emits a function containing the two answers. The integration test compiles that source to a native executable in a temporary directory and runs it on both inputs. Running `lake exe feijoa` without arguments runs the original lambda-scope example.

## Write a program

Use the constructors from [Feijoa.Cubical](Feijoa/Cubical.lean) in a Lean file. In this identity program, `input` is the Boolean argument. The line claims that its value at either endpoint is that argument. The result reads the line at zero.

```lean
import Feijoa.Cubical
open Feijoa.Cubical

def identityProgram : Program where
  left := .input
  right := .input
  line := .input
  result := .pathApp 0 .zero

#eval identityProgram.emitLean
```

Run the file with `lake env lean YourProgram.lean` or open the project in VS Code with the Lean 4 extension. Changing `right` to `.lit true` makes `emitLean` return `rightMismatch`. The checker requires that boundary even though the result reads the other one.

The [Lean tests](FeijoaTests.lean) exercise dimension substitution, boundary errors, and all four unary Boolean functions. The kernel-checked theorems in the library relate symbolic reduction, checked endpoints, and the extracted table to the source evaluator.
