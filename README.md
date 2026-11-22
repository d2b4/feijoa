# Feijoa

## Vision

An author should be able to write a program and its proof together in a Feijoa text file, check the file with a command-line tool, and extract an executable from the very definition the proof concerns. Feijoa's logic will be based on homotopy type theory, with Cartesian cubical type theory giving computational meaning to paths and transport. Lean 4 will host the first implementation and the proof of the prover's correctness.

A successful check should mean that every theorem in the file follows from its stated assumptions. A successful export should preserve the result of the checked program on every supported input. Our first strategy to investigate is to model the cubical rules in Lean, translate Feijoa declarations into objects and proofs in that model, and lower executable definitions to a computational subset of Lean. [Project plan](PLAN.md) · [Lean model and translation proposal](docs/design/model.md) · [System design](docs/design/README.md)

## Where the project stands

The repository builds a Lean 4.36.0 library and a `feijoa` binary. The binary runs a lambda-term scope check or emits Lean code for a built-in Boolean program. Authors can construct other programs in this fragment using the Lean library. The toolchain, build and tests are in place. [Pinned toolchain](lean-toolchain) · [CLI entry point](Main.lean)

Lean proofs cover symbolic reduction, both boundaries of a declared Boolean path, and agreement between the extracted function table and the source evaluator for every Boolean input. A separate native test compiles the emitted code and runs it. Checking Feijoa text files, modeling general cubical judgments, proving file-level soundness, and extracting programs over unbounded data are design work ahead. [Prototype notes](docs/prototype.md) · [Proofs](Feijoa/Cubical.lean) · [Native test](tests/extraction.sh)

## Build and extract

Install [Elan](https://lean-lang.org/install/) and open a shell in the repository root. Elan reads `lean-toolchain` to select the pinned compiler. Lake ships with Lean.

```sh
lake build
lake test
lake exe feijoa extract
tests/extraction.sh
```

The example uses a path to compute Boolean negation. The extractor checks both path endpoints, runs the result on each possible input, and emits a function containing the two answers. The integration test compiles that source to a native executable in a temporary directory and runs it on both inputs. Running `lake exe feijoa` without arguments runs the original lambda-scope example.

## Use the prototype library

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

The [Lean tests](FeijoaTests.lean) exercise dimension substitution, boundary errors, and all four unary Boolean functions.
