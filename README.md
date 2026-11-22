# Feijoa

Feijoa is a theorem prover under development in Lean 4. The goal is to write a functional program, prove a property of it, and extract an executable from the same definition. The first executable checks whether every variable in a sample lambda term has a binder.

## Build and run

Install [Elan](https://lean-lang.org/install/) once and open a new shell in the repository root.

```sh
lean --version
lake build
lake test
lake exe feijoa
```

Elan reads `lean-toolchain` and installs the pinned Lean release on first use. Lake ships with Lean. The executable prints `λx. x is closed: true`. To develop interactively, open this directory in VS Code with the Lean 4 extension.

The library in [Feijoa.lean](Feijoa.lean) defines terms and checks variable scope. [Main.lean](Main.lean) runs the example, and [FeijoaTests.lean](FeijoaTests.lean) checks terms with bound and free variables. The [implementation plan](PLAN.md) describes the kernel, proof language, and extraction milestones.
