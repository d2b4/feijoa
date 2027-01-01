# Feijoa

Feijoa is an ongoing experiment in certified programming. We are investigating whether coding agents can build practical software at scale and produce machine-checked proofs that it meets its specifications.

We are developing a proof assistant for Cartesian cubical type theory, a program extractor, and a library of verified data structures, algorithms, and mathematical results. Coding agents extend the library as they use it, and the difficulties they encounter guide further work on the tools.

The [ledger example](#an-example) illustrates one kind of reuse. A single proof about account balances applies to any implementation of the library’s finite map interface. We have yet to establish how well agents can build on results like this as applications grow and their specifications change.

Feijoa supports univalence, function extensionality, and set quotients without additional axioms. Proofs of equality can carry computational content, which the extractor must preserve. For example, the [winding number calculation](#the-type-theory) uses univalence to associate one turn around the circle with the successor function on the integers.

Feijoa’s type checker and program extractor are written in Lean 4, with correctness proofs for the implementations themselves. The soundness proofs cover the full language, though the checker and extractor still [reject some valid programs](#limitations). There are no packaged releases.

## Building

On x86-64 Linux, you’ll need Git, Bash, curl, and Python 3. The build downloads pinned versions of Bazel and Lean and checks the proofs about Feijoa. Allow about 15 minutes on four cores for the first build.

```sh
git clone https://github.com/d2b4/feijoa.git
cd feijoa
bash scripts/bazel.sh build //:feijoa
```

## An example

[`Ledger.fj`](examples/finite_maps/Ledger.fj) processes transfers between accounts. A transfer succeeds if the payer has enough money. Otherwise, all balances stay the same.

The theorem `ledger_sum` says that no sequence of transfers creates or destroys money. Here `xs` lists the opening deposits and `ts` lists the transfers.

```text
theorem ledger_sum (xs : List (K * Nat)) (ts : List (Move K)) :
    sum_of (ledger D xs ts) = sum_of xs
```

A ledger that ignored every transfer would also preserve the total. That’s why the file proves a second theorem, `ledger_balance`. It compares the program with a simple specification in which a ledger is just a function from accounts to amounts. The two must agree on the balance of **every account**.

The program stores balances in a finite map `D` with keys of type `K`. Both proofs apply to any implementation of the [finite map interface](lib/Programs/FiniteMap.fj), including the library’s association list and hash map.

### Check the proof

```console
$ roots="--root lib --root examples/finite_maps"
$ .bazel/bin/bin/feijoa check $roots examples/finite_maps/Ledger.fj | grep ledger_sum
  theorem MapExamples.Ledger.ledger_sum (assumptions: [])
```

The empty list means that `ledger_sum` uses no Feijoa axioms. The [proofs about Feijoa itself](#what-is-proved) have their own assumptions in Lean.

### Run the ledger

The entry point `ledger_nat` selects the hash map and uses natural numbers as account IDs.

```text
def ledger_nat (xs : List (Nat * Nat)) (ts : List (Nat * (Nat * Nat))) : List (Nat * Nat) :=
  ledger (hash_map nat_keys nat_hash) xs ts
```

The first list opens accounts 1 and 2 with balances of 100 and 50. The second gives the transfers, each written as `[payer,[payee,amount]]`.

```console
$ .bazel/bin/bin/feijoa extract $roots examples/finite_maps/Ledger.fj \
    --entry MapExamples.Ledger.ledger_nat \
    --run '[[[1,100],[2,50]],[[1,[2,30]],[2,[3,500]]]]'
[[1,70],[2,80]]
```

Account 1 pays 30 to account 2. Account 2 now has 80, so its attempt to pay 500 to account 3 fails. The two balances still add up to 150.

## The type theory

[`LoopSpace.fj`](examples/surface/LoopSpace.fj) proves `Ω(S¹) ≃ ℤ`. In words, the type of loops based at a point on the circle is equivalent to the integers. The forward map sends each loop to its winding number.

The proof uses the fact that adding one is an equivalence on the integers. Univalence turns this equivalence into a path from the integer type to itself. The proof assigns that path to one turn around the circle. Now transport zero around a loop. Each forward turn adds one and each backward turn subtracts one.

The definition `windLoop2` computes the winding number of a loop that goes around twice. It takes no arguments, so pass `[]` to `--run`.

```console
$ .bazel/bin/bin/feijoa check --root lib examples/surface/LoopSpace.fj
$ .bazel/bin/bin/feijoa extract --root lib examples/surface/LoopSpace.fj \
    --entry Surface.LoopSpace.windLoop2 --run '[]'
{"inl":2}
```

The result is +2. The example represents nonnegative integers as `inl n` and negative integers as `inr n`, where `inr 0` stands for −1.

### Rules and models

Feijoa follows [Angiuli et al.](docs/bibliography.md#angiuli-et-al-2021) with diagonal cofibrations and no connections. It has predicative Tarski universes and declaration-level universe polymorphism. The [prelude](lib/Foundations/Prelude.fj) defines univalence (`ua`) using the primitive `Glue` type.

- Built-in types include functions, pairs, paths, `Empty`, `Unit`, `Bool`, `Nat`, sums, and lists.
- The four built-in higher inductive types are the circle, propositional truncation, set quotients, and pushouts.
- Feijoa also provides [Swan’s identity type](docs/bibliography.md#swan-2016). Its eliminator `J` computes judgmentally on reflexivity.

Composition at closed data types such as `Nat` reduces constructor by constructor, following [Cohen et al.](docs/bibliography.md#cohen-et-al-2018). There is no equality reflection.

One rule matters when interpreting theorems in ordinary spaces. Feijoa treats type formers as injective for judgmental equality. Feijoa’s model validates this rule, but known models in ordinary spaces do not. Transferring a theorem to spaces therefore takes a [further argument](docs/design/model.md#what-the-model-says-about-spaces).

## What is proved

| Guarantee | What the Lean proof establishes |
| --- | --- |
| [Soundness of file checking](docs/design/correctness.md#top-level-file-checking-theorems-verified-for-f1f6b) (`checkSurfaceFiles_sound`) | Every accepted declaration follows from the typing rules. The checked terms agree with the explicit parts of the parsed source, and the report lists every axiom each declaration uses. |
| [Consistency](docs/design/model.md) (`consistency`) | Without axioms, there is no closed proof of `Empty`. The proof uses a cubical PER model built in Lean. |
| [Adequacy](docs/design/model.md) (`adequacy_obs`) | Without axioms, every closed, well-typed term of a first-order data type evaluates to a value. |
| [Extraction](docs/design/extraction.md#the-extraction-correctness-theorems-feijoaauditlean-propext-quotsound) (`extractWith_sound`) | For every first-order input, the extracted `CoreIR` program returns the same value as the checked definition. |

First-order data types are `Unit`, `Bool`, `Nat`, and pairs, sums, and lists built from them. General normalization remains unproved.

The Lean proofs use `propext` and `Quot.sound`. The file checker’s `String` interface also brings in `Classical.choice` through Lean’s library. The build checks the theorem statements and their axiom dependencies against [`Feijoa/Audit.lean`](Feijoa/Audit.lean).

### What you still have to trust

You rely on Lean’s kernel, compiler, and runtime, the code that reads files and prints reports, and the specification itself. The specification includes the typing rules, the parser that defines the syntax, and the relation between source and core terms. The [rule sheet](docs/design/rule-sheet.md) presents the rules in mathematical notation and compares them with the literature.

The unverified elaborator fills in implicit arguments and runs tactics. A verified validator compares the result with the source, but it allows any well-typed choice for an argument you omit. If that choice affects the meaning of your theorem, inspect the checked term with `feijoa check --emit-core`. The printer is [partly verified](docs/design/correctness.md#remaining-trusted-computing-base-tcb).

## Extraction

The extractor evaluates cubical operations at compile time, erases proofs, and produces a program in a small typed language called `CoreIR`. The program’s inputs and outputs must be first-order data. Its implementation can use higher-order functions, polymorphism, quotients, and univalence.

For instance, the extractor can compute the winding number of the fixed loop above. If a transport or composition still depends on runtime input after simplification, extraction fails and the error names the definition. If extraction erases a proof argument, the output warns that the caller must satisfy a precondition.

The [extraction guide](docs/design/extraction.md) describes two ways to run a program.

- **With `--run`**, Feijoa evaluates `CoreIR` directly. The extraction proof covers this evaluation.
- **Without `--run`**, Feijoa writes a standalone Lean program for native compilation. You also rely on the code printer and the Lean and C compilers.

In a [native benchmark](docs/experiments/m12-10-finite-maps.md#times), the ledger’s hash map took 0.63 seconds to insert and look up a million entries. Lean’s `Std.HashMap` took 0.27 seconds on the same machine.

## The library

The [library](lib/README.md) contains more than 200 modules, most ported from [Quince](https://github.com/d2b4/quince), a Rocq library built on Coq-HoTT. No declaration uses a Feijoa axiom. Results that need excluded middle take it as an explicit hypothesis.

- **Analysis.** The library constructs the [Dedekind reals](docs/experiments/m12-7-constructive-reals.md) without excluded middle and proves that they form an Archimedean ordered field with limits of Cauchy approximations. [`SqrtTwo.fj`](examples/surface/SqrtTwo.fj) computes digits of √2 from its Dedekind cut with a proved error bound. [Classical results](docs/experiments/m12-11-series-derivatives-exponential.md) include the mean value theorem and the derivative of the exponential function.
- **Topology and algebra.** The library uses filters to define limits in [topological and metric spaces](docs/experiments/m12-15-topology-metric-spaces.md) and proves that closed intervals in the reals are compact. Other topics include [modules and matrices](docs/experiments/m12-13-modules-matrices.md), order theory, primes, and homotopy groups.
- **Certified programs.** Examples include [finite maps](examples/finite_maps/README.md), ordered maps, queues, and [checkers](examples/checkers/README.md) for [SAT solver results and other certificates](docs/experiments/m12-16-checkers.md). Modeling this repository’s [review protocol](examples/review_protocol/README.md) exposed a deadlock in an earlier version. Under stated assumptions, the current model proves that every change eventually lands.

## Related systems

Feijoa combines computational univalence, a verified type checker, and verified extraction. The [project’s literature search](docs/vision.md#why-build-a-new-system) found no other system with all three as of December 27, 2026.

- [Cubical Agda](docs/bibliography.md#cubical-agda) supports computational univalence and user-defined higher inductive types. It has no verified checker or extractor.
- [MetaRocq](docs/bibliography.md#metarocq) verifies a checker for much of Rocq and supports [verified extraction to OCaml](docs/bibliography.md#forster-sozeau-and-tabareau-2024). In Coq-HoTT, univalence is an axiom. Transport along it does not compute, and programs that depend on it fall outside the extraction theorem.
- [Lean4Lean](docs/bibliography.md#lean4lean) and [con-leche](docs/bibliography.md#con-leche) study Lean’s foundations. Lean’s built-in equality is proof-irrelevant, which rules out univalence for that equality.

## Limitations

- **Type definitions.** You can’t declare new inductive or higher inductive types. Feijoa provides propositional truncation, and you can define set truncation using quotients. General n-truncation is unavailable.
- **Checking.** The kernel, elaborator, and extractor can reject valid input. Completeness of the kernel’s conversion test remains open. Compositions through nested `Glue` types can be [slow to check](docs/capability-map.md#4-open-defects).
- **Resource limits.** `--fuel` limits recursion depth. The kernel reports exhaustion separately from type errors. Use `--timeout-ms` to limit elapsed time.
- **Imports.** `feijoa check` rechecks every import from source. Most files in `examples/` take under a second to check. Checking all of `lib/` takes about 90 seconds.
- **Program cost.** Extracted programs are pure functions on first-order data. You can [prove a bound on the number of steps](docs/guide.md#proving-what-a-program-costs). A step bound alone gives no guarantee about elapsed time.

## Development

AI agents write most of Feijoa’s code, proofs, and documentation. Two other agents review each change before it merges. Run `bash scripts/verify.sh` for the full test suite and verification checks. [Governance](docs/governance.md) explains how the project makes decisions.

When reviewing the [theorem statements](Feijoa/Audit.lean), ask what could go wrong even if every proof checks. In the ledger, for instance, a payment could go to the wrong account and still preserve the total.

The [interactive tools](docs/guide.md#2-interactive-proof-authoring-lsp-warm-cli-daemon--mcp) include an LSP server, a command-line client, and an MCP server. Feijoa provides these tools for coding agents and has no editor plugin.

## Documentation

| Goal | Where to start |
| --- | --- |
| Write a program or proof | [Guide](docs/guide.md), [library conventions](lib/README.md) |
| Evaluate the guarantees | [Specification](docs/design/specification.md), [correctness](docs/design/correctness.md), [model](docs/design/model.md) |
| Study the theory | [Rule sheet](docs/design/rule-sheet.md), [bibliography](docs/bibliography.md), [terminology](docs/terminology.md) |
| Understand the implementation | [How Feijoa works](docs/design/how-it-works.md), [design documents](docs/design/README.md) |
| Check current capabilities and plans | [Capability map](docs/capability-map.md), [plan](PLAN.md), [vision](docs/vision.md) |
| Trace a design decision | [Decision records](docs/decisions.md), [prototype reports](docs/pocs.md), [research log](docs/research-log.md) |
| Contribute to Feijoa | [AGENTS.md](AGENTS.md), [testing](docs/testing.md) |

## License

Feijoa uses the [MIT license](LICENSE). Much of `lib/` is ported from Quince, which adapts parts of Coq-HoTT, UniMath and agda-unimath. Those files retain their original licenses, as listed in [NOTICE](NOTICE).

Standalone programs generated by `feijoa extract` include Feijoa’s runtime code. Include the text of `LICENSE` when you redistribute them.
