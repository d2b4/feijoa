# Feijoa

Feijoa is a proof assistant for Cartesian cubical type theory with a verified type checker and a verified program extractor. Both are written in Lean 4, and the proofs of their correctness are about the Lean code that is compiled and run. Univalence, function extensionality and set quotients hold without axioms, and definitions that use them still compute.

It is meant for programs whose correctness matters enough to prove, and for people who want to know exactly what such a proof rests on.

This is a research system. The soundness proofs cover the whole language, but there are no packaged releases, and some correct programs are still refused ([limitations](#limitations)).

## An example

[`Ledger.fj`](examples/finite_maps/Ledger.fj) keeps account balances in a finite map and processes transfers. It is an ordinary program with a proof, and uses little of the cubical theory. For an example that does, see `LoopSpace.fj` [below](#the-type-theory).

The file is written for any key type `K` and any implementation `D` of the [finite map interface](lib/Programs/FiniteMap.fj). A move has type `K * (K * Nat)`: the payer, the payee and the amount.

```text
def transfer (t : Move K) (m : D.Map Nat) : D.Map Nat :=
  match nat_leqb (snd (snd t)) (balance D (fst t) m) with
  | true => adjust D (fst (snd t)) (fun v => add (snd (snd t)) v)
               (adjust D (fst t) (fun v => sub v (snd (snd t))) m)
  | false => m
  end
```

A transfer that the payer cannot cover changes nothing. The file proves that the balances agree with a specification in which a ledger is just a function from accounts to amounts, and that no sequence of transfers creates or destroys money:

```text
theorem ledger_sum (xs : List (K * Nat)) (ts : List (Move K)) :
    sum_of (ledger D xs ts) = sum_of xs
```

The theorem holds for the association list and the hash map in the library, and for any other implementation of the interface. After [building Feijoa](#building), check the file. The report lists the axioms behind each declaration, and here there are none:

```console
$ roots="--root lib --root examples/finite_maps"
$ .bazel/bin/bin/feijoa check $roots examples/finite_maps/Ledger.fj | grep ledger_sum
  theorem MapExamples.Ledger.ledger_sum (assumptions: [])
```

To run it, open account 1 with 100 and account 2 with 50, pay 30 from 1 to 2, and then try to pay 500 from 2 to 3. The last transfer is refused:

```console
$ .bazel/bin/bin/feijoa extract $roots examples/finite_maps/Ledger.fj \
    --entry MapExamples.Ledger.ledger_nat \
    --run '[[[1,100],[2,50]],[[1,[2,30]],[2,[3,500]]]]'
[[1,70],[2,80]]
```

Compiled to native code, the verified hash map writes and looks up a million entries in 0.63 s. Lean's own `Std.HashMap` takes 0.27 s on the same machine ([measurements](docs/experiments/m12-10-finite-maps.md#times)).

## What is proved

| Theorem | What it says |
| --- | --- |
| [`checkSurfaceFiles_sound`](docs/design/correctness.md#top-level-file-checking-theorems-verified-for-f1f6b) | If the checker accepts a set of source files, every declaration in them is derivable in the rules of the type theory, the checked core terms match the parsed source, and the report omits no axiom that a declaration uses. |
| [`consistency`](docs/design/model.md) | Without axioms, the type theory has no closed proof of `Empty`. The proof is a cubical PER model built in Lean. |
| [`adequacy_obs`](docs/design/model.md) | Without axioms, every closed term whose type is built from natural numbers, Booleans, the unit type, pairs, sums and lists evaluates to a value. |
| [`extractWith_sound`](docs/design/extraction.md#the-extraction-correctness-theorems-feijoaauditlean-propext-quotsound) | On every first-order input, an extracted function returns the value of its source definition. |

These proofs use Lean's axioms `propext` and `Quot.sound`. Theorems that mention Lean's `String` also use `Classical.choice`, through Lean's own library. The statements and their axioms are pinned in [`Feijoa/Audit.lean`](Feijoa/Audit.lean), and a change to either fails the build.

What remains to be trusted is Lean (its kernel, compiler and runtime), the code that reads files and prints reports, and the specification. The specification consists of the typing rules, the parser, which defines the syntax, and the relation that says when a core term matches its source. The [rule sheet](docs/design/rule-sheet.md) states the rules in ordinary notation and compares them with the literature.

The elaborator, which fills in implicit arguments and runs tactics, is not verified. A verified validator compares its output with the source, but it accepts any well-typed term for an argument that the source leaves out. If the meaning of a statement depends on such an argument, read the elaborated term with `feijoa check --emit-core`, whose printer is only partly verified. [Correctness](docs/design/correctness.md#remaining-trusted-computing-base-tcb) covers the trusted base in full.

Normalization is not proved, and neither is completeness of the kernel's conversion test. The kernel runs under a bound on recursion depth (`--fuel`). When it reaches the bound it reports that, and not a type error.

## The type theory

The rules follow [Angiuli et al.](docs/bibliography.md#angiuli-et-al-2021), with diagonal cofibrations and no connections. Universes are predicative and à la Tarski, with declaration-level universe polymorphism. `Glue` is primitive and `ua` is defined in the [prelude](lib/Foundations/Prelude.fj). The built-in types are functions, pairs and paths, `Empty`, `Unit`, `Bool`, `Nat`, sums and lists, and four higher inductive types: the circle, propositional truncation, set quotients and pushouts. [Swan's identity type](docs/bibliography.md#swan-2016) is available beside path types, and its `J` computes judgmentally on reflexivity.

Two choices matter if you want to use Feijoa for homotopy theory. First, composition at closed data types such as `Nat` reduces constructor by constructor, following [Cohen et al.](docs/bibliography.md#cohen-et-al-2018), with no equality reflection. Second, injectivity of type formers is a rule of judgmental equality. Our model validates that rule, but the known models in ordinary spaces do not, so carrying a theorem checked here over to spaces needs a further argument ([discussion](docs/design/model.md#what-the-model-says-about-spaces)).

[`LoopSpace.fj`](examples/surface/LoopSpace.fj) proves `Ω(S¹) ≃ ℤ`. The winding number of a given loop can then be extracted and run.

## Extraction

The extractor evaluates the cubical part of a definition at compile time, erases proofs, and produces a program in a small typed language called `CoreIR`. An exported function must take and return first-order data, built from `Unit`, `Bool`, `Nat`, pairs, sums and lists. Its body may use higher-order and polymorphic functions, quotients and univalence.

If a transport or composition still depends on run-time input after that evaluation, the extractor refuses the program with an error that names the definition. If the exported function takes a proof as an argument, the proof is erased, and the output records that the caller is responsible for it.

`--run` evaluates the `CoreIR` program inside `feijoa`, and the correctness theorem covers it. Without `--run`, `feijoa extract` writes a standalone Lean program for native compilation, which adds the code printer and the Lean and C compilers to the trusted base. [Extraction](docs/design/extraction.md) describes both routes.

## The library

[`lib/`](lib/README.md) has more than 200 modules, most of them ported from [Quince](https://github.com/d2b4/quince), a Rocq library built on Coq-HoTT. No declaration uses an axiom. Results that need excluded middle take it as an explicit hypothesis.

The largest part is number systems and analysis. The Dedekind reals are constructed without excluded middle and shown to be an Archimedean ordered field with limits of Cauchy approximations ([report](docs/experiments/m12-7-constructive-reals.md)). The classical results include the extreme value and mean value theorems, convergence of power series, and the derivative of the exponential function ([report](docs/experiments/m12-11-series-derivatives-exponential.md)). Power series can be differentiated term by term, and the logarithm, square root and real powers are there with their laws, as is Young's inequality ([report](docs/experiments/m12-17-power-series-logarithm-convexity.md)). Topological and metric spaces are defined with filters as the common notion of limit, and the closed intervals of the reals are proved compact ([report](docs/experiments/m12-15-topology-metric-spaces.md)). There is also algebra from monoids to ordered fields, with modules, matrices and inner products ([report](docs/experiments/m12-13-modules-matrices.md)), order theory with fixed points, finite types and sums, primes, and homotopy groups with `π₁(S¹) ≅ ℤ`.

The part for certified programs is newer and has finite maps, maps that keep their keys in order, queues, message formats, services that answer requests on bytes, and [checkers](examples/checkers/README.md) for the answers of other programs, such as SAT solvers ([report](docs/experiments/m12-16-checkers.md)). Among the examples, [`SqrtTwo.fj`](examples/surface/SqrtTwo.fj) computes digits of √2 from its Dedekind cut, with a proved error bound. The [review protocol](examples/review_protocol/README.md) is a model of the rules by which changes to this repository are approved. It proves that every change eventually lands, under stated assumptions, and it found a deadlock in an earlier version of the rules.

## Related systems

[Cubical Agda](docs/bibliography.md#cubical-agda) is the mature choice for cubical type theory. It has user-defined higher inductive types, which Feijoa lacks, but no verified checker or extractor. [MetaRocq](docs/bibliography.md#metarocq) verifies a checker for a large part of Rocq, and [verified extraction to OCaml](docs/bibliography.md#forster-sozeau-and-tabareau-2024) builds on it. Univalence is an axiom there, so the extraction theorem does not cover programs that use it, and transport along it does not compute. For Lean there are [Lean4Lean](docs/bibliography.md#lean4lean) and [con-leche](docs/bibliography.md#con-leche), but Lean's equality is proof-irrelevant, which univalence contradicts.

We know of no other system that has computing univalence, a verified checker and verified extraction together (literature search of 2026-12-27). The [vision](docs/vision.md#why-build-a-new-system) has a longer comparison, and the [bibliography](docs/bibliography.md) lists the work that Feijoa builds on.

## Limitations

- You cannot declare your own inductive or higher inductive types. Truncation is propositional, and set truncation can be defined from quotients, but there is no general n-truncation.
- Extracted programs are pure functions on first-order data. A bound on the steps that a program takes can be [stated and proved](docs/guide.md#proving-what-a-program-costs), and so far two examples have one. How long a step takes is not proved.
- The kernel, elaborator and extractor refuse some correct input, and compositions through nested `Glue` types can be slow to check ([open defects](docs/capability-map.md#4-open-defects)).
- `feijoa check` checks every import again from source. That takes under a second for most files in `examples/`, and about 90 seconds for all of `lib/`.
- `--fuel` bounds the depth of recursion and not the total work. Set `--timeout-ms` when you check files that you do not trust.

## Building

Feijoa is developed on x86-64 Linux. You need Git, Bash, curl and Python 3. The build downloads pinned versions of Bazel and Lean, and checks the soundness proofs along the way. The first build takes about 15 minutes on four cores.

```sh
git clone https://github.com/d2b4/feijoa.git
cd feijoa
bash scripts/bazel.sh build //:feijoa
.bazel/bin/bin/feijoa check --root lib examples/surface/LoopSpace.fj
```

For interactive work there are an LSP server, a command-line client and an MCP server, [described in the guide](docs/guide.md#2-interactive-proof-authoring-lsp-warm-cli-daemon--mcp). They were designed for coding agents, and there is no editor plugin.

## Development

AI agents write most of the code, proofs and documentation. Two other agents review each change before it is merged, and `bash scripts/verify.sh` runs all tests and checks. Neither can establish that a theorem says what its author meant. The statements are therefore written to be read by people, and the ones about Feijoa itself are collected in [`Feijoa/Audit.lean`](Feijoa/Audit.lean). [Governance](docs/governance.md) explains how decisions are made.

## Documentation

| To | Read |
| --- | --- |
| Write Feijoa | [Guide](docs/guide.md), [library conventions](lib/README.md) |
| Judge the guarantees | [Specification](docs/design/specification.md), [correctness](docs/design/correctness.md), [model](docs/design/model.md) |
| Study the theory | [Rule sheet](docs/design/rule-sheet.md), [bibliography](docs/bibliography.md), [terminology](docs/terminology.md) |
| Understand the implementation | [How Feijoa works](docs/design/how-it-works.md), [design documents](docs/design/README.md) |
| See what works today, and what comes next | [Capability map](docs/capability-map.md), [plan](PLAN.md), [vision](docs/vision.md) |
| Find out why a choice was made | [Decision records](docs/decisions.md), [prototype reports](docs/pocs.md), [research log](docs/research-log.md) |
| Work on Feijoa | [AGENTS.md](AGENTS.md), [testing](docs/testing.md) |

## License

Feijoa is under the [MIT license](LICENSE). Much of `lib/` is ported from Quince, which adapts parts of Coq-HoTT, UniMath, agda-unimath and FormalML. Those files keep their original licenses, which [NOTICE](NOTICE) sets out.

A program that `feijoa extract` writes contains Feijoa's runtime code, so include the text of `LICENSE` when you redistribute one.
