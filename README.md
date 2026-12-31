# Feijoa

Feijoa is a proof assistant for cubical type theory with a verified type checker and a verified program extractor. You write definitions, programs and proofs in its surface language, check them, and extract the programs to run them. The checker and the extractor are written in Lean 4, and the correctness proofs are about the code that runs.

It is meant for work where a program and the argument for its correctness should live in one place, and where it matters exactly what that argument rests on. The theory is Cartesian cubical type theory, so univalence, function extensionality and quotients come without axioms, and definitions that use them still compute.

This is a research system. The proofs described below cover the whole language, and the library is growing. There are no packaged releases yet, and some correct programs are still refused. See [Limitations](#limitations) before you plan anything around it.

## An example

[`Ledger.fj`](examples/finite_maps/Ledger.fj) keeps account balances in a finite map and processes transfers. This is the central function:

```text
def transfer (t : Move K) (m : D.Map Nat) : D.Map Nat :=
  match nat_leqb (snd (snd t)) (balance D (fst t) m) with
  | true => adjust D (fst (snd t)) (fun v => add (snd (snd t)) v)
               (adjust D (fst t) (fun v => sub v (snd (snd t))) m)
  | false => m
  end
```

A move is a payer, a payee and an amount, and a transfer that the payer cannot cover changes nothing. The file proves that the balances agree with a specification written on plain functions, and that no sequence of transfers creates or destroys money:

```text
theorem ledger_sum (xs : List (K * Nat)) (ts : List (Move K)) :
    sum_of (ledger D xs ts) = sum_of xs
```

Here `D` is any implementation of the [finite map interface](lib/Programs/FiniteMap.fj), so the theorem holds for the association list and for the hash map in the library, and for one that you supply. `feijoa check` lists the axioms behind each declaration. In this file there are none (the commands assume that you have [built Feijoa](#building)).

```console
$ roots="--root lib --root examples/finite_maps"
$ .bazel/bin/bin/feijoa check $roots examples/finite_maps/Ledger.fj | grep ledger_sum
  theorem MapExamples.Ledger.ledger_sum (assumptions: [])
```

To run it, open account 1 with 100 and account 2 with 50, then pay 30 from 1 to 2 and try to pay 500 from 2 to 3:

```console
$ .bazel/bin/bin/feijoa extract $roots examples/finite_maps/Ledger.fj \
    --entry MapExamples.Ledger.ledger_nat \
    --run '[[[1,100],[2,50]],[[1,[2,30]],[2,[3,500]]]]'
[[1,70],[2,80]]
```

Compiled to a native program, the hash map writes and looks up a million entries in 0.63 s, against 0.27 s for Lean's own `Std.HashMap` on the same machine ([measurements](docs/experiments/m12-10-finite-maps.md#times)).

## What is proved

| Theorem | What it says |
| --- | --- |
| [`checkSurfaceFiles_sound`](docs/design/correctness.md#top-level-file-checking-theorems-verified-for-f1f6b) | If the checker accepts a set of source files, every declaration in them is derivable in the rules of the type theory, the checked terms match the source text, and the axiom report leaves nothing out. |
| [`consistency`](docs/design/model.md) | Without axioms, the type theory has no closed proof of `Empty`. The proof is a cubical PER model built in Lean. |
| [`adequacy_obs`](docs/design/model.md) | Without axioms, every closed term whose type is built from natural numbers, Booleans, the unit type, pairs, sums and lists evaluates to a value. |
| [`extractWith_sound`](docs/design/extraction.md#the-extraction-correctness-theorems-feijoaauditlean-propext-quotsound) | An extracted function gives the same results as its source on all represented inputs. |

These proofs use Lean's axioms `propext` and `Quot.sound`. Theorems stated over Lean's `String` type also use `Classical.choice`, which comes in through Lean's library. The statements and their axioms are pinned in [`Feijoa/Audit.lean`](Feijoa/Audit.lean), and a change to either fails the build.

You still have to trust Lean itself (its kernel, compiler and runtime), the code that reads files and prints reports, and the specification: that our rules are the intended type theory, that the parser defines the intended syntax, and that the relation between source and checked terms is the right one. The [rule sheet](docs/design/rule-sheet.md) states the rules in ordinary notation and compares them with the literature.

That relation leaves a gap. The elaborator, which fills in implicit arguments and runs tactics, is not verified. A verified validator compares its output with the source instead, but it accepts any well-typed choice for an argument that the source leaves out. If a statement depends on such a choice, `feijoa check --emit-core` shows what was chosen. [Correctness](docs/design/correctness.md#remaining-trusted-computing-base-tcb) covers the trusted base in full.

We have not proved normalization, or that the kernel's equality test is complete. The kernel runs with a bound on recursion depth, and when it reaches the bound it says so instead of reporting a type error.

## The type theory

The rules follow [Angiuli et al.](docs/bibliography.md#angiuli-et-al-2021), with diagonal cofibrations and no connections. Universes are predicative and à la Tarski, with declaration-level polymorphism. `Glue` is primitive and `ua` is defined in the [prelude](lib/Foundations/Prelude.fj). The circle, propositional truncation, set quotients and pushouts are built in, along with the usual data types. [Swan's identity type](docs/bibliography.md#swan-2016) is available beside path types, and its `J` computes judgmentally on reflexivity.

Two choices matter if you want to use Feijoa for homotopy theory. Composition at closed data types such as `Nat` reduces constructor by constructor, following [Cohen et al.](docs/bibliography.md#cohen-et-al-2018), with no equality reflection. And injectivity of type formers is a rule of judgmental equality. Our model validates that rule, but the known models in ordinary spaces do not, so carrying a theorem checked here over to spaces needs a further argument ([discussion](docs/design/model.md#what-the-model-says-about-spaces)).

[`LoopSpace.fj`](examples/surface/LoopSpace.fj) proves `Ω(S¹) ≃ ℤ`. The winding number of a given loop can then be extracted and run.

## Extraction

The extractor evaluates the cubical part of a definition at compile time, erases proofs, and produces a program in a small typed language called `CoreIR`. The function you export must take and return first-order data: natural numbers, Booleans, pairs, sums, lists and the unit type. Inside, it can use higher-order and polymorphic functions, quotients and univalence.

If a transport or composition would still depend on run-time input, the extractor refuses the program and says why. If the exported function takes a proof as an argument, the proof is erased, and the output records that the caller is responsible for it.

`--run` evaluates the `CoreIR` program inside `feijoa`, and the correctness theorem covers it. Without `--run` you get a standalone Lean program to compile, which adds the code printer and the Lean and C compilers to what you trust. [Extraction](docs/design/extraction.md) describes both routes.

## The library

[`lib/`](lib/README.md) has about 200 modules, most of them ported from [Quince](https://github.com/d2b4/quince), a Rocq library built on Coq-HoTT. None of its declarations uses an axiom. Results that need excluded middle take it as a hypothesis, so it shows in their statements.

The largest part is number systems and analysis. The Dedekind reals are constructed without excluded middle and shown to be an Archimedean ordered field with limits of Cauchy approximations ([report](docs/experiments/m12-7-constructive-reals.md)). The classical results include the extreme value and mean value theorems, convergence of power series, and the derivative of the exponential function ([report](docs/experiments/m12-11-series-derivatives-exponential.md)). There is also algebra from monoids to ordered fields, order theory with fixed points, finite types and sums, primes, and homotopy groups with `π₁(S¹) ≅ ℤ`.

Support for certified programs is newer, and finite maps are the first data structure. Two more examples show what can be done today. [`SqrtTwo.fj`](examples/surface/SqrtTwo.fj) computes digits of √2 from its Dedekind cut, with a proved error bound. The [review protocol](examples/review_protocol/README.md) is a model of the rules by which changes to this repository are approved. It proves that every change eventually lands, under stated assumptions, and it found a deadlock in an earlier version of the rules.

## Related systems

[Cubical Agda](docs/bibliography.md#cubical-agda) is the mature choice for cubical type theory. It has user-defined higher inductive types, which Feijoa lacks, but no verified checker or extractor. [MetaRocq](docs/bibliography.md#metarocq) verifies a checker for a large part of Rocq, and [verified extraction to OCaml](docs/bibliography.md#forster-sozeau-and-tabareau-2024) builds on it. Univalence is an axiom there, so programs that use it cannot be extracted. For Lean there are [Lean4Lean](docs/bibliography.md#lean4lean) and [con-leche](docs/bibliography.md#con-leche), and Lean's built-in equality contradicts univalence.

As far as we know (we last searched on 2026-12-27), Feijoa is the only system with computing univalence, a verified checker and verified extraction together. The [vision](docs/vision.md#why-build-a-new-system) has a longer comparison, and the [bibliography](docs/bibliography.md) lists the work that Feijoa builds on.

## Limitations

You cannot declare your own inductive types. The built-in ones are fixed, and truncation stops at sets.

Extracted programs are pure functions on first-order data. Nothing is proved about their running time, though there is a [design](docs/design/program-cost.md) for doing so.

The kernel, elaborator and extractor refuse some correct input, and compositions through several nested `Glue` types can be slow to check. Known cases are in the [list of open defects](docs/capability-map.md#4-open-defects). Most files in `examples/` check in under a second, and the whole library takes about 90 seconds from source.

The recursion bound does not limit the total work, so set `--timeout-ms` when you check files from someone else.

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

AI agents write most of the code, proofs and documentation. Two other agents review each change before it is merged, and `bash scripts/verify.sh` runs all tests and checks. None of that tells you whether a theorem says the right thing, so we try to keep statements short and easy to find. [Governance](docs/governance.md) explains how decisions are made.

## Documentation

Start with the [guide](docs/guide.md) to write Feijoa, or with [how Feijoa works](docs/design/how-it-works.md) for the implementation. The [specification](docs/design/specification.md) says what each component promises, and the [capability map](docs/capability-map.md) says what works today. Design decisions are recorded with their reasons and alternatives in the [decision records](docs/decisions.md), and the early prototypes in the [proof-of-concept reports](docs/pocs.md).

The [design documents](docs/design/README.md), [terminology](docs/terminology.md), [plan](PLAN.md) and [research log](docs/research-log.md) cover the rest. To work on Feijoa itself, read [AGENTS.md](AGENTS.md) and [testing](docs/testing.md).

## License

Feijoa is under the [MIT license](LICENSE). Much of `lib/` is ported from Quince, which adapts parts of Coq-HoTT, UniMath and agda-unimath. Those files keep the license of their source, and [NOTICE](NOTICE) says which they are.

A program that `feijoa extract` writes contains Feijoa's runtime code, so include the text of `LICENSE` when you pass such a program on.
