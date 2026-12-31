# Feijoa

Feijoa is a theorem prover and a programming language for homotopy type theory. You write definitions, programs and proofs together in `.fj` files. Feijoa checks the proofs, and it can run the programs or compile them.

[Homotopy type theory](docs/bibliography.md#hott-book-2013) is a foundation for mathematics that is also a typed programming language. It treats a proof that two things are equal as a path from one to the other, and so ideas from topology become tools for reasoning about equality.

Two ideas shape Feijoa:

- **Equivalent types are equal, and the equality computes.** This principle, called *univalence*, lets you carry programs and theorems from one representation of your data to another. In many systems univalence is an axiom, and a program that uses it gets stuck. Feijoa is built on [Cartesian cubical type theory](docs/bibliography.md#angiuli-et-al-2021), where such a program runs.
- **The checker is itself proved correct.** A proof assistant asks you to trust its checker. Feijoa's is written in Lean 4, together with a proof that whatever it accepts follows from the rules of the theory. [Some things still have to be trusted](#what-is-proved-and-what-you-trust), and we try to be exact about which.

Feijoa is a research project. It is part of an experiment to find out how far programming with machine-checked proofs can go, and AI agents write most of its code and proofs. The [vision](docs/vision.md) explains the aims.

## A first example

This is [`examples/surface/Welcome.fj`](examples/surface/Welcome.fj), without its header:

```text
-- A program, by recursion on a natural number.
def double (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ k => succ (succ (double k))
  end

-- A theorem about the program, for all m and n.
theorem double_add (m n : Nat) : double (add m n) = add (double m) (double n) := by {
  induction m;
  rfl;
  ap (fun (k : Nat) => succ (succ k));
  exact ih
}

-- Univalence at work: carry a Boolean along the equality that negation gives.
def flip (b : Bool) : Bool := transport (fun (A : U 0) => A) uaNeg b

theorem flip_true : flip true = false := by { rfl }
```

The first half would look familiar in most proof assistants. `double_add` says that doubling a sum gives the sum of the doubles. The proof goes by induction on `m`: the case of zero holds by computation (`rfl`), and the last two lines reduce the other case to the induction hypothesis, `ih`.

The second half needs univalence. Negation is an equivalence from `Bool` to itself, so univalence turns it into an equality between `Bool` and `Bool`, which the library calls `uaNeg`. Carrying a value along this equality negates it. Feijoa finds that `flip true` is `false` by running the definition, so `rfl` is the whole proof.

## Try it

You need Git, Bash, curl, Python 3 and an x86-64 Linux machine, the only kind that we test on. The build downloads everything else, including the right version of Lean.

```sh
git clone https://github.com/d2b4/feijoa.git
cd feijoa
bash scripts/bazel.sh build //:feijoa
```

The first build takes about 15 minutes on four cores, because Lean checks the proofs about the checker before you get a program to run. Then check the example:

```sh
.bazel/bin/bin/feijoa check --root lib examples/surface/Welcome.fj
```

The report lists every declaration, those of the imported library first, and ends with these lines:

```text
  def Surface.Welcome.double (assumptions: [])
  theorem Surface.Welcome.double_add (assumptions: [])
  def Surface.Welcome.flip (assumptions: [])
  theorem Surface.Welcome.flip_true (assumptions: [])
```

`assumptions: []` means that the declaration rests on no axiom, neither directly nor through anything that it uses. Now claim something false, for example by changing the last theorem to `flip true = true`. Feijoa refuses the file. The error gives the line and the column, and ends with the reason:

```text
[Surface.Welcome.flip_true]: this is 'flip true', where 'true' is expected
```

A checked definition can also run as a program, with its arguments given as a JSON list:

```sh
.bazel/bin/bin/feijoa extract --root lib examples/surface/Welcome.fj \
  --entry Surface.Welcome.double --run '[21]'
# 42
```

From here, the [guide](docs/guide.md) teaches the language. It also shows how to work on an unfinished proof, how agents can use Feijoa through [LSP or MCP servers](docs/guide.md#2-interactive-proof-authoring-lsp-warm-cli-daemon--mcp), and how to [compile a program](docs/guide.md#7-verified-program-extraction-feijoa-extract) to a native executable.

## What is proved, and what you trust

"Proved correct" can mean many things. Here it means the following, where each proof is a theorem in Lean:

| Claim | How far the proof goes | What you still trust |
| --- | --- | --- |
| **Accepted proofs are real proofs.** Every declaration in an accepted file has a derivation in the rules of the theory, and the report leaves out no axiom that it rests on. | The whole checker, from the text of your files to the report ([`checkSurfaceFiles_sound`](docs/design/correctness.md#top-level-file-checking-theorems-verified-for-f1f6b)) | Lean and its compiler, the definitions that the theorem is about (the rules, the syntax, and when a checked statement matches your text), and a small program that reads the files and prints the report |
| **The rules are consistent.** Without axioms, they prove no contradiction. | The whole theory, by a [model](docs/design/model.md) built in Lean | Lean |
| **Programs agree with their definitions.** For every valid input, an extracted program returns the value that its definition has. | From the source to a simple intermediate program, which `extract --run` executes ([extraction](docs/design/extraction.md)) | As for the first claim. For a native executable, also the code that prints the program, Lean's compiler to C, a C compiler and the operating system |

The proofs are about the rules as Feijoa writes them in Lean. That these are the rules of the published theory has been reviewed and tested, not proved. The [rule sheet](docs/design/rule-sheet.md) states them, and [says where they depart from it](docs/design/rule-sheet.md#9-provenance-and-departures).

No proof can show that a theorem says what you meant, so read the statements of the theorems that you rely on. Where a statement leaves something out, such as an implicit argument, Feijoa fills it in, and the proof does not cover whether you would have chosen the same. `feijoa check --emit-core` prints the full statement that was checked, for you to read. That printer is only partly verified.

One question is open. Theorems about circles and spheres are proved here for the types of the theory. That they also hold for the spaces of ordinary topology is expected, but [not proved](docs/design/model.md#what-the-model-says-about-spaces).

The [correctness document](docs/design/correctness.md) states the theorems exactly, and the [capability map](docs/capability-map.md#standing-limits) lists their limits.

## What has been built with it

The [library](lib/README.md) is mostly a port of [Quince](https://github.com/d2b4/quince), a library of homotopy type theory in Rocq. No declaration in it uses an axiom. It covers:

- **Numbers and combinatorics:** integers and rationals, divisibility, primes, finite types and finite sums.
- **Real numbers:** Dedekind cuts, as an ordered field in which every Cauchy approximation has a limit, without excluded middle ([report](docs/experiments/m12-7-constructive-reals.md)).
- **Analysis:** limits, series and derivatives, with the intermediate value theorem and the mean value theorem. A result that needs the law of excluded middle takes it as an explicit hypothesis.
- **Homotopy theory:** homotopy groups, and the fundamental group of the circle ([report](docs/experiments/m12-8-loop-spaces-homotopy-groups.md)).
- **Order theory and algebra:** directed-complete partial orders, lattices, groups, rings and fields.
- **Data structures for programs:** finite maps, with laws that hold for every implementation ([report](docs/experiments/m12-10-finite-maps.md)).

These examples are good places to start reading:

| Example | What it shows |
| --- | --- |
| [`LoopSpace.fj`](examples/surface/LoopSpace.fj) | The loop space of the circle is equivalent to the integers, `Ω(S¹) ≃ ℤ` |
| [`Hopf.fj`](examples/surface/Hopf.fj) | The Hopf fibration, and a proof that `π₂(S²)` is not trivial |
| [`Primes.fj`](examples/surface/Primes.fj) | A program that finds a prime above any given number, with its proof |
| [`SqrtTwo.fj`](examples/surface/SqrtTwo.fj) | A program that approximates √2 to any number of decimals, with a proved bound on the error |
| [`finite_maps/`](examples/finite_maps/README.md) | A ledger of accounts, and a proof that transfers never change the total |
| [`review_protocol/`](examples/review_protocol/README.md) | A model of how changes to this repository are reviewed, with a proof that an earlier version of the rules could deadlock |

The [guide](docs/guide.md#6-tour-of-the-unified-examplessurface-standard-library) has a longer tour.

## How it relates to other systems

Feijoa joins two lines of research:

- **Type theories in which univalence computes.** They go back to a model by [Bezem, Coquand and Huber](docs/bibliography.md#bezem-coquand-and-huber-2014) and a cubical type theory by [Cohen et al.](docs/bibliography.md#cohen-et-al-2018), and Feijoa uses the Cartesian theory of [Angiuli et al.](docs/bibliography.md#angiuli-et-al-2021) as its basis. [Cubical Agda](docs/bibliography.md#cubical-agda) is an established system of this kind. Its checker is not proved correct.
- **Checkers that are proved correct.** [MetaRocq](docs/bibliography.md#metarocq) for Rocq, and [Lean4Lean](docs/bibliography.md#lean4lean) and [con-leche](docs/bibliography.md#con-leche) for Lean, verify all or part of a checker. In neither theory does univalence compute.

Feijoa also proves that the programs it extracts agree with their definitions. We know of no other system that combines the three (searched on 2026-12-27). The [vision](docs/vision.md#why-build-a-new-system) compares the systems in detail, and the [bibliography](docs/bibliography.md) says what Feijoa takes from each work.

## Limits today

- **A fixed set of types.** You can define structures, but not your own inductive types. The built-in ones include numbers, lists, sums, the circle, quotients and pushouts.
- **Pure programs on simple data.** The inputs and outputs of an extracted program are made of numbers, Booleans, the unit value, pairs, sums and lists. If an equality between types is known only when the program runs, extraction usually refuses the program.
- **Speed.** Checking the whole library from source takes about a minute and a half. Some correct proofs and programs are still refused, or slow to check. The [open defects](docs/capability-map.md#4-open-defects) say which, and give a way round where there is one.
- **Files that you did not write.** A file can make the checker run for a very long time, so use `--timeout-ms` to set a limit.
- **Source only.** There are no packaged releases. Feijoa is developed and tested on x86-64 Linux. The build has settings for ARM and macOS, but nobody has tried them.

## Where to read next

| If you want to | Read |
| --- | --- |
| Write programs and proofs | The [guide](docs/guide.md) |
| Know what a check guarantees | [Correctness](docs/design/correctness.md), and the [specification](docs/design/specification.md) |
| Study the theory | The [rules](docs/design/rule-sheet.md), their [model](docs/design/model.md) and the [bibliography](docs/bibliography.md) |
| Understand the implementation | [How Feijoa works](docs/design/how-it-works.md), then the [design documents](docs/design/README.md) |
| Look up a term | [Terminology](docs/terminology.md) |
| See what works and what comes next | The [capability map](docs/capability-map.md) and the [plan](PLAN.md) |
| Learn why something is the way it is | The [decision records](docs/decisions.md), the [experiments](docs/pocs.md) and the [research log](docs/research-log.md) |
| Change Feijoa | [AGENTS.md](AGENTS.md), the [layout of the code](docs/organization.md) and the [testing guide](docs/testing.md) |

`bash scripts/verify.sh` runs every check on the repository. Contributions from outside have no settled way in yet, and [who decides](docs/governance.md) says what is missing.

## License

Feijoa is under the [MIT license](LICENSE). Much of `lib/` is ported from Quince, which adapts parts of Coq-HoTT, UniMath and agda-unimath. Those files keep the license of their source, and [NOTICE](NOTICE) says which files they are and where the license texts are.

A program that `feijoa extract` writes contains Feijoa's runtime code, so include the text of `LICENSE` when you pass such a program on.
