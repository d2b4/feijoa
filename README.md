# Feijoa

Feijoa is a standalone theorem prover, verified program extractor, and LSP 3.17 language server for Homotopy Type Theory (HoTT), hosted and proved correct in Lean 4 (`v4.36.0`). Authors write programs and proofs together in `.fj` text files, check them with `feijoa check` (optionally with a `--cache-dir` `.fjc` cache), edit them interactively via `feijoa lsp`, and compile runnable native executables from checked definitions with `feijoa extract`. What "proved correct" covers, and what stays trusted, is stated under [What an acceptance means](#what-an-acceptance-means) and in the capability map's [standing limits](docs/capability-map.md#standing-limits).

Feijoa uses **Cartesian cubical type theory** so paths, transport, and univalence compute. Its verified core (`F1`–`F6b`) pairs a standalone syntactic kernel (`feijoa check --v1-strict`) with a Mathlib-free Lean cubical PER model (`Feijoa/Model`, establishing consistency, open-level universe separation, adequacy, `S¹` failure of UIP for both `PathP` and Martin-Löf `Id`, constructive `π₂(S²) ≠ 0`, and `Trunc` non-splitting) and a verified extraction pipeline that lowers static cubical operations (including monomorphized polymorphic helpers and strict-`J` `Id` eliminations) into typed `CoreIR` and standalone Lean/C executables. Its default ergonomic front end (`V2`, used by `feijoa check` and `feijoa extract`) adds declaration-level universe polymorphism (`.{u, v}` with automatic level inference), Swan's identity type `Id` with strict judgmental `J`, implicit arguments, face-monotonic cubical Miller unification, automatic `El`/`lift` coercion, `let`, `match` with structural recursion, batch cubical tactics (`by { ... }`) with HoTT-respecting `rewrite`, `--goals`, and `--emit-v1`—backed by a verified skeleton validator (`Feijoa/Frontend/V2/Validate.lean`) and the verified `V1` kernel ([Vision](docs/vision.md) · [Architecture](docs/design/README.md) · [`V2` Elaborator](docs/design/v2-elaborator.md) · [Extraction trust boundary](docs/design/extraction.md)).

## A first proof

Save this as `MyProject/Demo.fj` (the file you check may sit anywhere; the modules it imports are looked up by name, as [guide §1](docs/guide.md#1-building--core-cli-commands) describes):

```text
module MyProject.Demo

import Foundations.Prelude

def double (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ k => succ (succ (double k))
  end

theorem double_zero : double zero = zero := by { rfl }
```

and check it from the repository root (after the prerequisites below):

```sh
lake exe feijoa check --root lib MyProject/Demo.fj
```

The output starts with an `ok: checked 2 module(s), …` line, lists the prelude's declarations, and ends with

```text
  def MyProject.Demo.double (assumptions: [])
  theorem MyProject.Demo.double_zero (assumptions: [])
```

`assumptions: []` means the declaration depends on no `axiom`, directly or through anything it uses; a file with an unsolved hole or tactic goal is rejected rather than listed. What the check itself covers is stated under [What an acceptance means](#what-an-acceptance-means). The [guide](docs/guide.md) tours the rest of the language.

## Quick start

**Prerequisites:** [Elan](https://lean-lang.org/install/) (which installs the pinned Lean `4.36.0` toolchain from [lean-toolchain](lean-toolchain) and `leanc`), plus Bash and Python 3 for the verification and benchmark scripts.

```sh
# 1. Check the zero-assumption V2 proof of Ω¹(S¹) ≃ ℤ (V2.LoopSpace.loopSpaceEquiv, assumptions: [])
lake exe feijoa check --root lib examples/v2/LoopSpace.fj

# 2. Emit canonical V1 source from V2 and independently re-verify it under --v1-strict
lake exe feijoa check --root lib --emit-v1 lib/Foundations/Prelude.fj > /tmp/Prelude.fj
lake exe feijoa check --root lib --emit-v1 examples/v2/LoopSpace.fj > /tmp/LoopSpace.fj
lake exe feijoa check --v1-strict --root /tmp /tmp/LoopSpace.fj

# 3. Extract a certified V2 program and verify printed Lean = CoreIR in Lean's kernel (rfl)
lake exe feijoa extract --root lib --verify examples/v2/NatList.fj --entry V2.NatList.certAppend --output /tmp/VerifyCertAppend.lean
lake lean /tmp/VerifyCertAppend.lean

# 4. Extract a standalone zero-import native C program from V2.LoopSpace and run it on JSON input
#    (run `lean -c` inside the output directory so Lean derives the module name cleanly from the relative path;
#    use the pinned toolchain, since outside the checkout a bare `lean` is Elan's default)
toolchain=$(lean --print-prefix)
lake exe feijoa extract --root lib examples/v2/LoopSpace.fj --entry V2.LoopSpace.windDecodePos3 --output /tmp/WindPos3.lean
(cd /tmp && unset LEAN_PATH LEAN_SRC_PATH && "$toolchain/bin/lean" -c WindPos3.c WindPos3.lean && "$toolchain/bin/leanc" -o wind_pos3 WindPos3.c && ./wind_pos3 '[]')
# -> {"inl":3}

# 5. Check with the content-addressed `.fjc` disk cache: the check still runs on the sources, and the cache only stores objects
lake exe feijoa check --root lib --cache-dir /tmp/feijoa-cache --strict-cache examples/v2/LoopSpace.fj
# Opt-in edit-loop speedup: matching cached modules count as checked WITHOUT re-checking (no soundness theorem)
lake exe feijoa check --root lib --cache-dir /tmp/feijoa-cache --trust-cache examples/v2/LoopSpace.fj

# 6. Check through the warm background daemon (starts on first use; `python3 tools/feijoa-lsp-ctl.py stop` ends it)
python3 tools/feijoa-lsp-ctl.py check examples/v2/LoopSpace.fj
```

For an agent that speaks LSP or MCP, register one of the stdio servers instead of running it in a shell; each waits for a client on stdin ([guide §2](docs/guide.md#2-interactive-proof-authoring-lsp-warm-cli-daemon--mcp)):

- LSP 3.17: `lake exe feijoa lsp --root examples/v2 --root lib`
- MCP: `python3 tools/feijoa-mcp.py` (default: `lib/` as the root, `examples/v2` searched for modules `lib/` does not offer)

**Contributors** run the full 7-gate verification suite (`bash scripts/verify.sh`: build, tests, axiom/signature audit, hygiene/DAG, CLI/LSP and native C tests) before committing, and `bash scripts/bench.sh` to replay the checking, cache, LSP, native C and univalence benchmarks; see [AGENTS.md](AGENTS.md) and [docs/testing.md](docs/testing.md).

Ready-to-check zero-assumption libraries form a unified `V2` standard library rooted at universe-polymorphic [`lib/Foundations/Prelude.fj`](lib/Foundations/Prelude.fj) (`refl.{u}`..`ua.{u}`/`uaBeta.{u}`, `haEquiv.{u, v}`, `Lift.{u, v}`, `isProp*`/`isSetOfIsProp`/`propEquiv`/`sigmaPath`/`isPropSigma`/`isContrSingleton`, `negEquiv`/`uaNeg`, `true_ne_false`, `isSetBool`, `isSetNat`), shared without duplicating its definitions by [`examples/v2/NatList.fj`](examples/v2/NatList.fj) (universe-polymorphic `List` + `Nat`), [`examples/v2/LoopSpace.fj`](examples/v2/LoopSpace.fj) (`Ω¹(S¹) ≃ ℤ`), [`examples/v2/Suspension.fj`](examples/v2/Suspension.fj) (`Susp Empty ≃ Bool`, `Susp Bool ≃ S¹`, `S² := Susp S¹`), [`examples/v2/Truncation.fj`](examples/v2/Truncation.fj) (`isProp (Trunc A)`, `truncInd`, `Trunc (Trunc A) ≃ Trunc A`, `Exists`, `surjComp`, certified Singleton extraction), [`examples/v2/UniversePoly.fj`](examples/v2/UniversePoly.fj) (higher-universe `ua.{1}` on `U 0` & `U 0 * U 0`, cross-level h-levels, certified `certPolyUA`/`certPolyLiftNat`), [`examples/v2/Identity.fj`](examples/v2/Identity.fj) (polymorphic Swan `reflId.{u}`/`J.{u, v}`, strict judgmental `J_beta` on non-regular motives `S1`/`Susp`/`Trunc`/`U u`, `qinvToEquiv.{u, v}`, `Id A a b ≃ PathP (_. A) a b`, `funextId`, `uaId`, object-language `¬ UIP` `loop_ne_refl_id`, certified `certIdAdd`/`certIdNotByUA`), [`lib/Foundations/Equiv.fj`](lib/Foundations/Equiv.fj) (equivalence algebra `compEquiv`/`invEquiv`/`uaIdEquiv`, retract h-level closure, `isPropIs{Contr,Prop,Set,Equiv}`, propositional univalence `propUnivalence`/`HProp`/`HSet`, certified `certCompNeg`), [`examples/v2/Hedberg.fj`](examples/v2/Hedberg.fj) (polymorphic Hedberg's Theorem `hedberg.{u}`, decidable equality combinators `dec{Bool,Nat,Sum,Prod,List}`, `isSetList`, certified `certDecEq{Nat,ListNat}`), and [`examples/v2/Hopf.fj`](examples/v2/Hopf.fj) (circle rotation `rotEquiv`, cubical Hopf fibration `Hopf : Susp S1 -> U 0`, internal constructive `π₂(S²) ≠ 0` `surfMerid_ne_refl`, bundle non-triviality `hopf_not_const`, certified `certHopfWinding`), plus all 10 `V1` examples ([`examples/NatAdd.fj`](examples/NatAdd.fj), [`examples/Funext.fj`](examples/Funext.fj), [`examples/Path.fj`](examples/Path.fj), [`examples/NatPaths.fj`](examples/NatPaths.fj), [`examples/Univalence.fj`](examples/Univalence.fj), [`examples/BinNat.fj`](examples/BinNat.fj), [`examples/List.fj`](examples/List.fj), [`examples/Circle.fj`](examples/Circle.fj)), all accepted identically under both default `V2` and `--v1-strict`. The examples are self-contained demonstrations and may repeat a small helper (`V2.NatList.add` and `V2.Quotient.add` have the same body); the library proper is [`lib/`](lib/README.md), whose guide gives its layout, naming conventions and gate.

## Where the project stands (Single-source ownership)

Fragments `F1`–`F6b`, `V1`/`V2`/`V3`, and Phase 8 hardening (set quotients and homotopy pushouts `M10.1`–`M10.4b`, v1 `M1.0`–`M4.8`, `V2` front end `M5.0`–`M5.5`, `Phase 7a` kernel speedup, parameterized HITs `Susp A` & `Trunc A` `M6.0`–`M6.4`, declaration-level universe polymorphism `M6.5`–`M6.9`, Swan's identity type `Id` with strict judgmental `J` `M6.10`–`M6.14`, `V3` revalidated `.fjc` module cache, total LSP 3.17 server & agent bridges `M7.1`–`M7.6`, and Phase 8 `M8.1`–`M8.5` doc/link gate, unified `Foundations.Prelude`, `docs/guide.md`, full `ObsTy` adequacy + presupposition audit pins, and `Kernel`/`Frontend` modularization) are complete and verified locally on x86-64 Linux with Lean `4.36.0`, zero Mathlib dependencies, zero warnings, and zero `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`implemented_by`/`extern`/`csimp`/`opaque`. Rather than duplicating volatile counts here, each authoritative source owns its domain:

- **Active scope, milestones & roadmap:** [PLAN.md](PLAN.md)
- **Live audited theorem signatures, axiom policy & scanned module inventory:** [Feijoa/Audit.lean](Feijoa/Audit.lean) and [scripts/verify.sh](scripts/verify.sh)
- **Fragment & subsystem verification matrix:** [docs/capability-map.md](docs/capability-map.md)
- **Exact extraction guarantees & native TCB boundary:** [docs/design/extraction.md](docs/design/extraction.md) (source-to-`CoreIR` lowering and `hasErasedInputPreconds = false` are proved in Lean; the pretty-printer, standalone runtime prelude, `lean -c`/`leanc`, and OS runtime remain in the native TCB)
- **Dated measurements, test profiling & benchmark methodology:** [docs/research-log.md](docs/research-log.md), the entries in [docs/research-log/](docs/research-log/README.md), and [scripts/bench.sh](scripts/bench.sh)

### What an acceptance means

`feijoa check --v1-strict` checks the declarations as written. The default `V2` front end checks a `V1` module that matches the written text on names, binders and explicit arguments; terms you leave out, such as implicit arguments, are chosen by the elaborator. `feijoa check --emit-v1` prints that module, which is the statement of record. A full-repository review on 2026-11-26 found and this repository has since closed two ways in which that module could differ from the text through variable capture; they and the remaining limits are listed in [docs/capability-map.md §4](docs/capability-map.md#4-open-defects).

*Untrusted input:* `--fuel` bounds recursion depth, not time. Use `--timeout-ms N` when checking files you did not write.

*Distribution note:* Feijoa is currently a source-built research repository, verified by `bash scripts/verify.sh` locally or on GitHub Actions ([docs/testing.md §4](docs/testing.md#4-full-integration-gate--benchmarks)); binary release packaging and a repository license file are not yet configured.

## Documentation map

| Document | What it covers |
| --- | --- |
| [User & Agent Guide](docs/guide.md) | Practical handbook for writing `.fj` proofs & programs: `V2` syntax, cubical primitives, tactics, LSP/MCP agent tools, unified `Foundations.Prelude`, and native extraction |
| [Vision](docs/vision.md) | Product goal, v1 working scope, rationale, and revisable assumptions |
| [Project plan](PLAN.md) | Active scope, open questions with the hypothesis being tested, and the risk register; concluded phases are in [docs/plan-history.md](docs/plan-history.md) |
| [Capability map](docs/capability-map.md) | Current verification state of fragments, subsystems (`V1`/`V2`/`V3`), PoCs, and defects |
| [Research log](docs/research-log.md) | Living log of open questions, empirical trials, reproducible benchmarks, and revised hypotheses |
| [Organization](docs/organization.md) | Lean module DAG, modular test layout, verification gates (`scripts/verify.sh`), and workflow |
| [Testing guide](docs/testing.md) | Layer-to-fast-test routing, CLI exit codes, standalone compile recipe, and gate self-tests |
| [Decisions](docs/decisions.md) | Architectural decision records (ADRs), each a working hypothesis with what would change it |
| [PoC program](docs/pocs.md) | The concluded architectural PoCs, each stating whether its spike can be replayed |
| [System design](docs/design/README.md) | Checking architecture comparison, CLI contract, trust boundaries, and links to every technical spec ([rule sheet](docs/design/rule-sheet.md), [kernel](docs/design/kernel.md), [model](docs/design/model.md), [language](docs/design/language.md), [`V2` elaborator](docs/design/v2-elaborator.md), [`V3` tooling/LSP](docs/design/v3-tooling.md), [correctness](docs/design/correctness.md), [extraction](docs/design/extraction.md)) |
| [Prototype notes](docs/prototype.md) | Record of the retained `F0` Boolean path prototype (`Feijoa/Cubical.lean`) |
| [Bibliography](docs/bibliography.md) | Papers, theses, systems and standards behind Feijoa's design, each with what it informs |
| [Terminology](docs/terminology.md) | Feijoa's names for its concepts, matched to the names the literature uses |
