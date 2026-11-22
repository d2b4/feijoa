# Correctness of the Theorem Prover

The principal correctness claim of Feijoa explains what a successful `feijoa check` guarantees about the **exact `.fj` files the author supplied**. A successful check must establish that every theorem in the accepted module graph has a valid cubical derivation of the statement written in the source file, resting only on the assumptions reported for it.

This document defines the top-level file-checking theorem, breaks the proof into verifiable Lean layers, specifies the `#print axioms` audit contract and negative test suite, and accounts for the remaining Trusted Computing Base (TCB).

## Top-level file-checking theorem

The pure entry point `checkFiles` takes fixed language options, an immutable map from module paths to source bytes, a root module path, and a fuel budget:

```lean
def checkFiles
    (opts : CheckOptions)
    (files : ModulePath → Option String)
    (root : ModulePath)
    (fuel : Nat) : CheckOutcome CheckReport
```

When `checkFiles opts files root fuel = .ok report`, the machine-checked theorem `checkFiles_sound` guarantees all six properties simultaneously:

```lean
theorem checkFiles_sound
    {opts files root fuel report}
    (h : checkFiles opts files root fuel = .ok report) :
    -- 1. Reachable module graph is finite, acyclic, and complete in `files`.
    ModuleGraphValid files root report.modules ∧
    -- 2. Every reachable file parses cleanly according to the V1 grammar for `opts.fragment`.
    (∀ m ∈ report.modules, ∃ src ast, files m = some src ∧ ParsesTo opts src ast) ∧
    -- 3. Every source declaration in every reachable file appears in the checked signature
    --    in dependency and declaration order (no silently skipped declarations).
    AllSourceDeclsCovered files report.modules report.sig ∧
    -- 4. Every source declaration satisfies the source-to-core elaboration relation
    --    for BOTH its type annotation and its body (statement faithfulness).
    (∀ d ∈ report.decls, ElaboratesTo opts report.sig d.sourceAst d.coreDecl) ∧
    -- 5. The resulting global signature is derivable in Feijoa's declarative rules for `opts.fragment`.
    SigWf opts report.sig ∧
    -- 6. Every declaration's derivation uses only assumptions listed in its reported
    --    transitive assumption set (and no hidden user or theory axioms).
    AssumptionsSound report.sig report.assumptions
```

Key consequences of this theorem:
- **No skipped declarations:** Clause 3 ensures a bug that drops the last declaration in a file cannot satisfy `checkFiles_sound`.
- **Statement faithfulness:** Clause 4 ties the checked core type directly to `d.sourceAst` via the independent `ElaboratesTo` specification. A buggy front end that substitutes `Unit` for a hard theorem and proves `tt : Unit` violates Clause 4.
- **No holes or partial checks:** `ParsesTo` and `ElaboratesTo` for batch checking exclude unresolved holes (`?h`). Open goals, missing imports, or `.outOfFuel` outcomes can never return `.ok report`.
- **Honest assumption tracking:** `axiom` declarations contribute a well-formed type and enter `report.assumptions`. `theorem` and `def` declarations require a checked body. In an assumption-free library, `report.assumptions` is empty and every derivation is closed.

## Layered proof architecture

`checkFiles_sound` is assembled from six independent Lean theorems, one per layer:

| Layer | Module | Theorem | What it buys | Required for `feijoa check`? |
| --- | --- | --- | --- | --- |
| **1. Syntax & substitution** | `Feijoa.Syntax` | `subst_id`, `subst_comp`, `subst_dsubst_comm` | Scoped dimension and term substitutions obey the algebraic laws required by all judgments | Yes (`F1+`) |
| **2. Cofibration entailment** | `Feijoa.Kernel.Cof` | `entailsDec_sound` (and `entailsDec_complete`) | Every face entailment accepted by the checker follows from the Cartesian cofibration rules | Yes (`F2+`) |
| **3. Evaluator & conversion** | `Feijoa.Kernel.Conv` | `eval_sound`, `convTy_sound`, `convTm_sound` | Every conversion accepted by `whnf`/NbE under `(S, Ψ, Φ, Γ)` is derivable in `TyEq` / `TmEq` | Yes (`F1+`) |
| **4. Kernel declaration check** | `Feijoa.Kernel.Check` | `checkDecl_sound` | Admitting a candidate declaration preserves `SigWf` and proves `HasType` of its body against its declared type | Yes (`F1+`) |
| **5. Front-end correspondence** | `Feijoa.Frontend` | `parse_sound`, `resolve_elab_sound`, `loadGraph_sound` | Parsed AST, name resolution, and core declarations match the exact source strings and compute a sound transitive assumption summary | Yes (`F1+`) |
| **6. Top-level composition** | `Feijoa.CLI` | `checkFiles_sound` | Composes Layers 1–5 into the end-to-end guarantee on the pure CLI entry point | Yes (`F1+`) |

### Separate metatheoretic claims (not conflated with `checkFiles_sound`)

Three equally important properties have *different* proofs and are tracked separately in [capability-map.md](../capability-map.md):

1. **Adequacy & consistency of the logic (`Feijoa.Model`):** Proving `checkFiles_sound` only guarantees faithful implementation of `Feijoa.Rules`; an inconsistent rule set can still have a sound checker. Consistency (`∀ S, AssumptionFree S → SigWf S → ¬ ∃ t, HasType S · · · t Empty`) and ground adequacy (`⟦Nat⟧(0) ≃ Nat`) come from `Feijoa.Model` ([model.md](model.md)).
2. **Completeness & decidability (`Feijoa.Kernel.Complete`):** Proves that for every declaratively well-typed bidirectional input in a stated fragment, `∃ fuel, checkDecl fuel ... = .ok ...`. Proved incrementally per fragment; never blocks soundness.
3. **Faithful program extraction (`Feijoa.Extract`):** Proves that extracted code terminates and agrees with Feijoa's semantics on all valid post-compilation inputs ([extraction.md](extraction.md)).

### Transitioning from `V1` to `V2` elaborators without losing `checkFiles_sound`

In `V1`, the surface grammar is explicitly annotated, so `parse_sound` and `resolve_elab_sound` verify the parser and elaborator directly (tested in [PoC 3](../pocs.md#poc-3-end-to-end-annotated-fj-file-checker-with-soundness)).

When `V2` adds implicit arguments, metavariable unification, and tactics, verifying the heuristic elaborator directly becomes impractical. Instead, `V2` uses a **certifying front end**:
- The untrusted `V2` elaborator outputs explicit `V1` core declarations plus elaboration witnesses.
- A small **verified validator** checks two things: (a) the elaborated declaration's *type* satisfies `ElaboratesTo` against the parsed surface statement, and (b) `Feijoa.Kernel.checkDecl` accepts the elaborated declaration.
- Clause 4 of `checkFiles_sound` continues to hold without trusting any unification heuristic or tactic.

## Axiom audit contract (`Feijoa/Audit.lean`)

Every headline theorem claimed in [capability-map.md](../capability-map.md) must be pinned in `Feijoa/Audit.lean`, which `scripts/verify.sh` compiles and inspects mechanically:

```lean
-- Example shape of Feijoa/Audit.lean (once F1 lands)
import Feijoa

-- Pin exact theorem statements so a signature weakening fails compilation:
example : ∀ {opts files root fuel report},
    Feijoa.CLI.checkFiles opts files root fuel = .ok report → ... :=
  @Feijoa.CLI.checkFiles_sound

-- Emit Lean axiom dependencies for automated checking by scripts/verify.sh:
#print axioms Feijoa.CLI.checkFiles_sound
#print axioms Feijoa.Extract.extract_sound
#print axioms Feijoa.Model.consistency
```

Mechanical audit rules enforced by `scripts/verify.sh`:
1. **Zero `sorryAx`:** Any occurrence of `sorryAx` fails verification immediately.
2. **Zero compiler-trust escape hatches:** `Lean.ofReduceBool` and `Lean.trustCompiler` (introduced by `native_decide`) are forbidden in all audited theorems.
3. **Constructive core budget (ADR-05):** `Feijoa.Kernel`, `Feijoa.Frontend`, `Feijoa.CLI`, and `Feijoa.Extract` theorems may depend only on `[propext, Quot.sound]`; `Classical.choice` is forbidden there.
4. **Isolated model axioms:** If `Feijoa.Model` uses `Classical.choice` (for `F2`/`F3` models), it is explicitly listed under `Model` theorems in `Feijoa/Audit.lean` and never leaks into checker or extractor theorems.
5. **No `partial` or `unsafe` in verified modules:** Checked mechanically across `Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Frontend` (verified core), and `Feijoa/Extract` (verified core).

## Negative test corpus (`FeijoaTests/Negative.lean`)

Soundness proofs catch bugs inside verified code, while negative tests catch bugs in specifications, unverified CLI wiring, and parser edge cases. Every fragment adds mandatory rejection tests:

| Category | Required negative tests | Fragment |
| --- | --- | --- |
| Scope & syntax | Out-of-scope term/dim variables, shadowed dimension binders, trailing tokens, import cycles, missing imports | `F0` / `F1` |
| Path boundaries | Left mismatch (`i = 0`), right mismatch (`i = 1`), extensional-only Boolean agreement (`if b then true else false` ≠ `b` judgmentally) | `F0` / `F1` |
| Statement faithfulness | File where the **last declaration** is ill-typed; tampered cached artifact; mismatched type annotation vs. body | `F1` |
| Fuel exhaustion | Deeply normalizing term with small `--fuel` returns `.outOfFuel` (exit `3`), never `.ok` (exit `0`) or `.error` (exit `1`) | `F1` |
| Cofibrations & Kan | Invalid cover `i = 0 ∨ i = 1` rejected in unrestricted `i`; non-agreeing system overlap rejected; mismatched `com` cap rejected; diagonal specialization error caught | `F2` |
| Universes & paradoxes | `U 0 : U 0` / universe cycle rejected; Girard's paradox encoding rejected; invalid `Glue` equivalence rejected | `F3` |
| Assumptions & exports | Exporting a function depending on an `axiom` (even behind an `opaque` wrapper) rejected with full dependency chain | `F1` / `F3` |

## Remaining Trusted Computing Base (TCB)

Even with `checkFiles_sound`, `Model.consistency`, and `Extract.extract_sound` proved in Lean, the following remain outside Lean's proof boundary and are explicitly tracked:

1. **Specification fidelity:** Whether `Feijoa.Rules` and `ParsesTo`/`ElaboratesTo` accurately express Cartesian cubical type theory and the intended `.fj` syntax (mitigated by [rule-sheet.md](rule-sheet.md), human review, and cross-checking against Loquat).
2. **Lean 4 kernel:** Verifies all Feijoa proofs (mitigated by standard Lean 4 release pinning and optional external Lean checkers such as Lean4Lean).
3. **Lean 4 compiler and C runtime (`lean -c`, `leanc`, libc):** Compiles both the `feijoa` binary and extracted executables.
4. **Thin IO driver (`Main.lean`):** Reads requested files from the OS, parses CLI flags, calls `checkFiles`/`extractFile`, and maps the result to an exit code (mitigated by keeping `Main.lean` tiny and covering every exit path with integration tests in `tests/`).
