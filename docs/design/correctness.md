# Correctness of the Theorem Prover

The principal correctness claim of Feijoa explains what a successful `feijoa check` guarantees about the **exact `.fj` files the author supplied**. A successful check must establish that every theorem in the accepted module graph has a valid cubical derivation of the statement written in the source file, resting only on the assumptions reported for it.

This document defines the top-level file-checking theorem, breaks the proof into verifiable Lean layers, specifies the `#print axioms` audit contract and negative test suite, and accounts for the remaining Trusted Computing Base (TCB).

## Top-level file-checking theorems (verified for `F1`–`F2`)

To keep the constructive core strictly free of Lean `4.36.0` UTF-8 `String` `Classical.choice` (ADR-05), file checking is factored into two matching theorems, both pinned in [Feijoa/Audit.lean](../../Feijoa/Audit.lean):

1. **Constructive char-stream core (`Feijoa.Frontend.checkCharModules_sound`, strictly `[propext, Quot.sound]`):**
   Operates on `files : ModName → Option (List Char)`, `root : ModName`, and `fuel : Nat`.
2. **String-boundary CLI wrapper (`Feijoa.CLI.checkFiles_sound`, `[propext, Classical.choice, Quot.sound]` allowlisted per ADR-05):**
   Wraps `files : ModulePath → Option String` by converting `String` via `.toList` and lifting all six clauses directly:

```lean
-- Exact audited shape in Feijoa/Audit.lean:
theorem checkFiles_sound
    {files : ModulePath → Option String} {root : ModulePath}
    {fuel : Nat} {report : CheckCharReport}
    (h : checkFiles files root fuel = .ok report) :
    -- 1. Reachable module graph is finite, acyclic, and complete in `files`.
    ModuleGraphValid (filesToCharMap files) (pathToModName root) report.modules ∧
    -- 2. Every reachable file parses cleanly according to the independent V1 grammar.
    (∀ m ∈ report.modules, ∃ src, files (modNameToPath m.name) = some src ∧
      ParsesCharSource src.toList m) ∧
    -- 3. Every source declaration in every reachable file appears in the checked signature
    --    in dependency and declaration order (no silently skipped declarations).
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
     report.sig.len = report.decls.length) ∧
    -- 4. Every source declaration satisfies the source-to-core elaboration relation
    --    for BOTH its type annotation and its body (statement faithfulness).
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    -- 5. The resulting global signature is derivable in Feijoa.Rules.
    SigWf report.sig ∧
    -- 6. Every declaration's reported assumption list equals its sound transitive ledger.
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId)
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

Every headline theorem claimed in [capability-map.md](../capability-map.md) is pinned in [Feijoa/Audit.lean](../../Feijoa/Audit.lean) (`45` audited theorems as of Phase 2 `F2`), which [scripts/verify.sh](../../scripts/verify.sh) compiles and inspects mechanically:

1. **Zero `sorryAx`:** Any occurrence of `sorryAx` fails verification immediately.
2. **Zero compiler-trust escape hatches:** `Lean.ofReduceBool` and `Lean.trustCompiler` (introduced by `native_decide`) are forbidden in all audited theorems.
3. **Constructive core budget (ADR-05):** `Feijoa.Syntax`, `Feijoa.Rules`, `Feijoa.Kernel`, `Feijoa.Model` (`F1`–`F2`), `Feijoa.Frontend` (`List Char`/token core), and `Feijoa.Extract` theorems stay strictly within `[propext, Quot.sound]` (`43/45` theorems).
4. **Explicitly allowlisted boundary / model axioms:** `scripts/verify.sh` rejects `Classical.choice` everywhere except on its explicit `CLASSICAL_BOUNDARY_ALLOWLIST` (currently only the two UTF-8 `String` CLI wrappers `Feijoa.CLI.checkFiles_sound` and `Feijoa.CLI.extractFromFiles_sound`, per ADR-05). If `F3` semantic models require `Classical.choice`, they will be allowlisted separately under `Feijoa.Model` and never leak into the checker or extractor.
5. **No `partial`, `unsafe`, `sorry`, `admit`, `axiom`, or `native_decide` in mainline modules:** Checked mechanically by Gate `[5/7]` of `scripts/verify.sh` across all `43` mainline Lean files (along with forbidding any `import Feijoa.Experiments`).

## Negative test corpus (`FeijoaTests/Negative.lean` & `tests/extraction.sh`)

Soundness proofs catch bugs inside verified code, while negative tests catch bugs in specifications, unverified CLI wiring, and parser edge cases.

| Category | Mandatory negative tests | Fragment & Status |
| --- | --- | --- |
| Scope & syntax | Out-of-scope term/dim variables, shadowed dimension binders, trailing tokens, import cycles, missing imports, ambiguous unqualified imports | `F0` / `F1` (**active**) |
| Path boundaries | Left mismatch (`i = 0`), right mismatch (`i = 1`), extensional-only Boolean agreement (`if b then true else false` ≠ `b` judgmentally) | `F0` / `F1` (**active**) |
| Statement faithfulness | File where the **last declaration** is ill-typed (`BadLast.fj`); tampered statement/type mismatch | `F1` (**active**) |
| Fuel exhaustion | Deeply normalizing term or `com` cap check with small `--fuel` returns `.outOfFuel` (CLI exit `3`), never `.ok` (`0`) or `.error` (`1`) | `F1` / `F2` (**active**) |
| Cofibrations & Kan | Invalid cover `i = 0 ∨ i = 1` rejected in unrestricted `i`; uncovered `split`; non-agreeing system overlap (`BAD_OVERLAP`); diagonal cover/overlap mismatch; mismatched `com` cap (`BAD_CAP`); `abort` under satisfiable face; non-discrete `fhcom` | `F2` (**active**) |
| Assumptions, codecs & exports | Exporting a function depending directly/transitively on an `axiom` or `opaque`; malformed JSON codecs; live runtime cubical ops (`p @ 0` on variable, stuck `com`/`fhcom` → `LIVE_CUBICAL_OP`) | `F1` / `F2` (**active**) |
| Universes & paradoxes | `U 0 : U 0` / universe cycle rejected; Girard's paradox encoding rejected; invalid `Glue` equivalence rejected | `F3` (next) |

## Remaining Trusted Computing Base (TCB)

Even with `checkFiles_sound`, `Model.consistency`, and `Extract.extract_sound` proved in Lean, the following remain outside Lean's proof boundary and are explicitly tracked:

1. **Specification fidelity:** Whether `Feijoa.Rules` and `ParsesTo`/`ElaboratesTo` accurately express Cartesian cubical type theory and the intended `.fj` syntax (mitigated by [rule-sheet.md](rule-sheet.md), human review, and cross-checking against Loquat).
2. **Lean 4 kernel:** Verifies all Feijoa proofs (mitigated by standard Lean 4 release pinning and optional external Lean checkers such as Lean4Lean).
3. **Lean 4 compiler and C runtime (`lean -c`, `leanc`, libc):** Compiles both the `feijoa` binary and extracted executables.
4. **Thin IO driver (`Main.lean`):** Reads requested files from the OS, parses CLI flags, calls `checkFiles`/`extractFile`, and maps the result to an exit code (mitigated by keeping `Main.lean` tiny and covering every exit path with integration tests in `tests/`).
