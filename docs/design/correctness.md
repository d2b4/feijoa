# Correctness of the Theorem Prover

When `feijoa check` accepts a source file, each declaration in the reachable module graph has a derivation under Feijoa's rules. The report accounts for every axiom the derivation uses. A separate part of the proof relates the checked core declarations to the parsed source.

That relation matters when reading a theorem. The [validator](#why-the-elaborator-is-checked-not-verified) checks the explicit parts of the statement. If an author omits an argument, more than one well-typed choice may be possible. The command `feijoa check --emit-core` displays the checked root module for inspection.

These soundness theorems apply to accepted files. The checker can [reject valid input](../capability-map.md#4-open-defects). The [trusted computing base](#remaining-trusted-computing-base-tcb) includes the specification, Lean's kernel and toolchain, and the file and reporting code.

## Top-level file-checking theorems (verified for `F1`–`F6b`)

To keep the constructive core strictly free of Lean `4.36.0` UTF-8 `String` `Classical.choice` (ADR-05), file checking is factored into two matching theorems, both pinned in [Feijoa/Audit.lean](../../Feijoa/Audit.lean):

1. **Constructive char-stream core (`Feijoa.Frontend.Surface.checkSurfaceCharModules_sound`, strictly `[propext, Quot.sound]`):**
   Operates on `files : ModName → Option (List Char)`, `root : ModName`, and `fuel : Nat`.
2. **String-boundary CLI wrapper (`Feijoa.CLI.checkSurfaceFiles_sound`, `[propext, Classical.choice, Quot.sound]` allowlisted per ADR-05):**
   Wraps `files : ModulePath → Option String` by converting `String` via `.toList` and lifting all seven clauses directly:

```lean
-- Exact audited shape in Feijoa/Audit.lean:
theorem checkSurfaceFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {fuel : Nat}
    {report : Surface.CheckSurfaceReport}
    (h : checkSurfaceFiles files root fuel = .ok report) :
    -- 1. Reachable module graph is finite, acyclic, and complete in `files`.
    Surface.SurfaceModuleGraphValid (filesToCharMap files) (pathToModName root) report.surfaceModules ∧
    -- 2. Every reachable file parses to the module recorded for it.
    (∀ m ∈ report.surfaceModules, ∃ src, files (modNameToPath m.name) = some src ∧
      Surface.ParsesSurfaceCharSource src.toList m) ∧
    -- 3. The core modules match the parsed ones: every declaration type, and every
    --    term-bodied transparent `def` body (statement faithfulness, first half).
    Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    -- 4. Every core declaration appears in the checked signature in dependency and
    --    declaration order (no silently skipped declarations).
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    -- 5. Every core declaration satisfies the elaboration relation for BOTH its type and
    --    its body (statement faithfulness, second half).
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    -- 6. The resulting global signature is derivable in Feijoa.Rules.
    SigWf report.coreReport.sig ∧
    -- 7. Every declaration's reported assumption list equals its sound transitive ledger.
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId)
```

Key consequences and explicit specification boundaries of this theorem:
- **No skipped declarations:** Clause 4 ensures a bug that drops the last declaration in a file cannot satisfy `checkSurfaceFiles_sound`.
- **Statement faithfulness:** Clause 3 ties each core declaration to the text the author wrote, and Clause 5 ties the checked core type to that declaration via the independent `ElaboratesDecl` specification. A buggy front end that substitutes `Unit` for a hard theorem and proves `tt : Unit` violates them.
- **No holes or partial checks:** `SurfaceModsMatch` and `ElaboratesDecl` for batch checking exclude unresolved holes (`?h`). Open goals, missing imports, or `.outOfFuel` outcomes can never return `.ok report`.
- **The parser defines the syntax:** `ParsesSurfaceCharSource cs m` is defined as `parseSurfaceChars cs = .ok m`, not by an independent grammar, so parser defects are guarded by tests ([elaborator.md](elaborator.md)).
- **Assumption ledger coverage vs. minimality (`AssumptionsSound`):** `AssumptionsSound` proves sound coverage—every listed dependency is an `axiom`, every `axiom` lists itself, and every direct reference propagates its assumptions. Those clauses permit an overinclusive ledger (they guarantee no real dependency can be *omitted*, while exact minimality—the reverse implication from ledger membership to reachability—is checked empirically by tests rather than proved in the public theorem).

## Layered proof architecture

`checkSurfaceFiles_sound` is assembled from six independent Lean theorems, one per layer:

| Layer | Module | Theorem | What it buys | Required for `feijoa check`? |
| --- | --- | --- | --- | --- |
| **1. Syntax & substitution** | `Feijoa.Syntax` | `subst_id`, `subst_comp`, `Ty.tsubst_dsubst_comm`/`Tm.tsubst_dsubst_comm` | Scoped dimension and term substitutions obey the algebraic laws required by all judgments | Yes (`F1+`) |
| **2. Cofibration entailment** | `Feijoa.Kernel.Cof` | `entailsDec_sound` (and `entailsDec_complete`) | Every face entailment accepted by the checker follows from the Cartesian cofibration rules | Yes (`F2+`) |
| **3. Evaluator & conversion** | `Feijoa.Kernel.Conv` | `whnfTy_sound`, `whnfTm_sound`, `convTy_sound`, `convTm_sound` | Every conversion accepted by weak-head reduction and comparison under `(S, Ψ, Φ, Γ)` is derivable in `TyEq` / `TmEq` | Yes (`F1+`) |
| **4. Kernel declaration check** | `Feijoa.Kernel.Check` | `checkDecl_sound` | Admitting a candidate declaration preserves `SigWf` and proves `HasType` of its body against its declared type | Yes (`F1+`) |
| **5. Front-end correspondence** | `Feijoa.Frontend` | `loadSurfaceModuleGraph_sound`, `checkSurfaceModsMatches_sound`, `elabDecl_sound`, `checkCoreModules_sound` | The parsed modules come from the exact source strings, the core modules match them, and name resolution yields the core declarations, with a sound transitive assumption summary | Yes (`F1+`) |
| **6. Top-level composition** | `Feijoa.CLI` | `checkSurfaceFiles_sound` | Composes Layers 1–5 into the end-to-end guarantee on the pure CLI entry point | Yes (`F1+`) |

### Separate metatheoretic claims (not conflated with `checkSurfaceFiles_sound`)

Three equally important properties have *different* proofs and are tracked separately in [capability-map.md](../capability-map.md):

1. **Adequacy & consistency of the logic (`Feijoa.Model`):** Proving `checkSurfaceFiles_sound` only guarantees faithful implementation of `Feijoa.Rules`; an inconsistent rule set can still have a sound checker. Consistency (`∀ S, AssumptionFree S → SigWf S → ¬ ∃ t, HasType S · · · t Empty`) and ground adequacy (`⟦Nat⟧(0) ≃ Nat`) come from `Feijoa.Model` ([model.md](model.md)).
2. **Annotated bidirectional completeness (`Feijoa.Kernel.Complete`, verified in `M4.5`):** Proves fuel monotonicity (`OutcomeLe`) across every kernel pass, fuel-free bidirectional soundness (`BidirSig_sound`) and completeness (`checkDecl_complete`, `checkSig_complete`), and direct conversion-free canonical β-normal completeness (`canonSig_complete`), alongside the formal counterexample showing unrestricted raw declarative completeness is false (`unannotated_beta_redex_hasType` + `unannotated_beta_redex_uncheckable`, whereas the annotated form checks). Full open conversion completeness remains cleanly separated from v1.
3. **Faithful program extraction (`Feijoa.Extract`):** Proves that extracted code terminates and agrees with Feijoa's semantics on all valid post-compilation inputs ([extraction.md](extraction.md)).

### Why the elaborator is checked, not verified

The core language is explicitly annotated, so `elabDecl_sound` verifies its name resolution and elaboration directly.

The surface language has implicit arguments, metavariable unification, `match`, and tactics, and verifying its heuristic elaborator directly is impractical ([ADR-15](../decisions.md#adr-15-untrusted-v2-elaborator-with-a-verified-validator)). Instead, Feijoa uses **translation validation**, specified in [elaborator.md](elaborator.md):
- The untrusted total elaborator outputs canonical core `CoreModule` declarations (`--emit-core` prints the root module as readable core text).
- `Feijoa/Frontend/Surface/Parser.lean` proves `loadSurfaceModuleGraph_sound` (`[propext, Quot.sound]`), establishing `SurfaceModuleGraphValid` and `ParsesSurfaceCharSource` for every loaded surface module against the caller's exact input files.
- A small **verified validator** (`Feijoa/Frontend/Surface/Validate.lean`, strictly `[propext, Quot.sound]`) proves `checkSurfaceModMatches_sound` and `checkSurfaceModsMatches_sound`, checking (a) declaration-type skeletons for **all** declarations (names, kinds, order, binders, heads, explicit arguments, implicit insertions strictly at declared `.implicit` slots, `El`/`lift`/code wrappers, explicit `_`, and variables that are the numbers of the author's binders) and (b) computational body skeletons (`Numbered.Body`) for all term-bodied transparent `def` declarations (including exact 1-to-1 recursive argument matching, names looked up in the list of the author's binders, live-use + type-annotation preservation on `letZeta`, and forbidding `by { ... }` inside transparent `def`).
- The existing verified core `Resolve` + `Kernel` pipeline (`checkCoreModules`) checks the validated core modules, yielding 7-clause `checkSurfaceCharModules_sound` (`[propext, Quot.sound]`) and `CLI.checkSurfaceFiles_sound` (tying the caller's raw source files via `SurfaceModuleGraphValid`, `ParsesSurfaceCharSource`, and `SurfaceModsMatch` all the way to `ElaboratesDecl`, `SigWf`, and `AssumptionsSound`) without trusting unification, `match` compilation, or tactics. Until 2026-12-27 a separately verified parser could also read the printed core and recheck it without the surface parser; [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) removed it.
- **What an acceptance does and does not establish (2026-11-26 review).** `SurfaceModsMatch` is a *skeleton match*: the core module the kernel checked agrees with the author's text on declaration names, kinds and order, binders, heads and explicit arguments. The elaborator still chooses implicit arguments, omitted motives, `_`, lambda domains the author left out, and the carrier of `a = b`; the kernel checks that those choices are well typed, not that they are the ones the author had in mind. `feijoa check --emit-core` prints the checked module and is the statement of record. The review also found that the match was weaker than this description in two ways: a core-only induction-hypothesis binder could capture an author's variable (defect `D4`), and a zeta-expanded `let` could be captured under a later binder (defect `D5`), so that an accepted file stated or computed something else. Both are closed in the relation itself; the rules are in [elaborator.md](elaborator.md#binder-hygiene-defects-d4d5). The pinned statement of `checkSurfaceCharModules_sound` did not change — the predicate `SurfaceModsMatch` inside it became stronger — which is why a signature pin alone could not have caught the defect: a pin fixes the *statement*, and the meaning of the predicates it mentions has to be tested separately (renaming invariance, [testing.md §5](../testing.md#5-test-design-lessons-from-the-2026-11-26-review)).
- **Incremental checking in `feijoa lsp` ([agent-tooling.md](agent-tooling.md)):** resuming from a checked prefix is backed by `checkCoreModules_resume_sound` and `checkDeclPrefix_resume_sound` (`[propext, Quot.sound]`). The server's checked verdict is proved sound (`analyzeDocument_checkedOk_sound`, #138) and, for a cold document, complete (`analyzeDocument_checkedOk_complete_cold`, over the `[propext, Quot.sound]` core `checkSurfaceCharModules_coldPath`, #205).
- **Hinted checking is for tests:** `checkSurfaceCharModulesWithHints` and its strict variant take core modules from the caller instead of the elaborator. Their theorems keep all 7 clauses, but `SurfaceModsMatch` lets a hint choose the core term at a projection, an implicit argument or a wildcard (#154, #225), so no command calls them; gate `[4/7]` fails if `Main.lean` names one.

## Axiom audit contract (`Feijoa/Audit.lean`)

Every headline theorem claimed in [capability-map.md](../capability-map.md) is audited in [Feijoa/Audit.lean](../../Feijoa/Audit.lean) (the authoritative live theorem inventory), which [scripts/verify.sh](../../scripts/verify.sh) compiles and inspects mechanically. Note that `#print axioms` audits **Lean host axioms** (`propext`, `Quot.sound`, `Classical.choice`), which are independent of object-language `axiom` declarations inside `.fj` files:

1. **Zero `sorryAx`:** Any occurrence of `sorryAx` fails verification immediately.
2. **Zero compiler-trust escape hatches:** the axiom that `native_decide` adds for each computation (a `_native` name component since Lean 4.35, replacing `Lean.ofReduceBool` and `Lean.trustCompiler`) is forbidden in all audited theorems, and Gate `[5/7]` additionally forbids `implemented_by`, `extern`, `csimp`, and `opaque` across all mainline Lean files.
3. **Constructive core budget (ADR-05):** `Feijoa.Syntax` (including `Lvl.leDec_iff`/`eqDec_iff`/`ltDec_iff`/`exists_ne_of_not_eqv`), `Feijoa.Rules` (including `LSubst.lean` and syntactic presupposition), `Feijoa.Kernel` (`L1`–`L5`), `Feijoa.Model` (`F1`–`F6b`, including `universe_level_disjoint` on open levels, full recursive `ObsTy` `adequacy_obs`/`adequacy_obs_eq`, `sum_inl_inr_disjoint`, `circle_loop_refl_path_empty`, `susp_s1_surf_refl_path_empty`, `trunc_empty_empty`, `trunc_no_choice_bool`, `id_bool_disjoint`, and `id_s1_not_uip`), `Feijoa.Frontend` (the surface lexer, parser and validator, and the core resolver), `Feijoa.Extract` (including `extractToIRWith_noPreconds_sound` and strict-JSON codec round-trips), and the constructive `Feijoa.Bridge` core theorems (`extractWith_semantic_adequacy`, `extractSurfaceCharModules_semantic_adequacy`) stay strictly within `[propext, Quot.sound]`.
4. **Explicitly allowlisted boundary axioms:** `scripts/gates/axioms.py` rejects `Classical.choice` everywhere except on its explicit `CLASSICAL_BOUNDARY_ALLOWLIST`: the UTF-8 `String` CLI/Bridge wrappers `Feijoa.CLI.checkSurfaceFiles_sound`, `Feijoa.CLI.extractSurfaceFromFiles_sound`, and `Feijoa.Bridge.extractSurfaceFromFiles_semantic_adequacy` (ADR-05; the list in the script is authoritative).
5. **Explicit signature pin coverage, DAG enforcement & gate self-tests:** Every `#print axioms` declaration in `Feijoa/Audit.lean` (authoritative live count owned by `Feijoa/Audit.lean` + `scripts/gates/axioms.py`) carries a matching explicit `example : <exact type> :=` signature pin verified 1-to-1 against Gate `[4/7]`'s `REQUIRED_THEOREMS` inventory. Gate `[5/7]` mechanically enforces every inter-layer DAG edge (`ALLOWED_LAYER_IMPORTS`) alongside the keyword/escape-hatch and `Feijoa.Experiments` bans across all mainline Lean files, and runs [`scripts/test-verify-gates.sh`](../../scripts/test-verify-gates.sh) to verify Gates `[4/7]` and `[5/7]` reject planted violations.
6. **Production entry points (`M10.0r`, defect `D6`):** Gate `[4/7]` holds a map `PRODUCTION_ENTRY_THEOREMS` from every pure function that `Main.lean` calls on an accepting path (`checkSurfaceFiles`, `extractSurfaceFromFiles`, and since #216 `runExtracted`, which `feijoa extract --run` calls; any `runExtracted…` or `evalExtracted…` name it calls must be mapped too; since 2026-12-04 any name containing `WithHints` in `Main.lean` fails the gate) to the pinned theorem about that exact function. Since #138 a second map, `LSP_ENTRY_THEOREMS`, does the same for the entry points of `Feijoa/LSP/Server.lean`, which the gate finds by their names. The server's loop in `Feijoa/LSP/IO.lean` is `IO`, so no theorem is about it. Since #612 it keeps a `Session`: a state together with a proof that the server reaches it, from its first state and through the two functions that answer a message. Lean refuses a session in any other state, and `Session.inv` proves the server's invariant for every session. The gate checks that the loop has this variable and calls no entry point itself. The gate fails if `Main.lean` calls an entry point missing from the map, if the mapped theorem is not required, or if `Feijoa/Audit.lean` has no pin mentioning the function. `inspectSurfaceFileGoals` is listed as non-accepting: it only displays goals, and an empty goal list is followed by a full `checkSurfaceFiles`.
7. **What the gates do not cover:** a pin fixes a theorem's statement, not the meaning of the predicates in it; Gate `[5/7]` is a lexical scan for escape hatches and option settings in mainline files, with a raw-text net for attribute syntax; neither replaces reading a new predicate or an independent kernel replay. No theorem and no gate says that the server's loop sends the client the replies that the functions of `Session` return, or that it gives them the files that are on disk.

## Negative test corpus (`FeijoaTests/Negative.lean` & `tests/extraction.sh`)

Soundness proofs catch bugs inside verified code, while negative tests catch bugs in specifications, unverified CLI wiring, and parser edge cases.

| Category | Mandatory negative tests | Fragment & Status |
| --- | --- | --- |
| Scope & syntax | Out-of-scope term/dim variables, shadowed dimension binders, trailing tokens, import cycles, missing imports, ambiguous unqualified imports | `F1` (**active**) |
| Path boundaries | Left mismatch (`i = 0`), right mismatch (`i = 1`), extensional-only Boolean agreement (`if b then true else false` ≠ `b` judgmentally) | `F1` (**active**) |
| Statement faithfulness | File where the **last declaration** is ill-typed (`BadLast.fj`); tampered statement/type mismatch | `F1` (**active**) |
| Fuel & import budgets | Deeply normalizing term or `com` cap check with small `--fuel` returns `.outOfFuel` (CLI exit `3`); exceeding `--max-imports` returns `IMPORT_LIMIT_EXCEEDED` (exit `3`, never `MISSING_MODULE`), while genuinely missing imports return `MISSING_MODULE` (exit `1`) | `F1` / `F2` (**active**) |
| Cofibrations & Kan | Invalid cover `i = 0 ∨ i = 1` rejected in unrestricted `i`; uncovered `split`; non-agreeing system overlap (`BAD_OVERLAP`); diagonal cover/overlap mismatch; mismatched `com` cap (`BAD_CAP`); `abort` under satisfiable face; non-discrete `fhcom`; unannotated `fst (pair zero zero)` (`CANNOT_INFER`, also proved formally in `Complete.lean`) vs. annotated `fst ((zero, zero) : Sigma (x : Nat) * Nat)` | `F2` / `F4` (**active**) |
| Assumptions, codecs & exports | Exporting a function depending directly/transitively on an `axiom` (even inside erased proof fields: `ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`; live axioms still fail `DEPENDS_ON_AXIOM`) or `opaque`; malformed JSON codecs (incl. malformed list JSON); live runtime cubical ops (`p @ 0` on variable, stuck `com`/`fhcom`, strict `dynUA`, `dynNatUA --lift-bool`, live `Circle.winding` → `LIVE_CUBICAL_OP`); same-typed entry selection (`fZero` vs. `fOne`) | `F1`–`F4` (**active**) |
| Universes & paradoxes | `U 0 : U 0` / universe cycle (`INVALID_UNIVERSE_LEVEL`) rejected; self-membership and impredicative `Π` encodings rejected; level mismatches, invalid `Glue` equivalence (`GLUE_EQUIV_MISMATCH`), and `BAD_GLUE_BOUNDARY` rejected | `F3` (**active**) |
| Lists & Circle HIT `S¹` | Unannotated `nil`/`cons` (`CANNOT_INFER`), `listRec` non-list scrutinee, `s1Rec` left/right boundary mismatch (`PATH_BOUNDARY_MISMATCH`), `s1Rec` non-`S1` scrutinee, `convTm` rejecting `loop ≡ refl`, unbound dim in `loop`, `S1`/`base` position errors | `F4` (**active**) |
| Parameterized HIT `Trunc` | Unannotated `inTrunc`/`squash` (`NOT_TRUNC`), `truncRec` boundary mismatches (`PATH_BOUNDARY_MISMATCH`), `convTm` rejecting that a suspension's poles are equal & `surf ≡ refl`, `openSuspBit`/`openTruncBit` (`LIVE_CUBICAL_OP`), plus 6 adversarial `Validate.lean` bypass regressions (statement/constructor tampering and `let`-shadowing through `match`/`truncRec`) | `F5` (**active**) |
| Declaration-level universe polymorphism | Out-of-scope level vars (`UNKNOWN_LEVEL_VAR`), duplicate level params (`DUPLICATE_LEVEL_PARAM`), wrong level arity (`LEVEL_ARITY_MISMATCH`), unsolved phantom level metas (`UNSOLVED_LEVEL_META`), `U u ≡ U (succ u)` / `U u ≡ U v` separation, direct extraction of polymorphic `def` (`NON_DATA_EXPORT_TYPE`), plus 7 adversarial `Validate.lean` universe-tampering regressions | `F5b` (**active**) |
| Swan's identity type `Id` | Non-`Id` targets (`NOT_ID`), non-constant `idIn φ p` (`BAD_ID_CONSTANT`), `openIdUse` (`LIVE_CUBICAL_OP`), `convTm` rejecting `Id Bool true false` & `loopId ≡ reflId`, plus 6 adversarial `Validate.lean` Swan `Id` bypass regressions (`40d`–`40i`) | `F5c` (**active**) |
| Validator & source graph | Adversarial kernel-valid tampered core pairs (`eqPath`/`path` dim capture, `prod`/`arrow` binder capture, `recSelfCall` argument-dropping and shadowing, `letEnv` shadowing, dropped unused `let` and bogus-type `letZeta`, plus `Trunc`/`F5b` universe/`F5c` `Id` suites), `tacticInTransparentDef`, scope/face-escaping metas, HoTT-unsafe `rewrite`, and `¬ SurfaceModuleGraphValid _ _ []` | Surface front end (**active**) |
| Binder hygiene & renaming invariance (`D4`/`D5`) | Core-only induction-hypothesis binder capturing a parameter (in a `def` body and in a theorem statement); zeta-`let` captured under a lambda, a `match` pattern binder, a chain of `let`s, and a dimension binder; a `let` name matched against an outer variable; a `let` shadowing the recursive function. Property test: renaming a bound variable never changes a verdict (`tests/alpha_invariance.py`) | Surface front end (**active**, `FeijoaTests/Surface.lean` §46) |
| Entry-point parity & boundaries (`D7`–`D10`) | Agent tools vs. batch check on accepted / rejected / open-goal / unfinished-tactic files; working directory not an import root; LSP frame without a usable length; symlinked socket directory; `--timeout-ms` expiry vs. `--fuel` exhaustion | Agent server / CLI (**active**, `tests/boundaries.sh`) |
| Verification gates & CLI | `scripts/test-verify-gates.sh` planted gate violations; `--json` usage errors, conflicting flags (`--emit-core` + `--json`/`--goals`), and invalid UTF-8 stdin on standalone extracted binaries | All (**active**) |

## Remaining Trusted Computing Base (TCB)

Even with `checkSurfaceFiles_sound`, `Model.consistency`, and `Extract.extract_sound` proved in Lean, the following remain outside Lean's proof boundary and are explicitly tracked:

1. **Specification fidelity:** Whether `Feijoa.Rules`, `parseSurfaceChars`, `Numbered.Matches`, and `ElaboratesDecl` accurately express Cartesian cubical type theory and the intended `.fj` syntax (mitigated by [rule-sheet.md](rule-sheet.md), human review, negative tests, and cross-checking against Loquat). Whoever reads printed core (`--emit-core`) also trusts `coreExprToETm`, the function that reads the names back as numbers: the printer shows only text whose names read back as the checked core ([ADR-31](../decisions/adr-31-numbered-core-variables.md)).
2. **Lean 4 kernel:** Verifies all Feijoa proofs (mitigated by standard Lean 4 release pinning and optional external Lean checkers such as Lean4Lean).
3. **Lean 4 compiler and C runtime (`lean -c`, `leanc`, libc):** Compiles both the `feijoa` binary and extracted executables.
4. **Emitter & standalone packaging (`EmitLean.lean`):** While `extractSurfaceFromFiles_sound` proves `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry and standalone mode embeds the exact verified `Feijoa/Extract/Runtime.lean` source verbatim via `include_str`, `--verify` checks `exported = IRExpr.eval exportedIR ()` by an `Eq.refl` the kernel checks (`kernel_rfl`) between two printed expressions from the same in-memory `prog.ir` (leaving full source-to-`exportedIR` replay and the expression printer `emitIRExpr` outside Lean's kernel proof).
5. **Thin IO driver (`Main.lean`):** Reads requested files and deduplicated transitive imports from the OS (searching each `--root` in order and then the checked file's directory only, never the working directory; a module two roots offer is refused with `AMBIGUOUS_MODULE`), enforces the optional `--timeout-ms` wall-clock budget (configurable `--max-imports`, default `4096`, explicit exit-`3` `IMPORT_LIMIT_EXCEEDED` on exhaustion), parses CLI flags, calls `checkSurfaceFiles`/`extractSurfaceFromFiles`, and maps results to exit codes (`check` exits through `CheckOutcome.exitCode`, whose properties are pinned, #204).
