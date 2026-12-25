# Correctness of the Theorem Prover

The principal correctness claim of Feijoa explains what a successful `feijoa check` guarantees about the **exact `.fj` files the author supplied**. A successful check must establish that every theorem in the accepted module graph has a valid cubical derivation of the statement written in the source file, resting only on the assumptions reported for it.

This document defines the top-level file-checking theorem, breaks the proof into verifiable Lean layers, specifies the `#print axioms` audit contract and negative test suite, and accounts for the remaining Trusted Computing Base (TCB).

## Top-level file-checking theorems (verified for `F1`–`F6b`)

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

Key consequences and explicit specification boundaries of this theorem:
- **No skipped declarations:** Clause 3 ensures a bug that drops the last declaration in a file cannot satisfy `checkFiles_sound`.
- **Statement faithfulness:** Clause 4 ties the checked core type directly to `cd.source` via the independent `ElaboratesDecl` specification. A buggy front end that substitutes `Unit` for a hard theorem and proves `tt : Unit` violates Clause 4.
- **No holes or partial checks:** `ParsesCharSource` and `ElaboratesDecl` for batch checking exclude unresolved holes (`?h`). Open goals, missing imports, or `.outOfFuel` outcomes can never return `.ok report`.
- **Character-to-token boundary (`lexChars`):** `ParsesCharSource cs m` is defined as `∃ toks, lexChars cs = .ok toks ∧ ParsesTokens toks m`. While `ParsesTokens` is an independent inductive grammar over token streams, `lexChars` itself defines the character-to-token boundary, so lexer defects are guarded by unit/negative tests rather than a second character-level grammar.
- **Assumption ledger coverage vs. minimality (`AssumptionsSound`):** `AssumptionsSound` proves sound coverage—every listed dependency is an `axiom`, every `axiom` lists itself, and every direct reference propagates its assumptions. Those clauses permit an overinclusive ledger (they guarantee no real dependency can be *omitted*, while exact minimality—the reverse implication from ledger membership to reachability—is checked empirically by tests rather than proved in the public theorem).

## Layered proof architecture

`checkFiles_sound` is assembled from six independent Lean theorems, one per layer:

| Layer | Module | Theorem | What it buys | Required for `feijoa check`? |
| --- | --- | --- | --- | --- |
| **1. Syntax & substitution** | `Feijoa.Syntax` | `subst_id`, `subst_comp`, `Ty.tsubst_dsubst_comm`/`Tm.tsubst_dsubst_comm` | Scoped dimension and term substitutions obey the algebraic laws required by all judgments | Yes (`F1+`) |
| **2. Cofibration entailment** | `Feijoa.Kernel.Cof` | `entailsDec_sound` (and `entailsDec_complete`) | Every face entailment accepted by the checker follows from the Cartesian cofibration rules | Yes (`F2+`) |
| **3. Evaluator & conversion** | `Feijoa.Kernel.Conv` | `whnfTy_sound`, `whnfTm_sound`, `convTy_sound`, `convTm_sound` | Every conversion accepted by weak-head reduction and comparison under `(S, Ψ, Φ, Γ)` is derivable in `TyEq` / `TmEq` | Yes (`F1+`) |
| **4. Kernel declaration check** | `Feijoa.Kernel.Check` | `checkDecl_sound` | Admitting a candidate declaration preserves `SigWf` and proves `HasType` of its body against its declared type | Yes (`F1+`) |
| **5. Front-end correspondence** | `Feijoa.Frontend` | `parseChars_sound`/`parseModuleTokens_sound`, `elabDecl_sound`, `loadModuleGraph_sound`, `checkSModules_sound` | Parsed AST, name resolution, and core declarations match the exact source strings and compute a sound transitive assumption summary | Yes (`F1+`) |
| **6. Top-level composition** | `Feijoa.CLI` | `checkFiles_sound` | Composes Layers 1–5 into the end-to-end guarantee on the pure CLI entry point | Yes (`F1+`) |

### Separate metatheoretic claims (not conflated with `checkFiles_sound`)

Three equally important properties have *different* proofs and are tracked separately in [capability-map.md](../capability-map.md):

1. **Adequacy & consistency of the logic (`Feijoa.Model`):** Proving `checkFiles_sound` only guarantees faithful implementation of `Feijoa.Rules`; an inconsistent rule set can still have a sound checker. Consistency (`∀ S, AssumptionFree S → SigWf S → ¬ ∃ t, HasType S · · · t Empty`) and ground adequacy (`⟦Nat⟧(0) ≃ Nat`) come from `Feijoa.Model` ([model.md](model.md)).
2. **Annotated bidirectional completeness (`Feijoa.Kernel.Complete`, verified in `M4.5`):** Proves fuel monotonicity (`OutcomeLe`) across every kernel pass, fuel-free bidirectional soundness (`BidirSig_sound`) and completeness (`checkDecl_complete`, `checkSig_complete`), and direct conversion-free canonical β-normal completeness (`canonSig_complete`), alongside the formal counterexample showing unrestricted raw declarative completeness is false (`unannotated_beta_redex_hasType` + `unannotated_beta_redex_uncheckable`, whereas the annotated form checks). Full open conversion completeness remains cleanly separated from v1.
3. **Faithful program extraction (`Feijoa.Extract`):** Proves that extracted code terminates and agrees with Feijoa's semantics on all valid post-compilation inputs ([extraction.md](extraction.md)).

### Transitioning from `V1` to `V2` elaborators without losing `checkFiles_sound`

In `V1`, the surface grammar is explicitly annotated, so `parseModuleTokens_sound` and `elabDecl_sound` verify the parser and elaborator directly (tested in [PoC 3](../pocs.md#poc-3-end-to-end-annotated-fj-file-checker-with-soundness)).

When `V2` adds implicit arguments, metavariable unification, `match`, and tactics, verifying the heuristic elaborator directly becomes impractical ([ADR-15](../decisions.md#adr-15-certifying-v2-elaborator-and-verified-skeleton-validator)). Instead, `V2` uses a **certifying front end** specified in [v2-elaborator.md](v2-elaborator.md):
- The untrusted total `V2` elaborator outputs canonical `V1` `SModule` declarations (`--emit-v1` prints the root module as readable `V1` `.fj` source).
- `Feijoa/Frontend/V2/Parser.lean` proves `loadV2ModuleGraph_sound` (`[propext, Quot.sound]`), establishing `V2ModuleGraphValid` and `ParsesV2CharSource` for every loaded `V2` module against the caller's exact input files.
- A small **verified skeleton validator** (`Feijoa/Frontend/V2/Validate.lean`, strictly `[propext, Quot.sound]`) proves `checkV2ModMatches_sound` and `checkV2ModsMatches_sound`, checking (a) declaration-type skeletons for **all** declarations (names, kinds, order, binders, heads, explicit arguments, implicit insertions strictly at declared `.implicit` slots, `El`/`lift`/code wrappers, explicit `_`, and binder-capture / dimension-escape guards on `eqPath`, `path`, `arrow`, and `prod`) and (b) computational body skeletons (`V2Matches`) for all term-bodied transparent `def` declarations (including exact 1-to-1 recursive argument matching, shadowing invalidation on `recCtx`/`letEnv`, live-use + type-annotation preservation on `letZeta`, and forbidding `by { ... }` inside transparent `def`).
- The existing verified `V1` `Resolve` + `Kernel` pipeline (`checkSModules`) checks the validated `V1` modules, yielding 7-clause `checkV2CharModules_sound` (`[propext, Quot.sound]`) and `CLI.checkV2Files_sound` (tying the caller's raw `V2` files via `V2ModuleGraphValid`, `ParsesV2CharSource`, and `V2ModsMatch` all the way to `ElaboratesDecl`, `SigWf`, and `AssumptionsSound`) without trusting unification, `match` compilation, or tactics. `feijoa check --v1-strict` remains available to bypass `V2` parsing entirely (including on `--emit-v1` output).
- **What a `V2` acceptance does and does not establish (2026-11-26 review).** `V2ModsMatch` is a *skeleton match*: the `V1` module the kernel checked agrees with the author's text on declaration names, kinds and order, binders, heads and explicit arguments. The elaborator still chooses implicit arguments, omitted motives, `_`, lambda domains the author left out, and the carrier of `a = b`; the kernel checks that those choices are well typed, not that they are the ones the author had in mind. `feijoa check --emit-v1` prints the checked module and is the statement of record. The review also found that the match was weaker than this description in two ways: a `V1`-only induction-hypothesis binder could capture an author's variable (defect `D4`), and a zeta-expanded `let` could be captured under a later binder (defect `D5`), so that an accepted file stated or computed something else. Both are closed in the relation itself; the rules are in [v2-elaborator.md](v2-elaborator.md#binder-hygiene-defects-d4d5). The pinned statement of `checkV2CharModules_sound` did not change — the predicate `V2ModsMatch` inside it became stronger — which is why a signature pin alone could not have caught the defect: a pin fixes the *statement*, and the meaning of the predicates it mentions has to be tested separately (renaming invariance, [testing.md §5](../testing.md#5-test-design-lessons-from-the-2026-11-26-review)).
- **Phase 7b (`V3`) cache & incremental prefix soundness ([v3-tooling.md](v3-tooling.md), [ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture)):** `feijoa check --cache-dir` without `--trust-cache` runs `checkV2Files` on the sources since 2026-12-04, and reads no object as a hint, so the disk cache cannot make it accept anything the uncached check rejects (`checkV2Files_sound` covers it); gate `[4/7]` fails if `Main.lean` names a hinted checker. Before that it passed cached objects as hints to the strict hinted checker. Its theorems, `checkV2CharModulesWithHints_sound`, `checkV2CharModulesWithHintsStrict_sound` and `CLI.checkV2FilesWithHintsStrict_sound`, preserve all 7 clauses, but their `V2ModsMatch` lets a hint choose the `V1` term at a projection, an implicit argument or a wildcard, and forged objects made sources check that batch rejects (#154, #225). In-memory LSP incremental checking is backed by `checkSModules_resume_sound` and `checkDeclPrefix_resume_sound` (`[propext, Quot.sound]`). The server's checked verdict is proved sound (`analyzeDocument_checkedOk_sound`, #138) and, for a cold document, complete (`analyzeDocument_checkedOk_complete_cold`, over the `[propext, Quot.sound]` core `checkV2CharModules_coldPath`, #205). The opt-in `feijoa check --trust-cache` (issue #57) is the one batch path outside these theorems: it counts matching cached modules as checked without the validator or kernel, so no soundness theorem covers it. `CLI.checkV2FilesTrusted_agrees` and `CLI.checkV2FilesTrusted_untrusted` state what holds instead: it returns the hinted checker's report whenever that one accepts with the same hints, and with nothing trusted it is the hinted checker. Its output names every trusted module ([v3-tooling.md §3.3](v3-tooling.md#33-trusted-cache---trust-cache-opt-in-issue-57)).

## Axiom audit contract (`Feijoa/Audit.lean`)

Every headline theorem claimed in [capability-map.md](../capability-map.md) is audited in [Feijoa/Audit.lean](../../Feijoa/Audit.lean) (the authoritative live theorem inventory), which [scripts/verify.sh](../../scripts/verify.sh) compiles and inspects mechanically. Note that `#print axioms` audits **Lean host axioms** (`propext`, `Quot.sound`, `Classical.choice`), which are independent of object-language `axiom` declarations inside `.fj` files:

1. **Zero `sorryAx`:** Any occurrence of `sorryAx` fails verification immediately.
2. **Zero compiler-trust escape hatches:** the axiom that `native_decide` adds for each computation (a `_native` name component since Lean 4.35, replacing `Lean.ofReduceBool` and `Lean.trustCompiler`) is forbidden in all audited theorems, and Gate `[5/7]` additionally forbids `implemented_by`, `extern`, `csimp`, and `opaque` across all mainline Lean files.
3. **Constructive core budget (ADR-05):** `Feijoa.Syntax` (including `Lvl.leDec_iff`/`eqDec_iff`/`ltDec_iff`/`exists_ne_of_not_eqv`), `Feijoa.Rules` (including `LSubst.lean` and syntactic presupposition), `Feijoa.Kernel` (`L1`–`L5`), `Feijoa.Model` (`F1`–`F6b`, including `universe_level_disjoint` on open levels, full recursive `ObsTy` `adequacy_obs`/`adequacy_obs_eq`, `sum_inl_inr_disjoint`, `circle_loop_refl_path_empty`, `susp_s1_surf_refl_path_empty`, `trunc_empty_empty`, `trunc_no_choice_bool`, `id_bool_disjoint`, and `id_s1_not_uip`), `Feijoa.Frontend` (`V1` and `V2` char/token/validator cores), `Feijoa.Extract` (including `extractToIRWith_noPreconds_sound` and strict-JSON codec round-trips), and the constructive `Feijoa.Bridge` core theorems (`extractWith_semantic_adequacy`, `extractV2CharModules_semantic_adequacy`) stay strictly within `[propext, Quot.sound]`.
4. **Explicitly allowlisted boundary axioms:** `scripts/verify.sh` rejects `Classical.choice` everywhere except on its explicit `CLASSICAL_BOUNDARY_ALLOWLIST`: the UTF-8 `String` CLI/Bridge wrappers `Feijoa.CLI.checkFiles_sound`, `Feijoa.CLI.checkV2Files_sound`, `Feijoa.CLI.checkV2FilesWithHintsStrict_sound`, `Feijoa.CLI.extractFromFiles_sound`, `Feijoa.CLI.extractV2FromFiles_sound`, and `Feijoa.Bridge.extractV2FromFiles_semantic_adequacy` (ADR-05; the list in the script is authoritative).
5. **Explicit signature pin coverage, DAG enforcement & gate self-tests:** Every `#print axioms` declaration in `Feijoa/Audit.lean` (authoritative live count owned by `Feijoa/Audit.lean` + `scripts/verify.sh`) carries a matching explicit `example : <exact type> :=` signature pin verified 1-to-1 against Gate `[4/7]`'s `REQUIRED_THEOREMS` inventory. Gate `[5/7]` mechanically enforces every inter-layer DAG edge (`ALLOWED_LAYER_IMPORTS`) alongside the keyword/escape-hatch and `Feijoa.Experiments` bans across all mainline Lean files, and runs [`scripts/test-verify-gates.sh`](../../scripts/test-verify-gates.sh) to verify Gates `[4/7]` and `[5/7]` reject planted violations.
6. **Production entry points (`M10.0r`, defect `D6`):** Gate `[4/7]` holds a map `PRODUCTION_ENTRY_THEOREMS` from every pure function that `Main.lean` calls on an accepting path (`checkFiles`, `checkV2Files`, `checkV2FilesTrusted`, `extractFromFiles`, `extractV2FromFiles`, and since #216 `runExtracted`, which `feijoa extract --run` calls; any `runExtracted…` or `evalExtracted…` name it calls must be mapped too; since 2026-12-04 any name containing `WithHints` in `Main.lean` fails the gate) to the pinned theorem about that exact function. Since #138 a second map, `LSP_ENTRY_THEOREMS`, does the same for the entry points of `Feijoa/LSP/{Server,IO}.lean`. The gate fails if `Main.lean` calls an entry point missing from the map, if the mapped theorem is not required, or if `Feijoa/Audit.lean` has no pin mentioning the function. `inspectV2FileGoals` is listed as non-accepting: it only displays goals, and an empty goal list is followed by a full `checkV2Files`.
7. **What the gates do not cover:** a pin fixes a theorem's statement, not the meaning of the predicates in it; Gate `[5/7]` is a lexical scan for escape hatches and option settings in mainline files, with a raw-text net for attribute syntax; neither replaces reading a new predicate or an independent kernel replay.

## Negative test corpus (`FeijoaTests/Negative.lean` & `tests/extraction.sh`)

Soundness proofs catch bugs inside verified code, while negative tests catch bugs in specifications, unverified CLI wiring, and parser edge cases.

| Category | Mandatory negative tests | Fragment & Status |
| --- | --- | --- |
| Scope & syntax | Out-of-scope term/dim variables, shadowed dimension binders, trailing tokens, import cycles, missing imports, ambiguous unqualified imports | `F0` / `F1` (**active**) |
| Path boundaries | Left mismatch (`i = 0`), right mismatch (`i = 1`), extensional-only Boolean agreement (`if b then true else false` ≠ `b` judgmentally) | `F0` / `F1` (**active**) |
| Statement faithfulness | File where the **last declaration** is ill-typed (`BadLast.fj`); tampered statement/type mismatch | `F1` (**active**) |
| Fuel & import budgets | Deeply normalizing term or `com` cap check with small `--fuel` returns `.outOfFuel` (CLI exit `3`); exceeding `--max-imports` returns `IMPORT_LIMIT_EXCEEDED` (exit `3`, never `MISSING_MODULE`), while genuinely missing imports return `MISSING_MODULE` (exit `1`) | `F1` / `F2` (**active**) |
| Cofibrations & Kan | Invalid cover `i = 0 ∨ i = 1` rejected in unrestricted `i`; uncovered `split`; non-agreeing system overlap (`BAD_OVERLAP`); diagonal cover/overlap mismatch; mismatched `com` cap (`BAD_CAP`); `abort` under satisfiable face; non-discrete `fhcom`; unannotated `fst (pair zero zero)` (`CANNOT_INFER`, also proved formally in `Complete.lean`) vs. annotated `fst ((zero, zero) : Sigma (x : Nat) * Nat)` | `F2` / `F4` (**active**) |
| Assumptions, codecs & exports | Exporting a function depending directly/transitively on an `axiom` (even inside erased proof fields: `ENTRY_HAS_ASSUMPTIONS`, opt-in `--allow-erased-assumptions`; live axioms still fail `DEPENDS_ON_AXIOM`) or `opaque`; malformed JSON codecs (incl. malformed list JSON); live runtime cubical ops (`p @ 0` on variable, stuck `com`/`fhcom`, strict `dynUA`, `dynNatUA --lift-bool`, live `Circle.winding` → `LIVE_CUBICAL_OP`); same-typed entry selection (`fZero` vs. `fOne`) | `F1`–`F4` (**active**) |
| Universes & paradoxes | `U 0 : U 0` / universe cycle (`INVALID_UNIVERSE_LEVEL`) rejected; self-membership and impredicative `Π` encodings rejected; level mismatches, invalid `Glue` equivalence (`GLUE_EQUIV_MISMATCH`), and `BAD_GLUE_BOUNDARY` rejected | `F3` (**active**) |
| Lists & Circle HIT `S¹` | Unannotated `nil`/`cons` (`CANNOT_INFER`), `listRec` non-list scrutinee, `s1Rec` left/right boundary mismatch (`PATH_BOUNDARY_MISMATCH`), `s1Rec` non-`S1` scrutinee, `convTm` rejecting `loop ≡ refl`, unbound dim in `loop`, `S1`/`base` position errors | `F4` (**active**) |
| Parameterized HITs `Susp` & `Trunc` | Unannotated `north`/`south`/`merid`/`inTrunc`/`squash` (`NOT_SUSP`/`NOT_TRUNC`), `suspRec`/`truncRec` boundary mismatches (`PATH_BOUNDARY_MISMATCH`), `convTm` rejecting `north ≡ south` & `surf ≡ refl`, `openSuspBit`/`openTruncUnit` (`LIVE_CUBICAL_OP`), plus 12 adversarial `Validate.lean` bypass regressions (statement/constructor tampering and `let`-shadowing through `match`/`suspRec`/`truncRec`) | `F5` (**active**) |
| Declaration-level universe polymorphism | Out-of-scope level vars (`UNKNOWN_LEVEL_VAR`), duplicate level params (`DUPLICATE_LEVEL_PARAM`), wrong level arity (`LEVEL_ARITY_MISMATCH`), unsolved phantom level metas (`UNSOLVED_LEVEL_META`), `U u ≡ U (succ u)` / `U u ≡ U v` separation, direct extraction of polymorphic `def` (`NON_DATA_EXPORT_TYPE`), plus 7 adversarial `Validate.lean` universe-tampering regressions | `F5b` (**active**) |
| Swan's identity type `Id` | Non-`Id` targets (`NOT_ID`), non-constant `idIn φ p` (`BAD_ID_CONSTANT`), `openIdUse` (`LIVE_CUBICAL_OP`), `convTm` rejecting `Id Bool true false` & `loopId ≡ reflId`, plus 6 adversarial `Validate.lean` Swan `Id` bypass regressions (`40d`–`40i`) | `F5c` (**active**) |
| `V2` validator & source graph | Adversarial kernel-valid tampered `V1` pairs (`eqPath`/`path` dim capture, `prod`/`arrow` binder capture, `recSelfCall` argument-dropping and shadowing, `letEnv` shadowing, dropped unused `let` and bogus-type `letZeta`, plus `Susp`/`Trunc`/`F5b` universe/`F5c` `Id` suites), `tacticInTransparentDef`, scope/face-escaping metas, HoTT-unsafe `rewrite`, and `¬ V2ModuleGraphValid _ _ []` | `V2` (**active**) |
| Binder hygiene & renaming invariance (`D4`/`D5`) | `V1`-only induction-hypothesis binder capturing a parameter (in a `def` body and in a theorem statement); zeta-`let` captured under a lambda, a `match` pattern binder, a chain of `let`s, and a dimension binder; a `let` name matched against an outer variable; a `let` shadowing the recursive function. Property test: renaming a bound variable never changes a verdict (`tests/alpha_invariance.py`) | `V2` (**active**, `FeijoaTests/V2.lean` §46) |
| Entry-point parity & boundaries (`D7`–`D10`) | Agent tools vs. batch check on accepted / rejected / open-goal / unfinished-tactic files; working directory not an import root; unwritable cache; LSP frame without a usable length; symlinked socket directory; `--timeout-ms` expiry vs. `--fuel` exhaustion | `V3` / CLI (**active**, `tests/boundaries.sh`) |
| Verification gates & CLI | `scripts/test-verify-gates.sh` planted gate violations; `--json` usage errors, conflicting flags (`--emit-v1` + `--json`/`--goals`, `--v1-strict` + `--goals`), and invalid UTF-8 stdin on standalone extracted binaries | `F1`–`V2` (**active**) |

## Remaining Trusted Computing Base (TCB)

Even with `checkFiles_sound`, `Model.consistency`, and `Extract.extract_sound` proved in Lean, the following remain outside Lean's proof boundary and are explicitly tracked:

1. **Specification fidelity:** Whether `Feijoa.Rules`, `lexChars`, `ParsesTokens`, and `ElaboratesDecl` accurately express Cartesian cubical type theory and the intended `.fj` syntax (mitigated by [rule-sheet.md](rule-sheet.md), human review, negative tests, and cross-checking against Loquat).
2. **Lean 4 kernel:** Verifies all Feijoa proofs (mitigated by standard Lean 4 release pinning and optional external Lean checkers such as Lean4Lean).
3. **Lean 4 compiler and C runtime (`lean -c`, `leanc`, libc):** Compiles both the `feijoa` binary and extracted executables.
4. **Emitter & standalone packaging (`EmitLean.lean`):** While `extractFromFiles_sound` proves `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry and standalone mode embeds the exact verified `Feijoa/Extract/Runtime.lean` source verbatim via `include_str`, `--verify` checks `exported = IRExpr.eval exportedIR ()` by an `Eq.refl` the kernel checks (`kernel_rfl`) between two printed expressions from the same in-memory `prog.ir` (leaving full source-to-`exportedIR` replay and the expression printer `emitIRExpr` outside Lean's kernel proof).
5. **Thin IO driver (`Main.lean`):** Reads requested files and deduplicated transitive imports from the OS (searching each `--root` in order and then the checked file's directory only, never the working directory; a module two roots offer is refused with `AMBIGUOUS_MODULE`), enforces the optional `--timeout-ms` wall-clock budget (configurable `--max-imports`, default `4096`, explicit exit-`3` `IMPORT_LIMIT_EXCEEDED` on exhaustion), parses CLI flags, calls `checkFiles`/`extractFromFiles`, and maps results to exit codes (`check` exits through `CheckOutcome.exitCode`, whose properties are pinned, #204).
