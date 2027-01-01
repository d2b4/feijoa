# Elaborator & Tactics

> **Status:** **Implemented and verified across `F1`–`F6b`** (`Feijoa/Frontend/Surface/`, including `structure`/`extends`/`.field`, `section`, import controls, `ring`/`linarith` tactics, and ADR-19 restricted instance arguments). For live status and open defects, see [capability-map.md](../capability-map.md); for the complete surface grammar, see [surface-grammar.md](surface-grammar.md).

This document specifies Feijoa's **surface front end** (`Feijoa/Frontend/Surface/`): an ergonomic surface language, scoped cubical metavariable elaborator, pattern-matching compiler, and batch tactic engine backed by a small **verified validator** for statements and definition bodies and Feijoa's existing verified core checker ([ADR-07](../decisions.md#adr-07-surface-to-core-verification-boundary), [ADR-15](../decisions.md#adr-15-untrusted-v2-elaborator-with-a-verified-validator)).

The main rule of the surface front end is **zero kernel expansion**: `Feijoa/Syntax/`, `Feijoa/Rules/`, `Feijoa/Kernel/`, `Feijoa/Model/`, and `Feijoa/Extract/` remain untouched by surface sugar. Every surface feature lowers into canonical core `CoreModule` AST (and optionally prints canonical core text via `--emit-core`), validated first for structural correspondence against what the author wrote and then checked by the verified `F1`–`F6b` cubical kernel.

---

## 1. Empirical Motivation from Fully Explicit Examples

Inspecting Feijoa's checked explicit examples ([`examples/NatPaths.fj`](../../examples/NatPaths.fj), [`examples/List.fj`](../../examples/List.fj), [`examples/Univalence.fj`](../../examples/Univalence.fj), [`examples/BinNat.fj`](../../examples/BinNat.fj), [`examples/Circle.fj`](../../examples/Circle.fj)) identifies five concrete sources of authoring boilerplate that the surface language targets directly:

| Pain point observed in explicit examples | Concrete instance | Surface replacement |
| --- | --- | --- |
| Repeated `Pi`/`fun` telescopes & non-dependent arrows | `ListOps.append_assoc` spends 10 of 19 lines repeating `Pi (A : U 0) -> ...` and `fun (A : U 0) => ...` | Parameter telescopes `theorem append_assoc {A : U 0} (xs ys zs : List A) : ...`, infix `A -> B` and `A * B`, multi-binders `fun (x y : A) => ...` |
| Repeated eliminator motives & raw recursors | `Circle.cohInt` (21 lines) repeats its goal type three times (signature, `sumRec` motive, `natRec` motive) | `match z with \| inl n => ... \| inr m => ... end` with motive inferred from the expected goal type, plus structural recursion on `Nat`/`List` |
| Explicit polymorphic/endpoint arguments at every call | `NatPaths.add_comm` passes 3 endpoints to `trans`, 2 to `cong`, 2 to `sym`; `ListOps.length_append` passes `A` four times per line | Implicit binders `{A : U 0}` / `{x y : Nat}`, scoped Miller unification, and `@f` override |
| Explicit `El` / Tarski code plumbing & missing `let` | `Univalence.negFiberTrue` (42 lines) copy-pastes the same `hcom` 8 times; `List.fj` writes `El A`, `cNat 0` everywhere | Local `let x := e in body` (sharing beta-redex or definitional zeta-expansion), automatic `El`/`lift`/code coercion |
| Verbose non-dependent paths & manual `coe` transport | `PathP (_. T) a b` everywhere; manual `coe (i. ...) 0 1 ...` for path rewriting | `Path T a b` and inferred-carrier `a = b`; `by { ... }` batch tactics with HoTT-respecting `rewrite p` compiling to `coe` |

---

## 2. Validation Architecture & Layer Placement

`Feijoa/Frontend/Surface/` lives inside the `Frontend` layer of the repository DAG ([organization.md](../organization.md#codebase-layout-and-dependency-direction)), so it may import `Syntax`, `Rules`, `Kernel`, and `Frontend` while keeping `Rules`, `Kernel`, `Model`, and `Extract` completely free of dependencies on the surface front end. All functions in `Feijoa/Frontend/Surface/` remain **total** (explicit fuel budgets returning structured `OUT_OF_FUEL` exit `3`, never `partial` or `unsafe`), satisfying Gate `[5/7]` of `scripts/verify.sh` without weakening hygiene.

```mermaid
flowchart TD
    Src[".fj Source Files"]
    SurfaceParse["Total Surface Lexer & Parser\n(Feijoa/Frontend/Surface/Parser.lean)\n→ SurfaceModule + SurfaceMetaEnv"]
    SurfaceElab["Untrusted Total Elaborator\n(Feijoa/Frontend/Surface/Elab.lean)\nMetas, Miller Unif, Match, Tactics\n→ Candidate core CoreModule"]
    Goals["--goals\nReport open ?h holes\n(never returns ok in batch check)"]
    EmitCore["--emit-core\nPretty-print canonical core .fj"]
    Val["Verified Validator\n(Feijoa/Frontend/Surface/Validate.lean)\ncheckSurfaceModMatches_sound\n[propext, Quot.sound]"]
    Core["Verified core Resolve + Cubical Kernel\n(Feijoa/Frontend/Resolve.lean)\nElaboratesDecl + SigWf + AssumptionsSound"]
    Ext["Verified core Extractor\n(Feijoa/Extract/*)\nextractWith_sound + noPreconds_sound"]

    Src --> SurfaceParse --> SurfaceElab
    SurfaceElab -->|"--goals"| Goals
    SurfaceElab -->|"--emit-core"| EmitCore
    SurfaceElab --> Val --> Core
    Core -->|"feijoa extract"| Ext
```

### Reading what was checked (`--emit-core`)

`feijoa check --emit-core file.fj` prints the core module that the kernel checked, with every implicit argument and inferred term written out. It is the statement of record for a reader. Feijoa does not read it back ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)).

### 2.1 Map of the code

Paths are relative to `Feijoa/Frontend/Surface/`. A file uses only files in rows above it, except that the proofs of a file follow the file. "Trusted" marks code whose mistakes no later step would catch: it decides what the author's text means. For the matcher, the trusted part is the relation `Numbered.Matches` with the tables that it uses, and the function that decides it is proved.

| Files | What they do | Trusted? |
| --- | --- | --- |
| `AST`, `Lexer`, `Struct`, `Section`, `Parser` | The surface syntax tree and the parser. `Struct` and `Section` expand `structure` and `section` into plain declarations during parsing. Later steps see those, and a record of each structure's fields for `e.field`. `Parser` also loads the import graph | Yes |
| `Validate/{Levels,LvlSound,Numbered,Size,Smaller,Check,Decls}` | The matcher: the comparison of universe levels by value (`Levels`), and the rules for expressions and bodies (`Numbered`). They leave at most one way at each step: a list of smaller questions, all of which must have the answer yes. `Check` follows that way and never goes back. It ends because the questions of a step are smaller together than the one before them (`Size`, `Smaller`), so there are at most as many as the size of core times that of the text (`Ask.follow_steps_le`). `Decls` does the same for declarations and modules (§4) | The relations and the tables |
| `ElabIR/Types`, `Ops`, `Zonk`, `Emit` | The elaborator's own terms and state, substitution on them, replacing solved metavariables (*zonking*), and choosing names for a reader | No |
| `Infer` | Finds constructor forms that the kernel could not infer a type for (§6.1) | No |
| `Unify` | Name lookup, the elaborator's evaluator (`eWhnf`), type synthesis (`inferETmType?`), universe codes (`reifyCode`), unification and postponed constraints (§5) | No |
| `RingNorm`, `Linarith` | Proof search for `ring` and `linarith` | No |
| `Tactic` | Every tactic (`runOneTactic`) and the goal stack (§6.4) | No |
| `Elab` | Elaboration of types, terms, `let`, `match` and recursion, instance search, and the functions that run a declaration, a module and a list of modules | No |
| `ElabIR/{Sound,Mono}`, `LetShare` | Proofs about zonking, about new names, and that a shared `let` equals its expansion. Nothing about soundness rests on them | Proof only |
| `Lower/Defs`, `Lower/Sound` | Loading, elaborating, matching and checking as one function, `checkSurfaceCharModules`, and its soundness theorem | Proved |
| `PrettyCore` | Prints core for `--emit-core`. It reads the names that it chose back into numbers first, and refuses if the result is not the core that was checked (`prettyCoreModuleChecked_named`). It also writes the types in messages and goals, [as an author would](#how-a-message-writes-a-type) | Only by a reader of the output |

`../ObjectFile/` runs the same functions on one module at a time ([object-files.md](object-files.md)).

**Terms.** The elaborator works on `ETm` (`../Core.lean`), one type for types and terms, and core is the same type without metavariables. A bound variable is a number that counts binders outwards from the variable (a de Bruijn index), and each binder keeps its name only for printing. Metavariables are nodes of the term: `emeta id dims args` is metavariable `id` applied to the dimensions and terms that it may depend on. Levels (`ELvl`) have metavariables of their own. `ElabState` holds what is known of both, the constraints not solved yet, the same-head pairs that are guessed last (rule 6 of §5) and the instance slots still to fill. `GlobalInfo` is what is known of a declaration elsewhere: its type, which binders are implicit, its body if it is a `def`, and its fields if it is a structure.

**One declaration.** `elabSurfaceDecl` turns a surface declaration into a core one:

1. `elabSurfaceDeclDrained` elaborates the parameters, the type and the body. `elabSurfaceType` and `elabSurfaceTerm` call each other, and a `by` block goes to `runTacticBlock`, which gets the term elaborator as an argument, so that `Tactic` need not import `Elab`.
2. The same function then drains what is left: it retries the postponed constraints, searches for the instances (`resolveInstSlots`), and sets a level to `0` if all that is known of it is that a type such as `Nat` must fit in it. A level that nothing mentions stays an error (`UNSOLVED_LEVEL_META`).
3. `emitSurfaceDecl` replaces the solved metavariables, unfolds names that the module cannot see, puts levels in normal form, and refuses a term that still has a metavariable (`ETm.toCore`). The variables stay numbers, so nothing can be captured.
4. `elabSurfaceDeclCore` repeats steps 1 to 3 with type annotations if the kernel would refuse the result for the reason in §6.1.
5. `elabWithSameHeadFallback` repeats all of this once if it failed, with the guesses of rule 6 made at once. It does not repeat after running out of fuel.

So a declaration is elaborated once in the usual case and at most three times. `check --goals` and the agent server list the open holes with `inspectSurfaceDeclGoalsCore`, which shares steps 1 and 2.

**One module.** `elabSurfaceBlock` elaborates a module over the declarations of the modules that it imports, directly or through others, and of no others. So the result does not depend on what else is loaded, which object files rely on. `elabSurfaceModules` does this for a whole import graph.

---

## 3. Backwards-Compatible Surface Grammar

Every valid fully explicit `.fj` file that uses no surface keyword as an identifier (including the checked files under `examples/`) remains a valid surface file with identical semantics. For the **complete surface grammar** (including `F6` `Quot`/`Pushout`, `structure`, `section`, `instance`, import controls, `ring`, and `linarith`), see [surface-grammar.md](surface-grammar.md).

### Keyword Compatibility (Empirically Verified Against `examples/*.fj`)

Scanning all files directly in `examples/` surfaced two real keyword collisions that shaped the grammar:
1. **`rec` is NOT a keyword:** `examples/NatAdd.fj`, `examples/NatBase.fj`, `examples/NatPaths.fj`, and `examples/BinNat.fj` bind `rec` as an ordinary induction-hypothesis variable. Structural recursion in the surface language therefore requires no `rec` keyword; recursive self-calls inside `match` on `Nat`/`List` compile automatically to `natRec`/`listRec`.
2. **`Path` appears in `module Examples.Path` / `import Examples.Path`:** `Path` is parsed contextually in expression head position (when followed by an atom start), preserving `examples/Path.fj` and `examples/NatPaths.fj` verbatim.
3. **New surface keywords:** `let`, `in`, `match`, `return`, `with`, `end`, `by`, `structure`, `extends`, `where`, `section`, `universe`, `variable`, `include`, and `instance` (none occur as identifiers anywhere in `examples/*.fj`). See [surface-grammar.md §1](surface-grammar.md#1-lexical-structure) for the complete keyword and contextual-keyword tables.
4. **New surface punctuation:** `{`, `}`, `;`, `?` (holes `?h`), `<-` (reverse `rewrite`), and `@f`, which leaves the implicit arguments of a global explicit. After a function, `@` is path application instead, so `@g` as an argument needs parentheses: `f (@g)`.
5. **Delimiters avoid layout sensitivity:** Both `match ... with | ... end` and `by { tac1; tac2 }` use explicit closing delimiters so nesting inside `split [φ -> t | ψ -> u]` or multi-line agent-generated proofs never suffers from dangling-`|` or indentation ambiguity.

*Note on `_` in binder vs. expression position:* As in core, `_` remains a wildcard binder name in `(_. Nat)`, `(_ _. ...)`, `fun (_ : Nat) => ...`; in expression/motive position (`natRec _ z ...`, `append _ xs ys`), `_` creates a fresh anonymous metavariable in the current `(Ψ, Φ, Γ)` scope.

---

## 4. Verified Statement & Definition-Body Faithfulness (`Validate.lean`)

### Closing Both Statement Tampering AND Transparent-`def` Tampering

A subtle soundness hazard in validating an untrusted elaborator is that validating only `theorem` types is **insufficient** when transparent `def` declarations unfold inside theorem statements and compile under `feijoa extract`:

> **Counterexample (Transparent-`def` Tampering):** Suppose an author writes `def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end` followed by `theorem add_comm (m n : Nat) : add m n = add n m := by { ... }`. If a buggy elaborator silently replaces `add`'s body with `fun (m : Nat) => fun (n : Nat) => zero`, then *both* `add`'s type and `add_comm`'s type still match the author's statements, and `add_comm` trivially checks with `<i> zero`—certifying a completely wrong function!

The validator closes **both** loopholes cleanly with a two-part verified structural correspondence relation (`Feijoa/Frontend/Surface/Validate.lean`, across full `F1`–`F6b`, strictly `[propext, Quot.sound]`, also enforcing `SurfaceDecl.hasNamedHole = false` on all declarations including `theorem`/`opaque` bodies even under untrusted hints):

1. **Declaration-type skeleton validation (`Numbered.Matches`) — mandatory on ALL declarations (`def`, `opaque`, `theorem`, `axiom`):**
   - Declaration name, `SDeclKind`, module membership, and declaration order must match 1-to-1 (no dropped, reordered, or inserted declarations).
   - Outer parameter telescopes `(x y : A)` / `{x : A}` must match the exact sequence of `Pi` binders in `coreTy` (same order, and matching domain skeletons). The name on a core binder is for display and is not compared, except the one that says which `let` core keeps (below).
   - Non-dependent `A -> B` matches `Pi (_ : A') -> B'`; `A * B` matches `Sigma (_ : A') * B'`; `Path A a0 a1` / `a0 =[A] a1` matches `PathP (_. A') a0' a1'`; `a0 = a1` matches `PathP (_. T) a0' a1'` for some kernel-checked carrier `T` (forced up to conversion whenever `a0`/`a1` synthesize).
   - Implicit argument insertion is permitted **only** at positions explicitly declared `.implicit` in `metaEnv` (built deterministically from the verified topological prefix of parsed surface module signatures). Explicit arguments, head constants, local variables, constructors, path endpoints, and cofibrations must match structurally.
   - Type-position `El`, universe-code reification (`Nat ↔ cNat l`, `Sum ↔ cSum`, etc.), and `lift^k` wrappers are permitted as explicit structural wrappers around matching subterms.
   - Universe levels the author writes match by value, not as written (`sLvlEqv`, #471): the elaborator emits levels in normal form, so `U (succ 0)` becomes `U 1`. `sLvlEqv_iff` proves that two levels match exactly when they are equal for every value of the level parameters.
   - Author-written `_` wildcards match any kernel-checked core subterm; `?h` holes and `by { ... }` blocks are **forbidden** in declaration types.
2. **Computational body skeleton validation (`Numbered.Body`, built on `Numbered.Matches`) — mandatory on all term-bodied transparent `def` declarations:**
   - Every transparent `def` written in term syntax (`fun`, `let`, `match`, structural recursion, implicit calls, `El`/`lift`, `_`) has its elaborated core body checked branch-for-branch by `Numbered.Matches`:
     - `match` on `Empty`/`Bool`/`Nat`/`Sum`/`List`/`S1` must lower to the exact corresponding `emptyRec`/`boolRec`/`natRec`/`sumRec`/`listRec`/`s1Rec` with matching scrutinee and matching branch skeletons (allowing only inferred motive synthesis, explicit/implicit argument insertion, `El`/`lift`, and recursive self-call → IH variable substitution).
     - `let x := e in body` must lower either to an annotated beta-redex `((fun (x : A) => body') : Pi (x : A) -> B) e'` or to zeta-substitution `body'[e'/x]`. In the second case each use of `x` in `body` must match `e`, read in the scope where the author wrote it.
     - *Elaborator choice (untrusted; issues #97, #98, #593).* The elaborator shares the value with a β-redex unless `x` occurs in the body's type or in a dependent position, or is used exactly once where that use runs at most once or the value costs nothing. [Below](#sharing-in-local-let) says how it decides. Before substituting it zonks `body'`, the body's type and `e'`. Every metavariable allocated under `x` has `x` in its spine, so substituting into the unzonked body copied `e'` into each spine, and nested `let`s grew the term, and every later `zonk`, exponentially in the nesting depth. A `let` whose source body never names `x` always becomes the β-redex, whatever the zonked body holds ([`unusedLetRedex`](../../Feijoa/Frontend/Surface/Elab.lean), issue #395).
     - *Core says which `let` it keeps (issues #673 and #685).* The unused binder in the type of a kept `let` has a name such as `_l9`. The number is the size of the `let` in the text plus the sizes of the values of all `let`s around it (`Numbered.letMark`). It gets smaller whenever the matcher replaces a `let` or goes from a name to its value. So at one place of core at most one `let` of the text has the mark, and the matcher keeps that one and replaces the others. Before #673, any kept `let` of equal value could be the one. Before #685 the mark was the size of the `let` alone, which two unrelated `let`s can share. A wrong mark in core can make the matcher refuse, and can't make it accept anything new.
     - *There is one way at each step (issue #685).* Most forms of text and core allow one comparison. Four allowed more, and now a fixed rule picks one: a wrapper that only core has (`El`, `lift`, an annotation) is compared with a wrapper of the text first; a `let` goes by its mark; a `match` is taken as recursive exactly if a branch names the declaration, as in the elaborator; and in a chain of projections `e.f` takes the link up to which `e` itself writes projections (`Numbered.writes`). So `Numbered.way` gives one list of smaller comparisons or none, and the matcher neither searches nor keeps a table.
     - *Alternatives.* A count of the replaced `let`s around a kept one, instead of its size, was built first: it goes wrong when the value of one `let` is the name of another, because the count is lost there. A form of its own for `let` in core would carry the mark in a field, at the price of a new rule in the kernel, its model and the extractor. Lean 4 has one (`letE` in [`Lean/Expr.lean`](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Expr.lean)), and has no check of core against the text that would need a mark.
   - Transparent `def` declarations **forbid `by { ... }` tactic blocks by default** (`TACTIC_IN_TRANSPARENT_DEF`), directing tactic proofs to `theorem` or `opaque` (where the body cannot change downstream conversion or extraction). If an author explicitly needs a transparent proof term (such as `Circle.secInt`), they write term syntax (`match`, `fun`, term-mode `rewrite` — whose `coe` structure is validated by `Numbered.Matches`) or inspect via `--emit-core`.

### Top-Level Soundness Theorem

```lean
theorem checkSurfaceCharModules_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckSurfaceReport}
    (h : checkSurfaceCharModules files root fuel = .ok report) :
    SurfaceModuleGraphValid files root report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId)
```

- `checkSurfaceCharModules_sound` and `checkSurfaceModMatches_sound` stay strictly within **`[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`, pinned in `Feijoa/Audit.lean`).
- The thin `String` wrapper `Feijoa.CLI.checkSurfaceFiles_sound` joins the ADR-05 UTF-8 `String` boundary allowlist alongside `extractSurfaceFromFiles_sound`.
- **Honest TCB accounting:** `ParsesSurfaceCharSource cs m` is defined by the total surface parser `parseSurfaceChars cs = .ok m` (ADR-07). Thus `parseSurfaceChars` sits in the surface front-end TCB (guarded by tests), while the **entire elaborator, metavariable unifier, `match` compiler, and tactic engine sit 100% OUTSIDE the TCB**!

---

### Binder hygiene (defects `D4`/`D5`)

A bound variable of core is a number, so a binder that only core has cannot capture a name that the author wrote ([ADR-31](../decisions/adr-31-numbered-core-variables.md)). Until 2026-12-30 core had names, every such binder needed a guard in the matcher, and forms without a guard caused defects `D4`, `D5` and the eight of [#16](https://github.com/d2b4/feijoa/issues/16).

**What a name in the text stands for** is now decided in one place, `Ctx.scope` in `Validate/Numbered.lean`. It is a list, innermost first, and `find` takes the first entry with the name. An entry is one of these:

| Entry | Made by | What a use of the name must be in core |
| --- | --- | --- |
| A term or dimension binder | A binder that the text and core both have | The variable with that binder's number (`var_only_binder`, `dim_only_binder`). The same for `@x`, which no other entry allows (`noImp_only_binder`) |
| The value of a `let` | A `let` that core replaced by its value | A term that matches the value, read in the scope of the `let` (`let_reads_value`) |
| A constructor form, such as `succ k` | A branch of a recursive `match` on the variable (#38) | That form (`case_reads_pattern`) |
| The declaration itself, in a recursive `match` | The binder of the induction hypothesis, which only core has | The induction hypothesis, if the call has the right arguments: `f` the explicit ones, `@f` all of them (`self_only_hypothesis`) |
| No entry has the name, or it has a module (`M.x`) | A declaration | A reference to the declaration that the name means here (`free_only_its_declaration`) |

The theorems in the last column prove that nothing else is accepted, except for `El`, `lift` and an annotation around it, which only core has. The other way round, `El a` in the text may stand for a code without `El`, and core has to show that a code is expected there: it says `(a : U l)`, which the kernel checks (`other_el`). The elaborator writes that wherever the text has `El a` in the place of a code. `El zero` never stands for the number `zero`. A declaration never takes the place of a binder of the same name, nor a variable that of a declaration. A name that a binder has takes no levels (`bound_no_levels`). If it is applied, core is an application too, and the two parts are compared one by one (`bound_applied`).

A binder that only core has adds no entry. It makes the count of binders one larger (`Ctx.skip`). That covers `A -> B`, `A * B`, `Path A a b`, `a = b`, `fun _ => b`, an omitted motive, and the induction hypothesis of a `match`. A pattern `_` works the same way.

**One condition on recursion remains,** which is not about names: the variable that a recursive `match` is on may not occur in the core of the motive or the branches (`avoids`). Otherwise the induction hypothesis is not the recursive call.

A new form with a binder needs an adversarial pair in `FeijoaTests/Surface/Hygiene.lean` and a template in `tests/alpha_invariance.py`, which tests that renaming a bound variable never changes a verdict.

**What the elaborator still refuses.** `NAME_CAPTURE` is left for recursion, where the elaborator itself reads the author's names. `checkCanActivateRec` and `findShadowedRecBinder` want the parameters of a recursive definition to have distinct names, and refuse a pattern variable, a `let` or an inner binder that hides the function or a parameter from a recursive call.

An instance argument may be filled with a hypothesis that an inner binder hides, as in Lean 4. The search goes by types and never reads a name.

The branches of a recursive `match` are elaborated with the matched variable bound to the constructor form, and a branch that uses it needs distinct pattern binders other than `_` (`SCRUTINEE_NEEDS_NAMED_BINDERS`).

**Names for a reader.** `ETm.show` chooses names when core, a goal or an error is shown. It keeps the author's name unless it would then mean another binder, or would hide a declaration that the term mentions. In that case it adds a number.

## 5. Scoped Cubical Metavariables & Face-Monotonic Miller Unification

Every metavariable `?m` in `ElabState` carries its exact creation triple context `(d, Φ, Γ)`, expected type, and optional user hole name `Option Name`. When a failed declaration is elaborated again to find the place of its error, the state also records where each metavariable was made and for which argument (`Places`, [§7](#where-an-error-is)).

### Unification Rules and Cubical Safety Invariants

1. **Term-scope safety:** A pattern constraint `?m[σ_d; σ_t] =?= rhs` requires `σ_t` to be a list of pairwise-distinct local term variables; every free term variable in `rhs` must appear in `σ_t` and is inverted via `σ_t⁻¹`. Two repairs of #670 help where one does not appear:
   - **The value of a `let` takes the place of its variable.** In `let n := zero in f n`, an omitted argument of `f` that was made outside the `let` can't mention `n`. If the inversion fails, each variable of a `let` that `σ_t` lacks is replaced by its value, and the inversion runs once more (`solveThroughLets`). This waits while a metavariable is open in what results: with the value in its arguments it may no longer be a pattern, and nothing could solve it.
   - **Of two metavariables, the one with more variables in scope is solved by the other.** `?m[σ] =?= ?n[τ]` has no solution for `?m` if `?n` was made under a binder that `?m` is outside of. If `τ` is longer than `σ`, the sides are swapped, and `?n` is solved by `?m[σ]`. That happens once for a pair, since the longer one then stands on the left.
2. **Dimension-scope safety:** `σ_d` must be a list of pairwise-distinct dimension variables (never endpoints `0`/`1`, which are non-linear and therefore postponed, not inverted!); every free dimension variable in `rhs` must appear in `σ_d`.
3. **Face monotonicity (`Φ` safety):** Whenever unification runs under a current face context `Φ_cur` and encounters `?m` created under `(d_m, Φ_m)`:
   - If `entailsDec d_cur (Φ_m⟨σ_d⟩) Φ_cur` is **false** (meaning `Φ_cur` is strictly stronger than `?m`'s creation face—for instance inside a `split` branch `[i = 0 -> ...]` or `Glue` partial element), `?m` is treated as **rigid/frozen** and the constraint is postponed rather than instantiating `?m` with a face-dependent solution!
   - Even when `Φ_cur` is not stronger, every candidate solution is re-checked in `?m`'s original `(d_m, Φ_m, Γ_m)` before committing.
4. **Occurs check & rigid-rigid decomposition:** Standard structural decomposition on `Sum`/`Pi`/`Sigma`/`PathP`/`List`/`Glue`/constructors and `whnf` unfolding up to fuel. Rigid-flex non-pattern constraints (e.g., `?m 0 =?= true`, `?m x x =?= x`) are pushed to the postponed queue and retried once other metas resolve.
5. **No silent guessing:** Any remaining unsolved anonymous metavariable (`_`/implicit) or postponed constraint at the end of a declaration fails cleanly with `UNSOLVED_META`. The error gives the place where the metavariable was made and its expected type, as in `the placeholder '_ : Nat'`, unless that type is unknown too. For an omitted argument it also names the argument and the function: `could not determine the implicit argument 'z : A' of 'trans'`.
6. **First-order approximation (`M10.0u`, defect `D12`; deferred since #12):** when two terms apply the same transparent global (both heads resolved under module visibility, so `M.f` and `f` agree, and looking through a shared `El`) to the same non-zero number of arguments, `unify` first compares the unfoldings as in rule 4. Only if that postpones a new term or level constraint, or fails, does it unify the level arguments and then the arguments pairwise; it keeps that result if it postpones nothing new, and otherwise the unfoldings' result. So `IsU ?op =?= IsU add` solves `?op := add` although the unfolding `?op zero x =?= x` has lost `?op`. Unfolding comes first because trying arguments first commits solutions the unfoldings never ask for: it rejected three programs the unifier accepted before (a definition that ignores or computes away its argument, while a later argument fixes the implicit), and it guessed an implicit that nothing determines ([research log](../research-log.md), `FeijoaTests/Surface.lean` §47). When the unfoldings only postpone, the argument attempt is a guess, and it is deferred (#12, [same-head-unification.md](same-head-unification.md)): `unify` records the pair, and `drainPostponed` tries the recorded pairs, oldest first, only once no other constraint makes progress. Elaboration also drains when a shape check (a function type, a path type, a `Sigma`, …) meets a type stuck on a metavariable, guessing only the pairs that mention one of its metavariables (`whnfNeed` and `onDemandDrain` in `Elab.lean`). So for a head that is not injective, a later argument fixes the implicit before the guess is made (§47g, §47j). The guess is still made when elaboration needs the type before it has seen the deciding argument (§47l); `@f` supplies the implicit there. In a tactic block, the drains inside `exact`, `refine` and `apply` leave the pairs deferred, since a later tactic may supply the deciding argument; the block's final drain guesses; a tactic that inspects a shape (of the goal, a local, a function or a proof), and `apply` deciding how many arguments to peel, drain on demand; a term whose check fails on shape against an unsolved type metavariable is retried after the pairs that mention it; and a declaration that still fails is elaborated again with the guess made at once (`eagerSameHead`), as the `M10.0u` rule does, so the deferral never fails to elaborate a declaration that rule elaborates, unless the deferred attempt runs out of fuel; and a goal that a deferred pair decides is closed before a tactic is aimed at it (§47n). When the unfoldings fail outright (an occurs check), the pair is deferred the same way and also postponed, so it is checked again (#282); only a declared structure's head is still compared argument-first (`hasSameStructHead`, below). In an argument attempt, two spellings of one global, `M.f` and `f`, are the same term, so a deferred guess is not refused over a spelling; elsewhere a pair with no term or level metavariable, and no metavariable in a local definition's value, is left to the kernel, which resolves both. The argument attempt runs only when one side contains a term or level metavariable (otherwise there is nothing to solve and the kernel decides the conversion), and an attempt may itself attempt only `sameHeadRetries` (2) levels deep: each attempt re-unifies arguments the unfoldings already compared, so without the bound `k` nested transparent wrappers cost `2^k` steps (PR #1 review, §47i).

   Two spellings of one type are compared before either is evaluated (`ElabEnv.sameAsWritten`, #595): the elaborator evaluates a type to see whether an implicit argument or a universe lift is missing, and neither is when the type is the expected one. Without this, a hypothesis of type `leq 5000 6000` could not be given where `leq 5000 6000` was expected, because that type takes a level of fuel for each unit. [Lean's kernel](../bibliography.md#type-checking-in-lean-4) does the same: when both sides apply one definition, it compares their arguments before it unfolds the definition.
   **An omitted type gets the name that the other side has (#566).** When `El ?m` meets `El c` and `c` applies a transparent global, as `Cut` or `Fin 3` does, `?m` is solved by `c` before either side is unfolded (`named?` in `Unify.lean`). Field projection and instance search look up the name of a type, and what `Cut` unfolds to can name declarations of a module that the file does not import. The rule is for `El` on both sides because an omitted type in a universe always arrives in that form, as the type of an argument or below `Trunc` or `->`. The elaborator unfolds both sides as before if `c` does not fit: its universe differs from that of `?m`, it mentions a variable that `?m` can't use, or it or one of its arguments names a declaration of a module that the file does not import.
   The universes need a comparison of their own, because `El` forgets them: `El (lift a)` equals `El a`. With `def Nat1 : U 1 := lift Nat`, the type `El Nat1` fits `El ?m` for `?m : U 0`, and the solution is `Nat`, which only the unfolded side shows. Without a metavariable in them, `unify` leaves two universes to the kernel, so `named?` compares them itself (`checkMetaFree`).
   Still open: a name from a module that the file does not import is unfolded, and what it unfolds to can name such a module too, which `check` refuses. Importing the module helps.
   Other systems keep the name as well. [Lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/ExprDefEq.lean) (`processAssignmentFOApprox`) and [Agda](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Conversion.hs) (`compareTerm`) first assign the term as it is written and unfold it only if that fails, and [Rocq](https://github.com/rocq-prover/rocq/blob/V9.0.0/pretyping/evarsolve.ml) (`evar_define`) assigns it after beta reduction only. The alternative was to go on unfolding and to look for fields and instances behind the unfolded type. An unfolded structure no longer says which structure it was, so two with the same fields could not be told apart.

7. **Numeric literals (`M10.0n`, [numerals.md](numerals.md)):** two literals unify when their numbers are equal (equal leaves), and `0` unifies with `zero`. A literal `k+1` against `succ u` unifies `k` with `u` only when `u` has a term or level metavariable to solve; otherwise the problem is meta-free and is postponed, so the kernel decides it with its literal evaluator. `eWhnf` reduces `natRec` on a literal one step at a time, as the kernel does, so a dependent `match` on a literal reduces during elaboration. A literal is a `SurfaceLeaf.natLit k`, it lowers to the leaf `ELeaf.natLit k`, and `Numbered.leafOk` relates it to that literal only, so `Validate.lean` rejects a core statement whose numerals differ from the source (`3` against `succ 2` included).

---

## 6. Bidirectional Elaboration Passes (`El`/`lift`, `let`, `match`, Tactics)

### 6.1 Implicit Arguments & Tarski Coercions
- **`SurfaceMetaEnv`:** Built topologically across imported modules; records each declaration's `List BinderMode` (`explicit | implicit`). Calling `f` inserts fresh scoped metavariables for leading `.implicit` parameters (unless prefixed by `@f`, or checked against a `Pi` type whose binder is itself implicit).
- **Expected type of an application (issue #432):** for `f a₁ … aₙ` checked against `T`, the result type of `f` after its `n` explicit arguments is unified with `T` before `a₁` is checked (`propagateAppExpected` in `Elab.lean`), so an implicit that only `T` fixes is known while the arguments are checked: `truncRecProp isPropTrunc (fun a => inTrunc (inl a)) h` against `Trunc (Sum A B)` gets `B := Trunc (Sum A B)` first. It is a hint: it is skipped for `@f`, a spine with `{{e}}`, a result type that mentions a skipped parameter, a universe `T` (where a `lift` may be inserted instead) and a `T` with a redex of a lambda or checking-only form (`ETm.hasCheckRedex`, which the kernel may fail to infer where a solution copied from it is emitted, as in `compEquiv`); a failed unification, or one after which the result or `T` has such a redex (unfolding `ZRel (snd p, fst p) …` exposes `fst (snd p, fst p)`, as in `zNeg` of `examples/surface/Quotient.fj`), leaves the state as it was. Before that unification, a result `?m a₁ … aₖ` against `h b₁ … bⱼ` whose last `k` arguments are the same terms solves `?m := h b₁ … bⱼ₋ₖ` (`appFoPairs`). This first-order match is a guess, an exception to rule 5 of §5 confined to this hint: Miller unification postpones `?le x x =?= orEq r x x` (repeated variable), and the arguments and the kernel still check whatever the guess fixes. `FeijoaTests/Surface/ExpectedApp.lean` holds the issue's forms and controls.
- **Constructor forms the kernel cannot infer (issue #473):** the kernel infers the type of a `match` scrutinee on a sum, list, truncation, quotient or pushout, of the scrutinee of `idRec`, of a projected pair, of an applied function, of the path in `p @ r` and of the argument of `unglue`, and it infers none for a constructor form such as `cons h t` or `(a, b)`. Reduction can put one there: for a recursive family `Has`, `Has (cons k nil)` reduces to a type with the eliminator at a bare `nil`, and an implicit argument solved from that type copies it into the emitted term. `elabSurfaceDeclCore` looks for such an elimination in what it emits (`ETm.hasUninferableElim` in `Infer.lean`). If there is one, the kernel would refuse the declaration, so it is elaborated again with `ElabState.annotate` set, and that result is used if it has none. In this mode `eWhnf` writes the type on a constructor form that it substitutes, and moves an annotation on a whole form to its parts (`annotateParts`), so the eliminator stands at `(nil : List Nat)`. A solved metavariable and the argument in an application's result type are annotated the same way. A declaration that the kernel accepts has no such elimination, so its elaboration does not change. The motive of a `match` or `cases` is annotated too, at its variable (`ElabState.motiveAt`): each branch puts its constructor form there, and an argument solved from a motive with another `match` in it would leave that `match` at a bare `inl h` ([#647](https://github.com/d2b4/feijoa/issues/647)). `--goals` makes the same second attempt when it finds no open goal (`elabAnnotatedIfRefused`), so that it gives a declaration the term that `feijoa check` gives it. The search does not ask about the positions of universe codes, whose types the kernel also infers: a miss there leaves the kernel's refusal as it was. Folding the solution back to `Has (cons k nil)` would give a shorter term, but it is not available when only a part of the unfolded type is the solution, as in `Sum ?A ?B` against `Has (cons k (cons j nil))`.
- **Type-position `El` insertion:** When expecting a `Ty` and an expression `a` synthesizes `U l`, emit `El a`.
- **Code-position reification:** When expecting `U l` and the author writes a type former (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `Sum`, `List`, `Pi`, `Sigma`, `PathP`, `Trunc`, `Id`, `Quot`, `Pushout`, `U j` with `j < l`), emit the corresponding level-`l` Tarski code (`cNat l`, `cSum`, `cQuot`, `cPushout`, etc.). For `El a`, that is `a`. If `l` is not known yet, it becomes the least level that is above every universe in the type and that all its parts fit (`reifyType`). `Nat` and the other closed types fit every level, so they add nothing. This gives an equation such as `l = max l u`, whose least solution `ELvl.withoutMeta` finds (`ELvl.withoutMeta_least`). Until 2026-12-31 the first universe in the type fixed `l`, and such an equation was solved only if `l` was the first or the last part of the maximum ([the log](../research-log/2026-12-31-rewrites-checked.md)).
- **Level `lift` insertion:** When expecting `U l` and `a` synthesizes `U j` with `j < l`, emit `(l - j)` nested `lift` wrappers.

### 6.2 Local `let` Bindings Without Changing Core Syntax
Checking `Feijoa/Kernel/Check.lean` (`bidir`) revealed two subtleties for `let x (: A)? := e in body`:
1. In core `bidir`, `(.lam A body)` synthesizes only when `body` synthesizes (not for checking-only `pair`/`inl`/`plam`/`split`/`nil`/`cons`), so a beta-redex needs an explicit type annotation `((fun (x : A) => body) : Pi (_m : A) -> B) e`.
2. In dependent cubical proofs (e.g., `Univalence.negFiberTrue` sharing a repeated `hcom` inside a pair whose second component's path boundary mentions `x`), `x ≡ e` must hold **definitionally** while checking `body`!

Therefore, the elaborator lowers `let x (: A)? := e in body` with a clean two-mode lowering:
- During elaboration, `x` is bound in the local elaboration context with **both** its type `A` and its definitional value `some e` (visible to the elaborator's `whnf` and boundary checks).
- When emitting canonical core AST (`finishLetIn`, after zonking `A'`, `e'`, `body'`, and `bodyTy`):
  - Single-pass `scanVarUsage` inspects the zonked body `bodyZ` (`scanVarUsage_count_eq_countVar`), threading synthesized `.pi` types across curried applications and marking `depUse = true` only when `x` enters a type, motive, cofibration, universe code, dependent `Pi` parameter (`cod.countVar 0 > 0` or `dom.countVar target > 0`), dependent `Sigma` witness/projection (a pair or a `snd` at a pair type that is not dependent does not count, #593), eliminator scrutinee under a dependent motive (`C.countVar 0 > 0`), cell boundary (`plam`, `split`, `com`/`hcom`/`fhcom`, `glueTm`, `idIn`, `s1Rec`, `quotRec`, `pushoutRec`), or unsolved metavariable spine. The type of a function is computed only if its argument uses `x`, or if the type of the whole application is asked for: an argument without `x` has no dependent use of it (`scanVarUsage_depUse_eq_false`, #660).
  - Whenever `AZ` and `bodyTyZ` have no unsolved term metavariables, `bodyTyZ` and any synthesized type of `bodyZ` do not mention `x`, `!uBody.depUse`, and `x` is used `0` or `≥ 2` times, or once where that use can run again and `eValZ` costs something, `finishLetIn` emits the sharing annotated β-redex `((fun (x : AZ) => bodyZ) : Pi (_ln : AZ) -> bodyTyZ) eValZ`, where `n` is the size of the `let` in the text (which `CoreIR` lowers directly to `IRExpr.letIn` with zero duplication, and which is proved judgmentally equal to `bodyZ[eValZ/x]`, meta-free, and strictly linear in node count by `letBetaAnn_tmEq_zeta`, `finishLetIn_zonked_all`, and `finishLetIn_shares_size_eq`, Issue #98).
  - Otherwise, while `bodyZ` has an unsolved term metavariable, `finishLetIn` keeps the `let` as a marked redex (`openLet`, #721). A metavariable has every variable in scope as an argument, so putting `eValZ` in the place of `x` would copy it into each of them, and a chain of `n` `let`s with `m` open metavariables each would grow like `(m + 1)^n`. At the end of the declaration, when they are solved, `ETm.closeLets` replaces what was kept. If no part of the result has weight above `M`, that takes at most `M * (22 * M + 17) + 21` steps for each node (`ETm.closeLets_steps_le`). Trying the deferred same-head pairs at the end of each `let` would also end the growth, but it guesses before the body of the `let` has been read, and refused a correct program (`FeijoaTests/Surface/Hygiene.lean`, 47g').
  - The question whether to share a `let` is asked about its body without the `let`s that were kept in it (`sharesLet` on `bodyZ.closeLets`, `finishLetIn_shares_closed`). In `let x := a in … let y := x in … (y in a type) …` a kept `let y` hides that the kernel has to see the value of `x` too. If a metavariable that was made in the body is still open, the answer is no without looking, because `x` is among its arguments; so nothing is copied into them (47g'').
  - Otherwise (any other single use, or a dependent boundary or type), `finishLetIn` emits zeta-substituted `bodyZ[eValZ/x]`, preserving full definitional equality in the unmodified core kernel.

#### Sharing in local `let`

Substituting the value of a `let` saves a redex, but it can repeat work in the extracted program. Two cases did (#593), with the time of the program as a result:

- **A pair whose parts are both used.** In `let a := f n in add (fst a) (snd a)`, `scanVarUsage` took every `snd a` for a dependent use, because the type of a second component can mention the first. So `f n` was copied to each use, and a chain of such `let`s took exponential time. The scan now looks at the type of `a`. For `(a, b)` it uses the type expected of the pair, which `finishLetIn` passes down.
- **One use that runs many times.** In `let h := slow n in fun b => add h b`, the single use is inside a function, so substituting moves `slow n` into it, and the work is done at each call. Now the `let` stays if the use is in the body of a `fun`, or in the step of a recursion over `Nat` or `List` (`ETm.runsAgain`), unless the value is a variable, a constant of the language or a `fun`, which cost nothing (`ETm.isWorkFree`).

The scan reads the types of the variables in scope to tell a dependent use from another. Such a type may hold a metavariable that was open when the variable came into scope and is solved by now, for example the argument `A` of a structure `Machine A` in the type of a function `join : m.State -> m.State -> m.State`. The scan puts the solution in first. `scanVarUsage_var_ty_zonked` proves that no solved metavariable is left in the type, if `zonk` ends within its fuel on it. Before, it took every argument of `join` for a dependent use, and copied the value to each (#711).

The second rule is that of [GHC's inliner](../bibliography.md#peyton-jones-and-marlow-1999). We decide in the elaborator, where the `let` becomes core, because core has no `let`: the redex is the only trace of it that the extractor can see.

A dependent use is still copied ([#680](https://github.com/d2b4/feijoa/issues/680)). That is needed only where the kernel has to see the value. In a proof the copy costs nothing at run time, because extraction leaves proofs out. A function that returns a result with a proof about it, such as `index_of`, can compute the value again. In a chain of such `let`s core doubles with each one. [ADR-43](../decisions/adr-43-let-values.md) decides to give a large value a definition of its own; it is not built yet.

### 6.3 Surface `match` & Structural Recursion Compilation
- Supported scrutinee types (`F1`–`F5`): `Empty`, `Bool`, `Nat`, `Sum A B`, `List A`, `S1`, `Trunc A` (Swan's `Id` uses `idRec` directly or `by { rfl | sym | trans | ap }`; Set Quotients `Quot A R` use `quotRec` directly or `by { cases q; ... }`; Homotopy Pushouts `Pushout A B C f g` use `pushoutRec` directly or `by { cases x; ... }`).
- **Motive inference:** When `return (x. C)` is omitted and checking against expected type `E`, abstract occurrences of `scrut` in `E` to form `(x. E[x/scrut])`. If `scrut` is non-variable or motive inference is ambiguous, report `CANNOT_INFER` / `BAD_MATCH` asking for `return (x. C)`.
- **Structural recursion on `Nat` and `List`:** Inside `def f ... (x : Nat) (y₁ : B₁) ... : R := match x with | zero => ... | succ k => ... end`, recursion activates at the body root—optionally beneath top-level `let` bindings (zeta-expanded or beta-shared) that neither shadow `f`/parameters nor mention `x` free (`Numbered.bodyWays`, Issue #35). When a recursive branch varies any trailing explicit parameter `yᵢ` (or `yᵢ`'s type mentions `x` free), the elaborator generalizes the maximal trailing explicit suffix into the recursor motive `(x. Pi (y₁ : B₁) -> ... -> R)` and branch lambdas (`fun (y₁ : B₁) => ...`), validated by `Numbered.recursion` (`D15`, Issue #5); definitions whose calls pass all trailing parameters unchanged stay ungeneralized so `evalNatLit` (`M10.0n`) continues to fire on `Nat`-motive recursions like `add`. Inside the branches the scrutinee `x` denotes the branch's constructor form, `zero` or `succ k` (for `List`, `nil` or `cons h t`), unless a pattern binder shadows it; the validator matches it only against that form (Issue #38). A `match` whose branches make no self-call keeps reading `x` as the argument, which has the same value there. The declaration's own unqualified name, unless a local binder shadows it, always means the declaration, even when an import exports the name (#230): the elaborator reads a call as a self-call or reports `NON_STRUCTURAL_RECURSION`, and the validator never matches the name as a global. Refused recursive self-calls report their specific cause and fix (`NON_STRUCTURAL_RECURSION` for non-predecessor calls, varying prefix parameters, non-root `match`, implicit scrutinee without `@f`, scrutinee in explicit motive, or scrutinee in an outer `let`; `NAME_CAPTURE` for pattern/`let`/inner-binder shadowing; `SCRUTINEE_NEEDS_NAMED_BINDERS` for `_` or repeated pattern binders when the branch uses the scrutinee), keeping termination checking strictly outside the kernel.

### 6.4 Batch Cubical Tactics (`by { ... }`) & HoTT-Respecting `rewrite`
A `by { ... }` block initializes a single goal `?g : (Ψ, Φ, Γ) ⊢ E` (using the declaration's expected type `E` or enclosing checking expectation) and executes tactics sequentially over the active goal stack:

| Tactic | Behavior / Emitted Core Term |
| --- | --- |
| `intro x ...` / `intro <i>` | Emits `fun (x : A) => ?g'` (for `Pi`, choosing a fresh `_w<k>` for `intro _`) or `<i> ?g'` (for `PathP`) |
| `exact e` | Elaborates `e` against current goal `E`, closes goal |
| `refine e` | Elaborates `e` (with `_` / `?h`) against `E`, pushes unsolved holes as subgoals. Batch `feijoa check` rejects every `?h`, inside `refine` too (#155), so there a subgoal is written `_` |
| `apply f` | Applies `f` to fresh metas matching `E` via Miller unification, pushes unsolved premises |
| `rfl` | Emits `<i> a0` when goal is `PathP (i. A) a0 a1`, or `idIn [0 = 0] (<i> a0)` when goal is `Id A a0 a1`, with `a0 ≡ a1` |
| `sym` | Emits `<_d> hcom A 0 1 [_d = 0 \/ _d = 1 -> _d'. split [_d = 0 -> (?g : PathP (_. A) a1 a0) @ _d' \| _d = 1 -> a1]] a1` (for `PathP`, `#156`/`#157`) or fresh-binder `idRec` with annotated scrutinee `(?g : Id A a1 a0)` (for `Id`, `#156`/`#177`) |
| `trans m` | Emits `<_d> hcom A 0 1 [_d = 0 \/ _d = 1 -> _d'. split [_d = 0 -> a0 \| _d = 1 -> (?g2 : PathP (_. A) m a1) @ _d']] ((?g1 : PathP (_. A) a0 m) @ _d)` (for `PathP`, `#156`/`#157`) or fresh-binder `idRec` with annotated scrutinee `(?g2 : Id A m a1)` (for `Id`, `#156`/`#177`) |
| `ap f` / `cong f` | Reduces `PathP (_. B) (f x) (f y)` via `<_d> f ((?g : PathP (_. A) x y) @ _d)` (`#156`/`#157`) or `Id B (f x) (f y)` via fresh-binder `idRec` with annotated scrutinee `(?g : Id A x y)` (`#156`/`#177`) |
| `split` | Splits `Sigma (x : A) * B` goal into `(?g1, ?g2)` |
| `cases x` / `induction x` | Emits `emptyRec`/`boolRec`/`natRec`/`sumRec`/`listRec`/`s1Rec`/`truncRec`/`quotRec`/`pushoutRec` with fresh motive binder `_m<k>` and readable-default branch binders (`a`, `b`, `h`, `c`, `i`, `ih`, falling back to `base<k>` when already in scope, `#156`) |
| `rewrite p` / `rewrite <- p` | **HoTT-respecting:** given `p : PathP (_. A) a b`, abstracts `b` (or `a`) in goal `E` to build family `_d. E[p @ _d / b]` with fresh `_d` (`#156`) and emits explicit `coe (_d. E[p @ _d / b]) 0 1 ?g'` (or `1 0`); for `Id`, uses fresh-binder `idRec` (`#156`). Never assumes UIP/K; fails with `REWRITE_MOTIVE_ILL_TYPED` if the abstracted family is not well-typed! |
| `ring C`, `ring F, h, ...` | Proves an equation in a commutative ring `C`, or in a field `F` given proofs that the inverted terms are not zero. `RingNorm.lean` brings both sides to one normal form and writes the proof as a surface term over the lemmas of `lib/Hierarchy/RingTactic.fj` (`FieldTactic.fj` for fields), which is then elaborated like any other. Fails with `RING_FAILED` ([design](ring-automation.md)) |
| `linarith OF`, `linarith OF, h, ...` | Proves `<`, `≤`, `=` or `Empty` over an ordered field from the hypotheses in scope and the given ones. `Linarith.lean` finds multipliers for the hypotheses with an exact simplex search and writes the proof over the lemmas of `lib/Hierarchy/LinarithTactic.fj`. Fails with `LINARITH_FAILED` ([design](linarith.md)) |

---

## 7. CLI Contract & Diagnostics

```sh
feijoa check   [--emit-core] [--emit-core-dir DIR] [--goals] [--fuel N] [--max-imports N] [--timeout-ms N] [--json] [--root DIR]... <file.fj>
feijoa extract [--fuel N] [--max-imports N] [--json] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]
```

- **`feijoa check`:** Accepts explicit and surface `.fj` files; runs parse → elaborate → verified `checkSurfaceModMatches` → verified core `Resolve` + `Kernel` (and `Extract` for `feijoa extract`).
- **`--emit-core`:** Prints the elaborated core module of the **root module** to stdout, for reading (after validation and kernel checking; cannot be combined with `--json` or `--goals`, which fail cleanly with exit `2` `USAGE_ERROR`). `--emit-core-dir DIR` writes every module of the import graph.
- **`--goals`:** Inspects open `?h` holes and reports each goal's `(Ψ, Φ, Γ)` context, expected type, and span in human or RFC 8259 `--json` format (cannot be combined with `--emit-core`). Never exits `0` when holes remain (`exit 1` with `status: "goals"` / `UNSOLVED_HOLE`).
- **Exit codes unchanged:** `0` accepted & hole-free, `1` syntax/elab/validation/kernel/extract/hole error, `2` CLI usage or file I/O error (JSON-formatted when `--json` is passed), `3` fuel, `--max-imports` or `--timeout-ms` exhaustion (`TIMEOUT`).
- **Diagnostic stage & codes (`Feijoa/CLI/Diagnostics.lean`):** stage `elab` (`OUT_OF_FUEL`, `UNSOLVED_HOLE`, `UNSOLVED_META`, `UNSOLVED_LEVEL_META`, `UNKNOWN_LEVEL_VAR`, `DUPLICATE_LEVEL_PARAM`, `LEVEL_ARITY_MISMATCH`, `META_SCOPE_ESCAPE`, `META_FACE_ESCAPE`, `TACTIC_IN_TRANSPARENT_DEF`, `UNKNOWN_NAME`, `UNKNOWN_QUAL_NAME`, `AMBIGUOUS_NAME`, `UNKNOWN_DIM_VAR`, `NOT_PI`, `NOT_SIGMA`, `NOT_PATH`, `NOT_SUM`, `NOT_LIST`, `NOT_TRUNC`, `NOT_ID`, `NOT_QUOT`, `NOT_PUSHOUT`, `NOT_STRUCT`, `UNKNOWN_FIELD`, `AMBIGUOUS_FIELD`, `EXPECTED_TYPE`, `NOT_UNIVERSE`, `CANNOT_INFER`, `BAD_MATCH`, `NON_STRUCTURAL_RECURSION`, `REWRITE_MOTIVE_ILL_TYPED`, `TACTIC_FAILED`, `RING_FAILED`, `LINARITH_FAILED`, and the instance codes in [the guide](../guide.md)) and stage `validate` (`SURFACE_STMT_MISMATCH`, `SURFACE_BODY_MISMATCH`, `UNSOLVED_HOLE` for a named hole (#155), `TACTIC_IN_TRANSPARENT_DEF`, `SURFACE_MODULE_HEADER_MISMATCH`, `SURFACE_DECL_COUNT_MISMATCH`, `SURFACE_MODULE_COUNT_MISMATCH`).

### Where an error is

An elaboration error points at the innermost name, application, tactic or other expression whose elaboration failed. An omitted argument that was not found points at the function it was omitted from. An error of the kernel about two types that differ points at the expression that has the wrong one, and shows both, except in `feijoa check-module` and where no equation is found to be false ([below](#when-the-kernel-refuses-a-declaration)).

**A failed declaration is elaborated a second time, with positions.** The parser gives each declaration a function, `SurfaceDecl.located`, that parses the source again and wraps each expression in a mark, `SurfaceUnOp.at`. When a declaration fails, `locateElabErr` elaborates that copy, and the elaborator keeps the position of the innermost mark in `ElabEnv.span`. It records with each new metavariable the place, the argument and the function (`MetaOrigin`).

- **A file without errors pays only for a packed copy of its text,** three bytes for each character, which the function needs. CPython reports syntax errors the same way: its parser runs a second time, with extra rules for errors, only after the first run failed ([CPython parser](../bibliography.md#cpython-parser)).
- **The second run can change the message, never the verdict.** If it succeeds, or fails with an error of another kind, the first error stands, with the declaration as its place.
- **The matcher never sees a mark.** It reads the parse without marks and has no rule for one, so it would refuse a marked term.
- **What the elaborator compares by form, it compares without marks** (`SurfaceExpr.unmark`): the head of an application, a recursive call, and what a `match` is on.

**Alternatives.** Lean, Rocq and Agda store the place and the reason with each metavariable all the time ([sources](../bibliography.md#sources-on-error-positions)), and their syntax trees carry positions. Doing that here would put a position into every term that the matcher and its proofs read, and into what the server compares to use an elaboration again after an edit. The second run keeps both as they were. Its cost is one more parse of the module and one more elaboration of a declaration that is wrong.

#### When the kernel refuses a declaration

The elaborator compares two types only as far as it needs to fill in what was omitted, and leaves the rest to the kernel. But core has no positions, so the kernel can only name the declaration. So `explainDecl` elaborates the declaration again, from its copy with positions, and records each equation that the elaborator relied on, with its place: the type that an expression has and the one its context expects, the ends of a path, and the ends of the branch for `loop` or `glueP`. The kernel's own conversion test then goes through these equations, and the error shows the first that is false.

- **The verdict and the code of the error stay the kernel's.** An explanation changes the place and the message only. If no equation is false, or the test can't tell, the error stays as it was.
- **Only errors about types or terms that differ are explained** (`isMismatch`). Others have a cause of their own, such as `BAD_OVERLAP` for branches that disagree, and a false equation would hide it.
- **What was found for an omitted argument is tested last.** Its type can be wrong when no equation is, for example in its universe level. But a wrong expression often makes an omitted argument wrong too, and then the expression says more.
- **An equation is tested without the variables that it does not mention** (`closeOver`). One proof has 29 variables in scope, among them `let`s with long proofs. Testing its equations under all of them took 55 seconds, and without the unused ones 0.1.
- **`check-module` does not explain.** It is given the checked interfaces of a module's imports, and not the interface files that the elaborator reads. `feijoa check` on the same file gives the explanation.

**Alternatives.** Lean, Rocq and Agda compare the types while they elaborate, where the place is known, and their errors show both types too ([sources](../bibliography.md#sources-on-error-positions)). Feijoa's elaborator would then do for every correct declaration what the kernel does again right after it. Positions in core would let the kernel say where it failed, but would put them into the terms that its proofs are about. And the kernel often fails deep inside a term that the author did not write.

#### How a message writes a type

Error messages and goals write a type with the shorthands of the [guide](../guide.md) (`prettyForReader`): `add k zero = k`, where core has `PathP (_. Nat) ((add k) zero) k`. They leave out `El` and `lift`, and show a code such as `cNat 0` as its type `Nat`. Implicit arguments and levels that the elaborator found are still written, as in `trans.{0} A x y z p q`. `--emit-core` still prints all of core.

**The type of a path's ends** is left out as in `a = b` where an end shows it, and written as in `nil =[List Nat] nil` where neither does, or where the path is between types.

**An error leaves out no difference that matters (`prettyPairForReader`).** `idn nil = nil` where `nil = nil` is expected would point at `idn`, although the mistake is a list of `Nat` where one of `Bool` is needed. So if both sides have paths and the types of their ends are not the same, both sides write these types, also when something else differs too. If both sides would still read the same, both are printed as core. That happens for two codes at different levels. Beside another difference a level is left out: a function takes arguments at one level, so if two terms have different levels in the same place, the function, its written levels or the type of the ends differs too (an argument, not proved). Rocq prints both terms again with more written out until the texts differ, and Lean writes out more at the place of the difference ([sources](../bibliography.md#sources-on-error-positions)). Rocq stops as soon as the texts differ, so its rule would not have shown the two kinds of list above. The errors of `ring` and `linarith` about the carrier print one type, not two, and that type's ends are what is wrong. They always write the type of the ends: `term 1 has type 'n =[Nat] m'`.

---

## 8. Mandatory Negative Test Corpus

Every surface-language milestone lands paired negative tests in `FeijoaTests/Surface.lean` and `tests/extraction.sh`:

| Category | Mandatory negative tests | Target milestone |
| --- | --- | --- |
| **Statement tampering & capture** | Planted buggy elaborator altering a `theorem` type (replacing `PathP` with `Unit`, swapping endpoints, dropping a binder, inserting an extra arg at an explicit slot) plus kernel-valid adversarial bypasses (`eqPath`/`path` dependent-carrier dim capture, `prod`/`arrow` binder capture) rejected by `checkSurfaceModMatches` (`SURFACE_STMT_MISMATCH`); vacuous `¬ SurfaceModuleGraphValid _ _ []` | `M5.1` / post-review |
| **Transparent-`def` tampering** | Planted buggy elaborator altering a `def` body (`add` replaced with `fun _ _ => zero`, swapped `match` branch, wrong constructor head) plus kernel-valid adversarial bypasses (`recSelfCall` argument-dropping & shadowed `recCtx`, shadowed `letEnv`, dropped unused `let`, bogus-type annotated `letZeta`) rejected by `checkSurfaceModMatches` (`SURFACE_BODY_MISMATCH`); `by { ... }` inside transparent `def` rejected (`TACTIC_IN_TRANSPARENT_DEF`) | `M5.1` / `M5.4` / post-review |
| **Term & dim scope escape** | Metavariable created outside `fun (x : Nat) => ...` or `<i> ...` cannot be solved by a term mentioning `x` or `i` (`META_SCOPE_ESCAPE` / `UNSOLVED_META`) | `M5.2` |
| **Cubical face-strength escape** | Metavariable created under `Φ = []` cannot be instantiated inside `split [i = 0 -> ... \| i = 1 -> ...]` using face-local equations (`META_FACE_ESCAPE` / `UNSOLVED_META`) | `M5.2` |
| **Non-pattern & ambiguous implicits** | Non-linear `?m 0 =?= true` or ambiguous `nil = nil` without carrier type is rejected (`UNSOLVED_META` / `CANNOT_INFER`), never guessed silently | `M5.2` |
| **Non-structural recursion & bad `match`** | Non-decreasing recursive call `f (succ k)` rejected (`NON_STRUCTURAL_RECURSION`); incomplete `match` branches or bad `S1` `loop` boundary rejected | `M5.3` |
| **Holes & HoTT-unsafe `rewrite`** | Batch `feijoa check` rejects any `?h` hole (`UNSOLVED_HOLE`, exit `1`); `rewrite` attempting to eliminate a self-loop `p : a = a` via UIP/K fails cleanly (`REWRITE_MOTIVE_ILL_TYPED` / `TYPE_MISMATCH`) | `M5.4` |
| **Universe-polymorphism levels & validation (`F5b`)** | Unsolved phantom level meta (`UNSOLVED_LEVEL_META`), duplicate level params (`DUPLICATE_LEVEL_PARAM`), unknown level vars (`UNKNOWN_LEVEL_VAR`), and level arity mismatch (`LEVEL_ARITY_MISMATCH`) rejected; plus 7 adversarial kernel-valid universe-tampering regressions (`decl.levelParams` tampering, `U l` / `cBase l` / `const.{ls}` / `cU` / `rec` level tampering, `SURFACE_STMT_MISMATCH`/`SURFACE_BODY_MISMATCH`) | `M6.8` / `M6.9` |
| **Swan's `Id` & validation (`F5c`)** | Non-`Id` targets (`NOT_ID`) and non-constant `idIn φ p` (`BAD_ID_CONSTANT`) rejected; plus 6 adversarial kernel-valid `Validate.lean` bypass regressions (`Id` endpoint swap, `cId` tampering, `idIn` cofibration swap, `idRec` branch tampering, `coeId` dim swap, `let`-shadowing through `idRec`, `40d`–`40i`) | `M6.13` / `M6.14` |
| **Set Quotients & validation (`F6a`)** | Non-`Quot` targets (`NOT_QUOT`) and `quotEq` boundary mismatches rejected; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (`Quot`/`cQuot` swapped relation binders, `quotIn`/`quotEq`/`quotTrunc`/`quotRec`/`coeQuot` tampering, zeta-`let` capture under `Quot`/`quotRec`/`coeQuot` binders, `FeijoaTests/Surface.lean` §51c) and 4 `tests/alpha_invariance.py` templates | `M10.2` |
| **Homotopy Pushouts & validation (`F6b`)** | Non-`Pushout` targets (`NOT_PUSHOUT`) and `glueP` boundary mismatches rejected; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (`Pushout`/`cPushout` swapped span maps, `inlP`→`inrP`, explicit & short `glueP` tampering, `pushoutRec` branch & binder tampering, `coePushout` direction swap, zeta-`let` capture under `pushoutRec` & `coePushout` binders, `FeijoaTests/Surface.lean` §54c) and 5 `tests/alpha_invariance.py` templates | `M10.4b` |
| **Levels compared by value (#471)** | Equal levels written differently accepted (`U (succ 0)`, `U (max u 0)`, `g.{succ 0}`); a kernel-valid core whose level has another value rejected (`SURFACE_STMT_MISMATCH`/`SURFACE_BODY_MISMATCH`); the comparison agrees with evaluation on small levels (`FeijoaTests/Surface/LevelEquality.lean`) | #471 |
| **Named Structures & validation (`M10.3`)** | Non-structure/plain-`Sigma` targets (`NOT_STRUCT`), unknown fields (`UNKNOWN_FIELD`), ambiguous diamond fields (`AMBIGUOUS_FIELD`), wildcard/duplicate/colliding params or fields rejected; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (wrong field, dropped `.field`, forged ambiguous diamond, raw `fst`, wrong receiver, statement tampering, swapped projection body, zeta-`let` capture under `.field`, unqualified local capture of `S_field`, skipped parent chain step, `FeijoaTests/Surface.lean` §52c) and 5 `tests/alpha_invariance.py` templates | `M10.3` |
| **Sections (`M10.3s`)** | Proof mentioning an un-included section `variable` (`UNKNOWN_NAME`) or `universe` (`UNKNOWN_LEVEL_VAR`) cannot alter a statement (also proved as `expandSectionDecl_body_irrelevant`); `include` never leaks past `end`; mismatched `section Foo ... end Bar`, unclosed `section`, unknown `include`, wildcard/duplicate/shadowing section variables/universes rejected (`FeijoaTests/Surface.lean` §53, `tests/boundaries.sh`, `tests/alpha_invariance.py`) | `M10.3s` |

---

## 9. Extensions (Phases 9–10)

Two zero-kernel-change surface upgrades extend the surface language for larger HoTT and Quince-scale mathematical libraries while keeping `Feijoa/Rules` and the verified core kernel untouched:

1. **Targeted authoring ergonomics (implemented in `M9.2`):**
   - Wildcard `_` binders in term lambdas (`fun _ _ => <i> tt`, `fun x _ => emptyRec _ x`) and `intro _`, lowered to binders with the display name `_w<k>` (`pickFreshWildName`).
   - Complete eliminator/cubical type synthesis in `inferETmType?` (`Unify.lean`), enabling automatic `ELvl` inference when polymorphic combinators (`ap`, `trans`, `transport`) meet `match`-defined type families and raw `PathP` codomains without explicit `.{0, 0}` annotations.
   - HoTT-respecting `rewrite p` / `rewrite <- p` for Swan's `Id` (`Tactic.lean`), emitting explicit `idRec` transport with strict `reflId` computation while rejecting UIP-assuming self-loops with `REWRITE_MOTIVE_ILL_TYPED`.
2. **Named `structure` / record hierarchies (implemented in `M10.3`):**
   - `structure Name.{u} (params...) : retTy (extends [field :] Parent args, ...)? where field : Ty; ... end` and postfix `e.field` projections live strictly in `Feijoa/Frontend/Surface/` (`Struct.lean`, `Parser.lean`, `Validate/`, `Unify.lean`, `Elab.lean`) with zero kernel changes:
     - `expandStructDecl` deterministically expands each `structure` into `[S, S_mk, S_<p1>, ..., S_<fk>]` over right-nested dependent `Σ` types with a fresh `self` binder (`pickFreshSelfName_fresh`) and capture-free substitution of earlier fields (`surfaceSubstFields`); specification theorems `pickFreshSelfName_fresh`, `expandStructDecl_names`, `expandStructDecl_head`, and `expandStructDecl_proj_modes` are proved strictly in `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`.
     - `Unify.lean` (`hasSameStructHead`) keeps declared structures folded during inference (unifying level and term arguments first, falling back to unfolding if needed), and `Elab.lean` (`findFoldedStructHead` + `applyStructProjChain`) resolves `.field` through `resolveStructField` and always emits qualified `.gvar (some pMod) pDecl ls` calls so local variables cannot capture projections.
     - `Validate/Numbered.lean` (`projs`, `projStep`, `projStepArity?`) verifies every `.field` against `resolveStructField` and exact qualified projection arity `paramCount + 1` (syntactic over declared `SurfaceStructMeta`, while the verified core kernel checks full dependent types on the resulting core declarations). Structures are transparent `Σ` definitions, so the kernel does not tell two structures with the same layout apart, and the validator does not yet tie a projection to its receiver's structure (open #154).

### Abstraction features

The sponsor set the order of these on 2026-11-26. The preferences behind them are ADR-18 and ADR-19 in [decisions.md](../decisions.md), and each remains open to revision by a stage report.

1. **Unify arguments when unfolding gets stuck (`M10.0u`, defect `D12`; landed).** Rule 6 of §5 above. The plan proposed trying the arguments *before* unfolding; measurement reversed the order, because arguments first committed solutions for definitions that ignore or compute away an argument and rejected programs the unifier had accepted. The rule looks through `El`, so it fires on types, and it can only produce a solution that the kernel then checks, so it adds no trusted code. For `M10.3` this means a folded structure type such as `IsMonoid op unit` stays folded during unification (`hasSameStructHead`), while ordinary definitions still unfold first.
2. **Named structures (`M10.3`; landed), meeting all four acceptance criteria (`examples/surface/Algebra.fj`, `assumptions: []`).**
   - A structure's type is a named head: `IsMonoid op unit` stays folded during inference (`hasSameStructHead`), inferring `{A}`, `{op}`, `{e}` directly (`monoidOp natAddMonoid`, `monoidPow natMulMonoid`).
   - `extends` generates the parent projection as a named function (`IsMonoid_toIsSemigroup`, `IsRing_toIsAbGroup`, `IsRing_toIsMonoid`, `IsLattice_toIsPoset`), so that proofs and any later instance search share one path through a hierarchy.
   - Property structures (`IsPreorder`–`IsLattice`, `IsSemigroup`–`IsRing`, proved `isProp`) and data-carrying structures (`Magma`, `Poset`) share one `structure` declaration form; operation classes (`BinOp`, `UnOp`, `Plus`) are plain `def`s.
   - A structure that a carrier can carry twice (`Nat` carrying `natAddMonoid : IsMonoid add 0` and `natMulMonoid : IsMonoid mul 1`) takes its operations as parameters, keeping both distinct without a search rule.
3. **Sections (`M10.3s`; landed).** `section [Name]`, `universe`, `variable`, `include`, and `end [Name]` live purely in `Feijoa/Frontend/Surface/Section.lean` and `Parser.lean` (`Validate.lean` and the verified core kernel are completely unchanged). After module-aware dot disambiguation (`rewriteKnownModItems`), `expandSectionItems` expands each declaration (including `structure`s inside sections) by prepending the active section variables mentioned in its signature or named by `include`, transitively closed under the variables their types mention, in the exact order declared, followed by the declaration's own parameters (and analogously for section `universe`s). Five specification theorems are proved strictly within `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`: `selectSectionVars_sublist`, `selectSectionVars_direct_mem`, `selectSectionVars_dep_mem`, `expandSectionDecl_spec`, and `expandSectionDecl_body_irrelevant` (proving statically that changing a proof/body can never alter a statement). Section abbreviations remain a separate follow-up (requiring a binder-hygiene row because they expand to `let`).
4. **Selective, hiding, qualified & aliased import controls (`Phase 11.4`; landed).** `import [qualified] Mod [as Alias] [(a, b) | hiding (a, b)]` uses contextual keywords in `Parser.lean` (`qualified`/`as`/`hiding` stay ordinary identifiers outside `import` headers), rejects conflicting aliases via `buildModAliasesChecked` (proved deterministic in `buildModAliasesChecked_consistent`), and rewrites aliases canonically across `.qvar`, `@Alias.decl`, `.proj`, tactics, and `structure ... extends`. `Validate/Numbered.lean` (`visible`, `global`, `refersTo`) prevents tampered hints from smuggling hidden/qualified names or hijacking local/current-module references; four `[propext]` specification theorems (`resolveMetaUnqual_curMod_wins`, `resolveMetaUnqual_uniqueImport_sound`, `resolveMetaUnqual_blocked_never_unique`, `allowsImportName_all_qualified`) plus `buildModAliasesChecked_consistent` are pinned in `Feijoa/Audit.lean`, with zero core kernel changes.
5. **Instance arguments ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)).** A third binder form, methods and `instance` declarations, with one operator table proposed. The search runs in the untrusted elaborator, and a verified check limits what an instance slot may hold. The rules, the slot check and what each stage covers are in [instance-args.md](instance-args.md); ADR-19 records the decision and its status. Operators were not trialled, and which token is multiplication is still open, since `A * B` is the product of types today.
6. **Not planned now (ADR-18).** Module types, functors, canonical structures, instance priorities, coercions and user-defined notation.
