# `V2` Ergonomic Elaborator & Tactics

> **Status (2026-11-24):** **Implemented and verified across `F1`–`F5c` (`M5.0`–`M6.14`).** All 11 total modules under `Feijoa/Frontend/V2/`, `Feijoa/CLI/`, `Main.lean`, `FeijoaTests/V2.lean` (including 33 adversarial `Validate.lean` bypass regressions), `tests/extraction.sh`, and all 7 flagship `examples/v2/` libraries (`Prelude`, `NatList`, `LoopSpace` proving `Ω¹(S¹) ≃ ℤ`, `Suspension`, `Truncation`, `UniversePoly` proving polymorphic `ua.{u}`, `Equiv.{u, v}`, `Lift.{u, v}`, and `ua.{1}` on `U 0` & `U 0 * U 0`, and `Identity` proving Swan's `Id`, strict judgmental `J_beta`, `Id A a b ≃ PathP (_. A) a b`, `uaId`, and `loop_ne_refl_id`) pass all 7 gates of `scripts/verify.sh` with `Feijoa.Frontend.V2.checkV2CharModules_sound` strictly within `[propext, Quot.sound]`.

This document specifies Feijoa's **Version 2 (`V2`) front end** (`Feijoa/Frontend/V2/`): an ergonomic surface language, scoped cubical metavariable elaborator, pattern-matching compiler, and batch tactic engine backed by a small **verified validator** for statements and definition bodies and Feijoa's existing verified `V1` checker ([ADR-07](../decisions.md#adr-07-surface-to-core-verification-boundary), [ADR-15](../decisions.md#adr-15-untrusted-v2-elaborator-with-a-verified-validator)).

The core rule of `V2` is **zero kernel expansion**: `Feijoa/Syntax/`, `Feijoa/Rules/`, `Feijoa/Kernel/`, `Feijoa/Model/`, and `Feijoa/Extract/` remain untouched by surface sugar. Every `V2` feature lowers into canonical `V1` `SModule` AST (and optionally prints canonical `V1` `.fj` source via `--emit-v1`), validated first for structural correspondence against what the author wrote and then checked by the verified `F1`–`F6b` cubical kernel.

---

## 1. Empirical Motivation from `V1` Flagship Examples

Inspecting Feijoa's checked `V1` examples ([`examples/NatPaths.fj`](../../examples/NatPaths.fj), [`examples/List.fj`](../../examples/List.fj), [`examples/Univalence.fj`](../../examples/Univalence.fj), [`examples/BinNat.fj`](../../examples/BinNat.fj), [`examples/Circle.fj`](../../examples/Circle.fj)) identifies five concrete sources of authoring boilerplate that `V2` targets directly:

| Pain point observed in `V1` examples | Concrete `V1` instance | `V2` replacement |
| --- | --- | --- |
| Repeated `Pi`/`fun` telescopes & non-dependent arrows | `ListOps.append_assoc` spends 10 of 19 lines repeating `Pi (A : U 0) -> ...` and `fun (A : U 0) => ...` | Parameter telescopes `theorem append_assoc {A : U 0} (xs ys zs : List A) : ...`, infix `A -> B` and `A * B`, multi-binders `fun (x y : A) => ...` |
| Repeated eliminator motives & raw recursors | `Circle.cohInt` (21 lines) repeats its goal type three times (signature, `sumRec` motive, `natRec` motive) | `match z with \| inl n => ... \| inr m => ... end` with motive inferred from the expected goal type, plus structural recursion on `Nat`/`List` |
| Explicit polymorphic/endpoint arguments at every call | `NatPaths.add_comm` passes 3 endpoints to `trans`, 2 to `cong`, 2 to `sym`; `ListOps.length_append` passes `A` four times per line | Implicit binders `{A : U 0}` / `{x y : Nat}`, scoped Miller unification, and `@f` override |
| Explicit `El` / Tarski code plumbing & missing `let` | `Univalence.negFiberTrue` (42 lines) copy-pastes the same `hcom` 8 times; `List.fj` writes `El A`, `cNat 0` everywhere | Local `let x := e in body` (sharing beta-redex or definitional zeta-expansion), automatic `El`/`lift`/code coercion |
| Verbose non-dependent paths & manual `coe` transport | `PathP (_. T) a b` everywhere; manual `coe (i. ...) 0 1 ...` for path rewriting | `Path T a b` and inferred-carrier `a = b`; `by { ... }` batch tactics with HoTT-respecting `rewrite p` compiling to `coe` |

---

## 2. Validation Architecture & Layer Placement

`Feijoa/Frontend/V2/` lives inside the `Frontend` layer of the repository DAG ([organization.md](../organization.md#codebase-layout-and-dependency-direction)), so it may import `Syntax`, `Rules`, `Kernel`, and `Frontend` while keeping `Rules`, `Kernel`, `Model`, and `Extract` completely free of `V2` dependencies. All functions in `Feijoa/Frontend/V2/` remain **total** (explicit fuel budgets returning structured `OUT_OF_FUEL` exit `3`, never `partial` or `unsafe`), satisfying Gate `[5/7]` of `scripts/verify.sh` without weakening hygiene.

```mermaid
flowchart TD
    Src[".fj Source Files (V1 or V2)"]
    Strict["--v1-strict\nVerified V1 Pipeline\n(Lexer → Parser → Resolve → Kernel)"]
    V2Parse["V2 Total Lexer & Parser\n(Feijoa/Frontend/V2/Parser.lean)\n→ V2Module + V2MetaEnv"]
    V2Elab["Untrusted Total V2 Elaborator\n(Feijoa/Frontend/V2/Elab.lean)\nMetas, Miller Unif, Match, Tactics\n→ Candidate V1 SModule"]
    Goals["--goals\nReport open ?h holes\n(never returns ok in batch check)"]
    EmitV1["--emit-v1\nPretty-print canonical V1 .fj"]
    Val["Verified Validator\n(Feijoa/Frontend/V2/Validate.lean)\ncheckV2ModMatches_sound\n[propext, Quot.sound]"]
    V1Core["Verified V1 Resolve + Cubical Kernel\n(Feijoa/Frontend/Resolve.lean)\nElaboratesDecl + SigWf + AssumptionsSound"]
    Ext["Verified V1 Extractor\n(Feijoa/Extract/*)\nextractWith_sound + noPreconds_sound"]

    Src -->|"--v1-strict"| Strict
    Src -->|"default V2"| V2Parse --> V2Elab
    V2Elab -->|"--goals"| Goals
    V2Elab -->|"--emit-v1"| EmitV1
    V2Elab --> Val --> V1Core
    V1Core -->|"feijoa extract"| Ext
```

### Zero-Trust Escape Hatch (`--emit-v1` + `--v1-strict`)

Because `V2` elaborates to canonical `V1` `SModule` declarations, `feijoa check --emit-v1 file.fj` can print the exact elaborated `V1` `.fj` modules, which can then be checked independently by `feijoa check --v1-strict` through the directly verified `V1` `ParsesTokens` + `ElaboratesDecl` + `SigWf` pipeline. Any third party auditing a `V2` proof can verify it without trusting a single line of the `V2` parser or elaborator.

---

## 3. Backwards-Compatible `V2` Surface Grammar

Every valid `V1` `.fj` file that uses no `V2` keyword as an identifier (including the checked files under `examples/`) must remain a valid `V2` `.fj` file with identical semantics.

### Keyword Compatibility (Empirically Verified Against `examples/*.fj`)

Scanning all `V1` files in `examples/` surfaced two real keyword collisions that shaped the grammar:
1. **`rec` is NOT a keyword:** `examples/NatAdd.fj`, `examples/NatBase.fj`, `examples/NatPaths.fj`, and `examples/BinNat.fj` bind `rec` as an ordinary induction-hypothesis variable. Structural recursion in `V2` therefore requires no `rec` keyword; recursive self-calls inside `match` on `Nat`/`List` compile automatically to `natRec`/`listRec`.
2. **`Path` appears in `module Examples.Path` / `import Examples.Path`:** `V2` module-path segments (`ModName`) allow any identifier or non-structural keyword after `.` (and `Path` is parsed contextually in expression head position), preserving `examples/Path.fj` and `examples/NatPaths.fj` verbatim.
3. **New `V2` keywords:** `let`, `in`, `match`, `return`, `with`, `end`, `by`, and since `M10.3`/`M10.3s` `structure`, `extends`, `where`, `section`, `universe`, `variable`, `include` (none occur as identifiers anywhere in `examples/*.fj`). The grammar below predates structures, sections, import controls and `.field`; `Feijoa/Frontend/V2/Parser.lean` is authoritative for those.
4. **New `V2` punctuation:** `{`, `}`, `;`, `?` (holes `?h`), `@f` (explicit-application prefix when followed by an identifier, distinct from postfix path application `p @ r` because `@` follows a space/delimiter in prefix position and binds tightly to a name; or explicit `(@f)` — PoC 7 tests the cleanest unambiguous tokenization!).
5. **Delimiters avoid layout sensitivity:** Both `match ... with | ... end` and `by { tac1; tac2 }` use explicit closing delimiters so nesting inside `split [φ -> t | ψ -> u]` or multi-line agent-generated proofs never suffers from dangling-`|` or indentation ambiguity.

### `V2` Extensions Over `V1` Grammar

```ebnf
Decl       ::= ("def" | "opaque" | "theorem") Ident LevelParams? Param* ":" Expr ":=" Expr
             | "axiom" Ident LevelParams? Param* ":" Expr
LevelParams ::= ".{" Ident ("," Ident)* "}"

Param      ::= "(" Ident+ ":" Expr ")"             (* explicit multi-binder *)
             | "{" Ident+ ":" Expr "}"             (* implicit multi-binder *)

Expr       ::= ArrowExpr                           (* right-assoc: A -> B  ==>  Pi (_ : A) -> B *)
ArrowExpr  ::= ProdExpr ("->" ArrowExpr)?
ProdExpr   ::= PathEqExpr ("*" ProdExpr)?          (* right-assoc: A * B   ==>  Sigma (_ : A) * B *)
PathEqExpr ::= CoreExpr ("=" CoreExpr | "=[" Expr "]" CoreExpr)?
                                                   (* a = b  ==>  PathP (_. _) a b *)
                                                   (* a =[A] b  ==>  PathP (_. A) a b *)

CoreExpr   ::= ...all V1 Expr forms (incl. F5–F5c Susp/Trunc/Id/SLvl)...
             | "Pi" Param+ "->" Expr               (* explicit/implicit multi-binders *)
             | "Sigma" "(" Ident+ ":" Expr ")" "*" Expr
             | "fun" LamParam+ "=>" Expr           (* typed or untyped: fun x (y z : A) => ... *)
             | "Path" Atom Atom Atom               (* Path A a0 a1  ==>  PathP (_. A) a0 a1 *)
             | "let" Ident (":" Expr)? ":=" Expr "in" Expr
             | "match" Expr ("return" "(" Ident "." Expr ")")? "with" Branch* "end"
             | "by" "{" Tactic (";" Tactic)* ";"? "}"
             | App

LamParam   ::= Ident | "(" Ident+ ":" Expr ")" | "{" Ident+ ":" Expr "}"
Branch     ::= "|" Pat "=>" Expr
Pat        ::= "true" | "false"
             | "zero" | "succ" Ident
             | "inl" Ident | "inr" Ident
             | "nil" | "cons" Ident Ident
             | "base" | "loop" Ident
             | "north" | "south" | "merid" Ident Ident
             | "inTrunc" Ident | "squash"

Atom       ::= ...all V1 Atom forms...
             | "_"                                 (* anonymous metavariable / placeholder *)
             | "?" Ident                           (* named typed hole; rejected in batch check *)
             | "@" ModName LevelInst?              (* suppress implicit insertion for global *)
```

*Note on `_` in binder vs. expression position:* As in `V1`, `_` remains a wildcard binder name in `(_. Nat)`, `(_ _. ...)`, `fun (_ : Nat) => ...`; in expression/motive position (`natRec _ z ...`, `append _ xs ys`), `_` creates a fresh anonymous metavariable in the current `(Ψ, Φ, Γ)` scope.

---

## 4. Verified Statement & Definition-Body Faithfulness (`Validate.lean`)

### Closing Both Statement Tampering AND Transparent-`def` Tampering

A subtle soundness hazard in validating an untrusted elaborator is that validating only `theorem` types is **insufficient** when transparent `def` declarations unfold inside theorem statements and compile under `feijoa extract`:

> **Counterexample (Transparent-`def` Tampering):** Suppose an author writes `def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end` followed by `theorem add_comm (m n : Nat) : add m n = add n m := by { ... }`. If a buggy elaborator silently replaces `add`'s body with `fun (m : Nat) => fun (n : Nat) => zero`, then *both* `add`'s type and `add_comm`'s type still match the author's statements, and `add_comm` trivially checks with `<i> zero`—certifying a completely wrong function!

`V2` closes **both** loopholes cleanly with a two-part verified structural correspondence relation (`Feijoa/Frontend/V2/Validate.lean`, across full `F1`–`F6b`, strictly `[propext, Quot.sound]`, also enforcing `V2Decl.hasNamedHole = false` on all declarations including `theorem`/`opaque` bodies even under untrusted `.fjc` cache hints):

1. **Declaration-type skeleton validation (`V2ParamsTyMatch`, built on `V2Matches`) — mandatory on ALL declarations (`def`, `opaque`, `theorem`, `axiom`):**
   - Declaration name, `SDeclKind`, module membership, and declaration order must match 1-to-1 (no dropped, reordered, or inserted declarations).
   - Outer parameter telescopes `(x y : A)` / `{x : A}` must match the exact sequence of `Pi` binders in `v1Ty` (same names, order, and matching domain skeletons).
   - Non-dependent `A -> B` matches `Pi (_ : A') -> B'`; `A * B` matches `Sigma (_ : A') * B'`; `Path A a0 a1` / `a0 =[A] a1` matches `PathP (_. A') a0' a1'`; `a0 = a1` matches `PathP (_. T) a0' a1'` for some kernel-checked carrier `T` (forced up to conversion whenever `a0`/`a1` synthesize).
   - Implicit argument insertion is permitted **only** at positions explicitly declared `.implicit` in `metaEnv` (built deterministically from the verified topological prefix of parsed `V2` module signatures). Explicit arguments, head constants, local variables, constructors, path endpoints, and cofibrations must match structurally.
   - Type-position `El`, universe-code reification (`Nat ↔ cNat l`, `Sum ↔ cSum`, etc.), and `lift^k` wrappers are permitted as explicit structural wrappers around matching subterms.
   - Universe levels the author writes match by value, not as written (`sLvlEqv`, #471): the elaborator emits levels in normal form, so `U (succ 0)` becomes `U 1`. `sLvlEqv_iff` proves that two levels match exactly when they are equal for every value of the level parameters.
   - Author-written `_` wildcards match any kernel-checked `V1` subterm; `?h` holes and `by { ... }` blocks are **forbidden** in declaration types.
2. **Computational body skeleton validation (`V2ParamsBodyMatch`, built on `V2Matches`) — mandatory on all term-bodied transparent `def` declarations:**
   - Every transparent `def` written in term syntax (`fun`, `let`, `match`, structural recursion, implicit calls, `El`/`lift`, `_`) has its elaborated `V1` body checked branch-for-branch by `V2ExprMatches`:
     - `match` on `Empty`/`Bool`/`Nat`/`Sum`/`List`/`S1` must lower to the exact corresponding `emptyRec`/`boolRec`/`natRec`/`sumRec`/`listRec`/`s1Rec` with matching scrutinee and matching branch skeletons (allowing only inferred motive synthesis, explicit/implicit argument insertion, `El`/`lift`, and recursive self-call → IH variable substitution).
     - `let x := e in body` must lower either to an annotated beta-redex `((fun (x : A) => body') : Pi (x : A) -> B) e'` or to zeta-substitution `body'[e'/x]` matching `V2ExprMatches` on `e` and `body`.
     - *Elaborator choice (untrusted; issue #97).* The elaborator zeta-expands when the body allocated metavariables, when `x` occurs in the body's type or in a dependent position, or when it is used exactly once (unless substituting would put `e'` under a binder that shadows one of its free names); otherwise it builds the shared β-redex. Before substituting it zonks `body'`, the body's type and `e'`. Every metavariable allocated under `x` has `x` in its spine, so substituting into the unzonked body copied `e'` into each spine, and nested `let`s grew the term, and every later `zonk`, exponentially in the nesting depth. The β/zeta choice reads the allocation counter rather than the zonked body. It matches the old choice whenever an allocated metavariable is still a node of the body, and otherwise can only pick zeta where the old one built a β-redex. Emitted `V1` is byte-identical before and after on `lib/`, `examples/`, the test fixtures and the renaming templates. A zeta-expanded `let` used *k* times is still copied *k* times, as before (issue #98). A `let` whose source body never names `x` always becomes the β-redex, whatever the zonked body holds ([`unusedLetRedex`](../../Feijoa/Frontend/V2/Elab.lean), issue #395).
   - Transparent `def` declarations **forbid `by { ... }` tactic blocks by default** (`TACTIC_IN_TRANSPARENT_DEF`), directing tactic proofs to `theorem` or `opaque` (where the body cannot change downstream conversion or extraction). If an author explicitly needs a transparent proof term (such as `Circle.secInt`), they write term syntax (`match`, `fun`, term-mode `rewrite` — whose `coe` structure is validated by `V2ExprMatches`) or inspect via `--emit-v1`.

### Top-Level `V2` Soundness Theorem

```lean
theorem checkV2CharModules_sound
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {report : CheckV2Report}
    (h : checkV2CharModules files root fuel = .ok report) :
    V2ModuleGraphValid files root report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
    V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId)
```

- `checkV2CharModules_sound` and `checkV2ModMatches_sound` stay strictly within **`[propext, Quot.sound]`** (zero `Classical.choice`, zero `sorryAx`, pinned in `Feijoa/Audit.lean`).
- The thin `String` wrapper `Feijoa.CLI.checkV2Files_sound` joins the ADR-05 UTF-8 `String` boundary allowlist alongside `checkFiles_sound` and `extractFromFiles_sound`.
- **Honest `V2` TCB accounting:** Unlike `V1`'s independent `ParsesTokens` inductive grammar, `ParsesV2CharSource cs m` is defined by the total `V2` parser `parseV2Chars cs = .ok m` (ADR-07). Thus `parseV2Chars` sits in the `V2` front-end TCB (guarded by `V1`-compatibility differential tests and bypassable via `--emit-v1` + `--v1-strict`), while the **entire `V2` elaborator, metavariable unifier, `match` compiler, and tactic engine sit 100% OUTSIDE the TCB**!

---

### Binder hygiene (defects `D4`/`D5`)

`V2Matches` relates *named* terms, and `V1` resolves a name to its nearest binder. The two sides do not always have the same binders, so each one-sided form needs an explicit guard. The 2026-11-26 review found two forms without one: the induction-hypothesis binder of a surface `match` (`D4`), and a zeta-expanded `let` used under a later binder (`D5`). Both let an accepted file compute and state something other than its text. The table lists every one-sided form and its guard; **a new binder form is not done until it has a row here, an adversarial pair in `FeijoaTests/V2.lean` §46, and a template in `tests/alpha_invariance.py`.**

| One-sided form | Side that has the binder | Guard in `V2Matches` and `checkV2Direct` |
| --- | --- | --- |
| `A -> B`, `A * B` | `V1` binds a variable `x` | `varNotFreeIn x B'`: the `V1` codomain does not mention `x` |
| `Path A a b`, `a = b` | `V1` binds a dimension `i` | `dimNotFreeIn i A'` |
| `fun _ => body` | `V1` binds a fresh `x'` | `v2VarFree x' body = false` and `letEnvVarFree x' ctx.letEnv = false` |
| `match` on `Nat` / `List` | `V1` binds the induction hypothesis `r` | `v2VarFree r s = false` on non-recursive `matchNat`/`matchList` and root-only `V2ParamsBodyMatch.nilNatRec`/`nilListRec`, plus `recBindersSafe` (requiring `r` non-wildcard and distinct from `selfFn`, all parameters, and pattern binders; each pattern binder distinct from `selfFn` and non-scrutinee parameters), `distinctNames`, a scrutinee-free motive (`v2MotiveVarFree scrutName m? = false`), `scrutName ≠ selfFn`, and `scrutBindersOk` (a step branch that uses the scrutinee has distinct, non-`_` pattern binders); inside the branches `scrutName` is a zeta binding of the constructor form (`ValCtx.bindScrut`: `zero`/`nil` in the base branch, `succ k`/`cons h t` in the step branch over the pattern binders, omitted when a pattern binder shadows it), so it matches only `V1` text for that form — added for `D4` and Issue #16, constructor form since Issue #38 |
| Omitted motive (`match`, `quotRec _`, etc.) | `V1` binds the motive variable | Nothing in the `V2` text is matched under it |
| `Quot A (x y. R)`, `cQuot a (x y. r)`, `quotRec (z. C) (a. f) ...`, `coeQuot (i. A, (x y. R))` | Both `V2` and `V1` carry identical binder names (`x, y`, `z, a`, `i, x, y`) | Exact binder-name match; `bindVar` / `bindDim` block outer zeta-`let` bindings mentioning those names (`FeijoaTests/V2.lean` §51c, `tests/alpha_invariance.py`) |
| `Pushout A B C f g`, `cPushout a b c f g`, `glueP [f g] c i`, `pushoutRec (z. C) (a. fl) (b. fr) (c i. fg) x`, `coePushout (i. A, B, C, f, g) r r' b` (`M10.4b`) | Both `V2` and `V1` carry identical binder names (`z`, `a`, `b`, `c, i`, `i`); short `glueP c i` fills `f, g` in `V1` from the expected `Pushout` type (`f?, g?` wildcards) | Exact binder-name match on `pushoutRec` and `coePushout`; `bindVar` / `bindDim` block outer zeta-`let` bindings mentioning those names; `glueP` short form matches `c` and `i` while the kernel checks `f, g` against the expected `Pushout` type (`FeijoaTests/V2.lean` §54c, `tests/alpha_invariance.py`) |
| `structure S ... where f1 : A1; ... end` & `e.field` (`M10.3`) | Deterministic parser expansion (`expandStructDecl`) introduces fresh `self` binder (`pickFreshSelfName_fresh`) and substitutes earlier fields via `fst`/`snd` chains on `self`; `.field` lowers to qualified `M.S_<field>` chains | `pickFreshSelfName_fresh` avoids every free/bound name in `sd`; `expandStructDecl_{names,head,proj_modes}` are pinned in `Feijoa/Audit.lean`; `V2Matches.proj` requires `resolveStructField ... = .ok chain` (rejecting ambiguous diamonds, unknown fields, unimported parents, and unqualified local capture; it checks the field name and arity, not which structure the receiver has, so a structure with the same `Σ` layout passes: open #154) with `ProjChainMatches` checking exact qualified projection arity `paramCount + 1`; `BindingPreserved.proj` preserves receiver binding (`FeijoaTests/V2.lean` §52c, `tests/alpha_invariance.py`) |
| `let x := e in body`, zeta form | `V2` binds `x`; `V1` has no binder | See the three rules below — added for `D5` and hardened in Issue #16 |
| `by { ... }` tactic blocks (`sym`, `trans`, `ap`, `cases`/`induction`, `rewrite`, `intro _`; `#156`) | Permitted only in `theorem`/`opaque` proof bodies (`Validate.lean` rejects `.byTactics` in `def` bodies and all statements); `V1` binds internal dimension/motive/J binders and subgoal branch binders | Internal dimension binders (`_d<k>`), motive binders (`_m<k>`), wildcard `intro _` (`_w<k>`), and `idRec` binders (`_y<k>`, `_p<k>`) are chosen via `pickFreshTacDim` / `pickFreshGenName` / `pickFreshWildName` avoiding `g.dctx`, `g.lctx`, `ctx.globals`, `ctx.decl`, and inner binders of abstracted motives/families (`etmBinderNames`); user-visible `cases`/`induction` subgoal binders keep readable defaults (`a`, `b`, `h`, `c`, `i`, `ih`) when fresh and fall back to `base<k>` when already in scope; `etmToSExpr` independently enforces capture-freedom (`FeijoaTests/V2.lean` §60, `tests/alpha_invariance.py`) |

Zeta-`let` rules (single scoped `ValCtx.letEnv : List (Name × LetSlot)` with `LetSlot := bound | zeta rhs rc? | blocked`):

1. **A `let` name never matches by name.** `varSame`, `noImpVarSame` and `globalApp` require `nameMatchable`: the nearest entry for `x` in `letEnv` is neither `.zeta` nor `.blocked`. The only way to match a use of `x` is `letVarZeta`, which matches the right-hand side `rhs` in its defining tail `outerEnv` and saved `rc?`.
2. **A later binder shadows cleanly and blocks what it would capture.** `bindVar x` (any term binder, including pattern variables and `V1`-only binders) prepends `(x, .bound)` and replaces every older `.zeta rhs rc?` whose `rhs` mentions `x` free with `(y, .blocked)` in place (and clears a saved `rc?` if `x = rc.ihVar`). `bindDim i` replaces every `.zeta rhs rc?` whose `rhs` mentions dimension `i` **free** (`v2DimOccurs`, pruning α-bound dimension binders `<i>`, `(i. A)`, `∀ i`, `com`/`hcom`/`fhcom`, `coe*`, `s1Rec`/`suspRec`/`pushoutRec`, and `match` `loop i`/`merid a i`; Issue #252) with `(y, .blocked)` in place. Keeping `.bound`/`.blocked` markers scoped in a single list prevents both transitive capture via re-`let` under a later binder and an outer zeta-`let` hijacking an inner `recCtx`.
3. **A `let` shadows like a binder.** `bindLet x` invalidates `recCtx` when `x` is the enclosing function, the recursion variable, the induction hypothesis, or a non-scrutinee parameter, so `let f := … in f k` is never read as a self-call.

**Formal guarantee (Issue #16).** `Feijoa/Frontend/V2/Binding.lean` (with `Binding/Defs.lean` and `Binding/Congr.lean`) proves `v2Matches_preserves_binding` and `checkV2ModsMatches_preserves_binding` strictly within **`[propext, Quot.sound]`** (pinned in `Feijoa/Audit.lean`): whenever `checkV2ModsMatches` accepts `(v2Mods, v1Mods)`, every variable, dimension, zeta-`let` expansion, and root-level recursive self-call in the elaborated `V1` AST resolves through `Feijoa.Frontend.lookupLocal` to the exact binding site corresponding to the `V2` source (`V2ModsBindingPreserved`, with `ParamsBodyBindingPreserved` deterministically pinning `selfFn`, `expParams`, `allParams`, and top-level parameter IDs). `FeijoaTests/V2.lean` §46n proves compile-time negative controls (`hygD4CaptureRefuted` and `hygBugBParamsBodyRefuted`) directly refuting concrete `D4` and `Bug B` capture witnesses.

The untrusted elaborator has matching guards at elaboration and de Bruijn printing: `canActivateRec` / `recCallUnshadowed` enforce `atBodyRoot`, `distinctElabNames`, pattern/parameter non-shadowing, and a scrutinee-free motive (preventing a pattern binder, outer wrapper or nested `match` from miscompiling a recursive call), and the branches of a recursive `match` (one whose branches call the declaration) are elaborated with the scrutinee bound to the branch's constructor form (`zero`/`succ k`, `nil`/`cons h t`; Issue #38), refusing `_` or repeated pattern binders there with `SCRUTINEE_NEEDS_NAMED_BINDERS`, `isSelfUnqual` requires `rc.scrutName ∈ env.explicitParams`, `etmToSExpr` returns `NAME_CAPTURE` when a term variable, dimension variable, or unqualified global would be printed under a nearer binder of the same name, and `pickFreshGenName` skips names used by any local, global, or the current declaration.

One consequence is visible to authors: whenever a non-dependent `let` (`usesInTy = 0` and `!usesVarInDepPos 0 body'`) would capture a free local variable, dimension variable, or unqualified global of its right-hand side under a shadowing binder in `body` (e.g., `let y := a in fun (a : Bool) => y`), the elaborator lowers it directly to its capture-avoiding annotated β-redex `((fun (y : A) => body') : Pi (_m : A) -> B) e'` (with a fresh Pi binder `_m` so an outer type variable in `B` is never captured either), which `V2Matches.letBetaAnn` / `V2ParamsBodyMatch.nilLetBetaAnn` and `BindingPreserved.letBetaAnn` validate directly (Phase 11.2, [ADR-17](../decisions.md#adr-17-name-based-validation-with-explicit-binder-hygiene)). Only genuinely dependent `let` bindings whose value must unfold definitionally under a shadowing binder (e.g., `let y := a in fun (a : Bool) => <i> y` for `Path Bool a a`) are still refused with `NAME_CAPTURE`.

## 5. Scoped Cubical Metavariables & Face-Monotonic Miller Unification

Every metavariable `?m` in `MetaStore` carries its exact creation triple context `(d, Φ, Γ)`, expected type, source `Span`, and optional user hole name `Option Name`.

### Unification Rules and Cubical Safety Invariants

1. **Term-scope safety:** A pattern constraint `?m[σ_d; σ_t] =?= rhs` requires `σ_t` to be a list of pairwise-distinct local term variables; every free term variable in `rhs` must appear in `σ_t` and is inverted via `σ_t⁻¹`.
2. **Dimension-scope safety:** `σ_d` must be a list of pairwise-distinct dimension variables (never endpoints `0`/`1`, which are non-linear and therefore postponed, not inverted!); every free dimension variable in `rhs` must appear in `σ_d`.
3. **Face monotonicity (`Φ` safety):** Whenever unification runs under a current face context `Φ_cur` and encounters `?m` created under `(d_m, Φ_m)`:
   - If `entailsDec d_cur (Φ_m⟨σ_d⟩) Φ_cur` is **false** (meaning `Φ_cur` is strictly stronger than `?m`'s creation face—for instance inside a `split` branch `[i = 0 -> ...]` or `Glue` partial element), `?m` is treated as **rigid/frozen** and the constraint is postponed rather than instantiating `?m` with a face-dependent solution!
   - Even when `Φ_cur` is not stronger, every candidate solution is re-checked in `?m`'s original `(d_m, Φ_m, Γ_m)` before committing.
4. **Occurs check & rigid-rigid decomposition:** Standard structural decomposition on `Sum`/`Pi`/`Sigma`/`PathP`/`List`/`Glue`/constructors and `whnf` unfolding up to fuel. Rigid-flex non-pattern constraints (e.g., `?m 0 =?= true`, `?m x x =?= x`) are pushed to the postponed queue and retried once other metas resolve.
5. **No silent guessing:** Any remaining unsolved anonymous metavariable (`_`/implicit) or postponed constraint at the end of a declaration fails cleanly with `UNSOLVED_META` carrying the metavariable's creation span and expected type.
6. **First-order approximation (`M10.0u`, defect `D12`; deferred since #12):** when two terms apply the same transparent global (both heads resolved under module visibility, so `M.f` and `f` agree, and looking through a shared `El`) to the same non-zero number of arguments, `unify` first compares the unfoldings as in rule 4. Only if that postpones a new term or level constraint, or fails, does it unify the level arguments and then the arguments pairwise; it keeps that result if it postpones nothing new, and otherwise the unfoldings' result. So `IsU ?op =?= IsU add` solves `?op := add` although the unfolding `?op zero x =?= x` has lost `?op`. Unfolding comes first because trying arguments first commits solutions the unfoldings never ask for: it rejected three programs the unifier accepted before (a definition that ignores or computes away its argument, while a later argument fixes the implicit), and it guessed an implicit that nothing determines ([research log](../research-log.md), `FeijoaTests/V2.lean` §47). When the unfoldings only postpone, the argument attempt is a guess, and it is deferred (#12, [same-head-unification.md](same-head-unification.md)): `unify` records the pair, and `drainPostponed` tries the recorded pairs, oldest first, only once no other constraint makes progress. Elaboration also drains when a shape check (a function type, a path type, a `Sigma`, …) meets a type stuck on a metavariable, guessing only the pairs that mention one of its metavariables (`whnfNeed` and `onDemandDrain` in `Elab.lean`). So for a head that is not injective, a later argument fixes the implicit before the guess is made (§47g, §47j). The guess is still made when elaboration needs the type before it has seen the deciding argument (§47l); `@f` supplies the implicit there. In a tactic block, the drains inside `exact`, `refine` and `apply` leave the pairs deferred, since a later tactic may supply the deciding argument; the block's final drain guesses; a tactic that inspects a shape (of the goal, a local, a function or a proof), and `apply` deciding how many arguments to peel, drain on demand; a term whose check fails on shape against an unsolved type metavariable is retried after the pairs that mention it; and a declaration that still fails is elaborated again with the guess made at once (`eagerSameHead`), as the `M10.0u` rule does, so the deferral never fails to elaborate a declaration that rule elaborates, unless the deferred attempt runs out of fuel; and a goal that a deferred pair decides is closed before a tactic is aimed at it (§47n). When the unfoldings fail outright (an occurs check), the pair is deferred the same way and also postponed, so it is checked again (#282); only a declared structure's head is still compared argument-first (`hasSameStructHead`, below). In an argument attempt, two spellings of one global, `M.f` and `f`, are the same term, so a deferred guess is not refused over a spelling; elsewhere a pair with no term or level metavariable, and no metavariable in a local definition's value, is left to the kernel, which resolves both. The argument attempt runs only when one side contains a term or level metavariable (otherwise there is nothing to solve and the kernel decides the conversion), and an attempt may itself attempt only `sameHeadRetries` (2) levels deep: each attempt re-unifies arguments the unfoldings already compared, so without the bound `k` nested transparent wrappers cost `2^k` steps (PR #1 review, §47i).

7. **Numeric literals (`M10.0n`, [numerals.md](numerals.md)):** two literals unify when their numbers are equal (equal leaves), and `0` unifies with `zero`. A literal `k+1` against `succ u` unifies `k` with `u` only when `u` has a term or level metavariable to solve; otherwise the problem is meta-free and is postponed, so the kernel decides it with its literal evaluator. `eWhnf` reduces `natRec` on a literal one step at a time, as the kernel does, so a dependent `match` on a literal reduces during elaboration. A literal is a `V2Leaf.natLit k`, it lowers to `SExpr.natLit k`, and `leafMatches` relates it to that literal only, so `Validate.lean` rejects a `V1` statement whose numerals differ from the source (`3` against `succ 2` included).

---

## 6. Bidirectional Elaboration Passes (`El`/`lift`, `let`, `match`, Tactics)

### 6.1 Implicit Arguments & Tarski Coercions
- **`V2MetaEnv`:** Built topologically across imported modules; records each declaration's `List BinderMode` (`explicit | implicit`). Calling `f` inserts fresh scoped metavariables for leading `.implicit` parameters (unless prefixed by `@f`, or checked against a `Pi` type whose binder is itself implicit).
- **Expected type of an application (issue #432):** for `f a₁ … aₙ` checked against `T`, the result type of `f` after its `n` explicit arguments is unified with `T` before `a₁` is checked (`propagateAppExpected` in `Elab.lean`), so an implicit that only `T` fixes is known while the arguments are checked: `truncRecProp isPropTrunc (fun a => inTrunc (inl a)) h` against `Trunc (Sum A B)` gets `B := Trunc (Sum A B)` first. It is a hint: it is skipped for `@f`, a spine with `{{e}}`, a result type that mentions a skipped parameter, a universe `T` (where a `lift` may be inserted instead) and a `T` with a redex of a lambda or checking-only form (`ETm.hasCheckRedex`, which the kernel may fail to infer where a solution copied from it is emitted, as in `compEquiv`); a failed unification, or one after which the result or `T` has such a redex (unfolding `ZRel (snd p, fst p) …` exposes `fst (snd p, fst p)`, as in `zNeg` of `examples/v2/Quotient.fj`), leaves the state as it was. Before that unification, a result `?m a₁ … aₖ` against `h b₁ … bⱼ` whose last `k` arguments are the same terms solves `?m := h b₁ … bⱼ₋ₖ` (`appFoPairs`). This first-order match is a guess, an exception to rule 5 of §5 confined to this hint: Miller unification postpones `?le x x =?= orEq r x x` (repeated variable), and the arguments and the kernel still check whatever the guess fixes. `FeijoaTests/V2/ExpectedApp.lean` holds the issue's forms and controls.
- **Type-position `El` insertion:** When expecting a `Ty` and an expression `a` synthesizes `U l`, emit `El a`.
- **Code-position reification:** When expecting `U l` and the author writes a type former (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `Sum`, `List`, `Pi`, `Sigma`, `PathP`, `Susp`, `Trunc`, `Id`, `Quot`, `Pushout`, `U j` with `j < l`), emit the corresponding level-`l` Tarski code (`cNat l`, `cSum`, `cQuot`, `cPushout`, etc.).
- **Level `lift` insertion:** When expecting `U l` and `a` synthesizes `U j` with `j < l`, emit `(l - j)` nested `lift` wrappers.

### 6.2 Local `let` Bindings Without Changing Core Syntax
Checking `Feijoa/Kernel/Check.lean` (`bidir`) revealed two subtleties for `let x (: A)? := e in body`:
1. In `V1` `bidir`, `(.lam A body)` synthesizes only when `body` synthesizes (not for checking-only `pair`/`inl`/`plam`/`split`/`nil`/`cons`), so a beta-redex needs an explicit type annotation `((fun (x : A) => body) : Pi (_m : A) -> B) e`.
2. In dependent cubical proofs (e.g., `Univalence.negFiberTrue` sharing a repeated `hcom` inside a pair whose second component's path boundary mentions `x`), `x ≡ e` must hold **definitionally** while checking `body`!

Therefore, `V2` elaborates `let x (: A)? := e in body` with a clean two-mode lowering:
- During `V2` elaboration, `x` is bound in the local `V2` context with **both** its type `A` and its definitional value `some e` (visible to `V2` `whnf` and boundary checks).
- When emitting canonical `V1` AST (`finishLetIn`, after zonking `A'`, `e'`, `body'`, and `bodyTy`):
  - Single-pass `scanVarUsage` inspects the zonked body `bodyZ` (`scanVarUsage_count_eq_countVar`), threading synthesized `.pi` types across curried applications and marking `depUse = true` only when `x` enters a type, motive, cofibration, universe code, dependent `Pi` parameter (`cod.countVar 0 > 0` or `dom.countVar target > 0`), dependent `Sigma` witness/projection, eliminator scrutinee under a dependent motive (`C.countVar 0 > 0`), cell boundary (`plam`, `split`, `com`/`hcom`/`fhcom`, `glueTm`, `idIn`, `s1Rec`, `suspRec`, `quotRec`, `pushoutRec`), or unsolved metavariable spine.
  - Whenever `AZ` and `bodyTyZ` have no unsolved term metavariables, `bodyTyZ` and any synthesized type of `bodyZ` do not mention `x`, `!uBody.depUse`, and `x` is used `0` times, `≥ 2` times, or once under a binder shadowing a free local/dimension/unqualified-global name of `eValZ` (`wouldShadow`, Phase 11.2), `finishLetIn` emits the sharing- and capture-avoiding annotated β-redex `((fun (x : AZ) => bodyZ) : Pi (_m : AZ) -> bodyTyZ) eValZ` with a fresh Pi binder `_m` (which `CoreIR` lowers directly to `IRExpr.letIn` with zero duplication, and which is proved judgmentally equal to `bodyZ[eValZ/x]`, binding-preserving, meta-free, and strictly linear in node count by `letBetaAnn_tmEq_zeta`, `checkV2Matches_letBetaAnn_preserves_binding`, `finishLetIn_zonked_all`, and `finishLetIn_shares_size_eq`, Issue #98).
  - Otherwise (unshadowed single use or dependent boundary/type), `finishLetIn` emits zeta-substituted `bodyZ[eValZ/x]`, preserving full definitional equality in the unmodified `V1` kernel (or refusing with `NAME_CAPTURE` if a dependent use lands under a shadowing binder).

### 6.3 Surface `match` & Structural Recursion Compilation
- Supported scrutinee types (`F1`–`F5`): `Empty`, `Bool`, `Nat`, `Sum A B`, `List A`, `S1`, `Susp A`, `Trunc A` (Swan's `Id` uses `idRec` directly or `by { rfl | sym | trans | ap }`; Set Quotients `Quot A R` use `quotRec` directly or `by { cases q; ... }`; Homotopy Pushouts `Pushout A B C f g` use `pushoutRec` directly or `by { cases x; ... }`).
- **Motive inference:** When `return (x. C)` is omitted and checking against expected type `E`, abstract occurrences of `scrut` in `E` to form `(x. E[x/scrut])`. If `scrut` is non-variable or motive inference is ambiguous, report `CANNOT_INFER` / `BAD_MATCH` asking for `return (x. C)`.
- **Structural recursion on `Nat` and `List`:** Inside `def f ... (x : Nat) (y₁ : B₁) ... : R := match x with | zero => ... | succ k => ... end`, recursion activates at the body root—optionally beneath top-level `let` bindings (zeta-expanded or beta-shared) that neither shadow `f`/parameters nor mention `x` free (`V2ParamsBodyMatch.{nilLetZeta, nilLetBeta, nilLetBetaAnn}`, Issue #35). When a recursive branch varies any trailing explicit parameter `yᵢ` (or `yᵢ`'s type mentions `x` free), the elaborator generalizes the maximal trailing explicit suffix into the recursor motive `(x. Pi (y₁ : B₁) -> ... -> R)` and branch lambdas (`fun (y₁ : B₁) => ...`), validated by `V2ParamsBodyMatch.{sufNatRec, sufListRec}` and proved binding-preserving by `ParamsBodyBindingPreserved.{sufNatRec, sufListRec}` (`D15`, Issue #5); definitions whose calls pass all trailing parameters unchanged stay ungeneralized so `evalNatLit` (`M10.0n`) continues to fire on `Nat`-motive recursions like `add`. Inside the branches the scrutinee `x` denotes the branch's constructor form, `zero` or `succ k` (for `List`, `nil` or `cons h t`), unless a pattern binder shadows it; the validator matches it only against that form and the binding-preservation proof covers it (`scrutSlot`, Issue #38). A `match` whose branches make no self-call keeps reading `x` as the argument, which has the same value there. The declaration's own unqualified name, unless a local binder shadows it, always means the declaration, even when an import exports the name (#230): the elaborator reads a call as a self-call or reports `NON_STRUCTURAL_RECURSION`, and the validator never matches the name as a global (`nameMatchable` requires `isOwnDeclName` false, from `ValCtx.declName`). Refused recursive self-calls report their specific cause and fix (`NON_STRUCTURAL_RECURSION` for non-predecessor calls, varying prefix parameters, non-root `match`, implicit scrutinee without `@f`, scrutinee in explicit motive, or scrutinee in an outer `let`; `NAME_CAPTURE` for pattern/`let`/inner-binder shadowing; `SCRUTINEE_NEEDS_NAMED_BINDERS` for `_` or repeated pattern binders when the branch uses the scrutinee), keeping termination checking strictly outside the kernel.

### 6.4 Batch Cubical Tactics (`by { ... }`) & HoTT-Respecting `rewrite`
A `by { ... }` block initializes a single goal `?g : (Ψ, Φ, Γ) ⊢ E` (using the declaration's expected type `E` or enclosing checking expectation) and executes tactics sequentially over the active goal stack:

| Tactic | Behavior / Emitted `V1` Core Term |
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
| `cases x` / `induction x` | Emits `emptyRec`/`boolRec`/`natRec`/`sumRec`/`listRec`/`s1Rec`/`suspRec`/`truncRec`/`quotRec`/`pushoutRec` with fresh motive binder `_m<k>` and readable-default branch binders (`a`, `b`, `h`, `c`, `i`, `ih`, falling back to `base<k>` when already in scope, `#156`) |
| `rewrite p` / `rewrite <- p` | **HoTT-respecting:** given `p : PathP (_. A) a b`, abstracts `b` (or `a`) in goal `E` to build family `_d. E[p @ _d / b]` with fresh `_d` (`#156`) and emits explicit `coe (_d. E[p @ _d / b]) 0 1 ?g'` (or `1 0`); for `Id`, uses fresh-binder `idRec` (`#156`). Never assumes UIP/K; fails with `REWRITE_MOTIVE_ILL_TYPED` if the abstracted family is not well-typed! |

---

## 7. CLI Contract & Diagnostics

```sh
feijoa check   [--v1-strict] [--emit-v1] [--emit-v1-dir DIR] [--goals] [--cache-dir DIR] [--strict-cache] [--trust-cache] [--fuel N] [--max-imports N] [--timeout-ms N] [--json] [--root DIR]... <file.fj>
feijoa extract [--v1-strict] [--fuel N] [--max-imports N] [--json] [--verify] [--allow-erased-assumptions] [--lift-bool] [--root DIR]... <file.fj> --entry <Mod.name> [--output <path.lean>]
```

- **Default mode (`V2`):** Accepts all `V1` and `V2` `.fj` files; runs `V2` parse → `V2` elab → verified `checkV2ModMatches` → verified `V1` `Resolve` + `Kernel` (and `Extract` for `feijoa extract`).
- **`--v1-strict`:** Bypasses `V2` completely and runs the directly verified `V1` LL(1) parser (`checkFiles` / `extractFromFiles`).
- **`--emit-v1`:** Emits the elaborated canonical `V1` `.fj` source for the **root module** to stdout (after validation and kernel checking; cannot be combined with `--json` or `--goals`, which fail cleanly with exit `2` `USAGE_ERROR`). For multi-module projects, invoke `--emit-v1` per module as shown in [README.md](../../README.md#quick-start).
- **`--goals`:** Inspects open `?h` holes and reports each goal's `(Ψ, Φ, Γ)` context, expected type, and span in human or RFC 8259 `--json` format (cannot be combined with `--v1-strict` or `--emit-v1`). Never exits `0` when holes remain (`exit 1` with `status: "goals"` / `UNSOLVED_HOLE`).
- **Exit codes unchanged:** `0` accepted & hole-free, `1` syntax/elab/validation/kernel/extract/hole error, `2` CLI usage or file I/O error (JSON-formatted when `--json` is passed), `3` fuel, `--max-imports` or `--timeout-ms` exhaustion (`TIMEOUT`).
- **New `V2` diagnostic stage & codes (`Feijoa/CLI/Diagnostics.lean`):** stage `elab` (`OUT_OF_FUEL`, `UNSOLVED_HOLE`, `UNSOLVED_META`, `UNSOLVED_LEVEL_META`, `UNKNOWN_LEVEL_VAR`, `DUPLICATE_LEVEL_PARAM`, `LEVEL_ARITY_MISMATCH`, `META_SCOPE_ESCAPE`, `META_FACE_ESCAPE`, `TACTIC_IN_TRANSPARENT_DEF`, `UNKNOWN_NAME`, `UNKNOWN_QUAL_NAME`, `AMBIGUOUS_NAME`, `UNKNOWN_DIM_VAR`, `NOT_PI`, `NOT_SIGMA`, `NOT_PATH`, `NOT_SUM`, `NOT_LIST`, `NOT_SUSP`, `NOT_TRUNC`, `NOT_ID`, `NOT_QUOT`, `NOT_PUSHOUT`, `NOT_STRUCT`, `UNKNOWN_FIELD`, `AMBIGUOUS_FIELD`, `EXPECTED_TYPE`, `NOT_UNIVERSE`, `CANNOT_INFER`, `BAD_MATCH`, `NON_STRUCTURAL_RECURSION`, `REWRITE_MOTIVE_ILL_TYPED`, `TACTIC_FAILED`) and stage `validate` (`V2_STMT_MISMATCH`, `V2_BODY_MISMATCH`, `UNSOLVED_HOLE` for a named hole (#155), `TACTIC_IN_TRANSPARENT_DEF`, `V2_MODULE_HEADER_MISMATCH`, `V2_DECL_COUNT_MISMATCH`, `V2_MODULE_COUNT_MISMATCH`).

---

## 8. Mandatory `V2` Negative Test Corpus

Every `V2` milestone lands paired negative tests in `FeijoaTests/V2.lean` and `tests/extraction.sh`:

| Category | Mandatory negative tests | Target milestone |
| --- | --- | --- |
| **Statement tampering & capture** | Planted buggy elaborator altering a `theorem` type (replacing `PathP` with `Unit`, swapping endpoints, dropping a binder, inserting an extra arg at an explicit slot) plus kernel-valid adversarial bypasses (`eqPath`/`path` dependent-carrier dim capture, `prod`/`arrow` binder capture) rejected by `checkV2ModMatches` (`V2_STMT_MISMATCH`); vacuous `¬ V2ModuleGraphValid _ _ []` | `M5.1` / post-review |
| **Transparent-`def` tampering** | Planted buggy elaborator altering a `def` body (`add` replaced with `fun _ _ => zero`, swapped `match` branch, wrong constructor head) plus kernel-valid adversarial bypasses (`recSelfCall` argument-dropping & shadowed `recCtx`, shadowed `letEnv`, dropped unused `let`, bogus-type annotated `letZeta`) rejected by `checkV2ModMatches` (`V2_BODY_MISMATCH`); `by { ... }` inside transparent `def` rejected (`TACTIC_IN_TRANSPARENT_DEF`) | `M5.1` / `M5.4` / post-review |
| **Term & dim scope escape** | Metavariable created outside `fun (x : Nat) => ...` or `<i> ...` cannot be solved by a term mentioning `x` or `i` (`META_SCOPE_ESCAPE` / `UNSOLVED_META`) | `M5.2` |
| **Cubical face-strength escape** | Metavariable created under `Φ = []` cannot be instantiated inside `split [i = 0 -> ... \| i = 1 -> ...]` using face-local equations (`META_FACE_ESCAPE` / `UNSOLVED_META`) | `M5.2` |
| **Non-pattern & ambiguous implicits** | Non-linear `?m 0 =?= true` or ambiguous `nil = nil` without carrier type is rejected (`UNSOLVED_META` / `CANNOT_INFER`), never guessed silently | `M5.2` |
| **Non-structural recursion & bad `match`** | Non-decreasing recursive call `f (succ k)` rejected (`NON_STRUCTURAL_RECURSION`); incomplete `match` branches or bad `S1` `loop` boundary rejected | `M5.3` |
| **Holes & HoTT-unsafe `rewrite`** | Batch `feijoa check` rejects any `?h` hole (`UNSOLVED_HOLE`, exit `1`); `rewrite` attempting to eliminate a self-loop `p : a = a` via UIP/K fails cleanly (`REWRITE_MOTIVE_ILL_TYPED` / `TYPE_MISMATCH`) | `M5.4` |
| **Universe-polymorphism levels & validation (`F5b`)** | Unsolved phantom level meta (`UNSOLVED_LEVEL_META`), duplicate level params (`DUPLICATE_LEVEL_PARAM`), unknown level vars (`UNKNOWN_LEVEL_VAR`), and level arity mismatch (`LEVEL_ARITY_MISMATCH`) rejected; plus 7 adversarial kernel-valid universe-tampering regressions (`decl.levelParams` tampering, `U l` / `cBase l` / `const.{ls}` / `cU` / `rec` level tampering, `V2_STMT_MISMATCH`/`V2_BODY_MISMATCH`) | `M6.8` / `M6.9` |
| **Levels compared by value (#471)** | Equal levels written differently accepted (`U (succ 0)`, `U (max u 0)`, `g.{succ 0}`); a kernel-valid `V1` whose level has another value rejected (`V2_STMT_MISMATCH`/`V2_BODY_MISMATCH`); the comparison agrees with evaluation on small levels (`FeijoaTests/V2/LevelEquality.lean`) | #471 |
| **Swan's `Id` & validation (`F5c`)** | Non-`Id` targets (`NOT_ID`) and non-constant `idIn φ p` (`BAD_ID_CONSTANT`) rejected in both `V2` and `--v1-strict`; plus 6 adversarial kernel-valid `Validate.lean` bypass regressions (`Id` endpoint swap, `cId` tampering, `idIn` cofibration swap, `idRec` branch tampering, `coeId` dim swap, `let`-shadowing through `idRec`, `40d`–`40i`) | `M6.13` / `M6.14` |
| **Set Quotients & validation (`F6a`)** | Non-`Quot` targets (`NOT_QUOT`) and `quotEq` boundary mismatches rejected in both `V2` and `--v1-strict`; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (`Quot`/`cQuot` swapped relation binders, `quotIn`/`quotEq`/`quotTrunc`/`quotRec`/`coeQuot` tampering, zeta-`let` capture under `Quot`/`quotRec`/`coeQuot` binders, `FeijoaTests/V2.lean` §51c) and 4 `tests/alpha_invariance.py` templates | `M10.2` |
| **Homotopy Pushouts & validation (`F6b`)** | Non-`Pushout` targets (`NOT_PUSHOUT`) and `glueP` boundary mismatches rejected in both `V2` and `--v1-strict`; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (`Pushout`/`cPushout` swapped span maps, `inlP`→`inrP`, explicit & short `glueP` tampering, `pushoutRec` branch & binder tampering, `coePushout` direction swap, zeta-`let` capture under `pushoutRec` & `coePushout` binders, `FeijoaTests/V2.lean` §54c) and 5 `tests/alpha_invariance.py` templates | `M10.4b` |
| **Named Structures & validation (`M10.3`)** | Non-structure/plain-`Sigma` targets (`NOT_STRUCT`), unknown fields (`UNKNOWN_FIELD`), ambiguous diamond fields (`AMBIGUOUS_FIELD`), wildcard/duplicate/colliding params or fields rejected; plus 10 adversarial kernel-valid `Validate.lean` bypass regressions (wrong field, dropped `.field`, forged ambiguous diamond, raw `fst`, wrong receiver, statement tampering, swapped projection body, zeta-`let` capture under `.field`, unqualified local capture of `S_field`, skipped parent chain step, `FeijoaTests/V2.lean` §52c) and 5 `tests/alpha_invariance.py` templates | `M10.3` |
| **Sections (`M10.3s`)** | Proof mentioning an un-included section `variable` (`UNKNOWN_NAME`) or `universe` (`UNKNOWN_LEVEL_VAR`) cannot alter a statement (also proved as `expandSectionDecl_body_irrelevant`); `include` never leaks past `end`; mismatched `section Foo ... end Bar`, unclosed `section`, unknown `include`, wildcard/duplicate/shadowing section variables/universes rejected (`FeijoaTests/V2.lean` §53, `tests/boundaries.sh`, `tests/alpha_invariance.py`) | `M10.3s` |
| **`V1` strict isolation** | `feijoa check --v1-strict` rejects `V2`-only syntax (`let`, `match`, `by`, `{A : U 0}`, `structure`, `section`) cleanly while accepting all `examples/*.fj` and all `--emit-v1` outputs | `M5.1` / `M5.5` / `M6.9` / `M6.14` / `M10.2` / `M10.3` / `M10.3s` / `M10.4b` |

---

## 9. `V2` Extensions (Phases 9–10)

Two zero-kernel-change surface upgrades extend `V2` for larger HoTT and Quince-scale mathematical libraries while keeping `Feijoa/Rules` and the verified `V1` kernel untouched:

1. **Targeted authoring ergonomics (implemented in `M9.2`):**
   - Wildcard `_` binders in term lambdas (`fun _ _ => <i> tt`, `fun x _ => emptyRec _ x`) and `intro _`, lowered to capture-free fresh `_w<k>` binder names (`pickFreshWildName`) and verified by `V2Matches.lamWild` (`v2VarFree = false`, `letEnvVarFree = false`).
   - Complete eliminator/cubical type synthesis in `inferETmType?` (`Unify.lean`), enabling automatic `ELvl` inference when polymorphic combinators (`ap`, `trans`, `transport`) meet `match`-defined type families and raw `PathP` codomains without explicit `.{0, 0}` annotations.
   - HoTT-respecting `rewrite p` / `rewrite <- p` for Swan's `Id` (`Tactic.lean`), emitting explicit `idRec` transport with strict `reflId` computation while rejecting UIP-assuming self-loops with `REWRITE_MOTIVE_ILL_TYPED`.
2. **Named `structure` / record hierarchies (implemented in `M10.3`):**
   - `structure Name.{u} (params...) : retTy (extends [field :] Parent args, ...)? where field : Ty; ... end` and postfix `e.field` projections live strictly in `Feijoa/Frontend/V2/` (`Struct.lean`, `Parser.lean`, `Validate.lean`, `Binding/`, `Unify.lean`, `Elab.lean`) with zero kernel changes:
     - `expandStructDecl` deterministically expands each `structure` into `[S, S_mk, S_<p1>, ..., S_<fk>]` over right-nested dependent `Σ` types with a fresh `self` binder (`pickFreshSelfName_fresh`) and capture-free substitution of earlier fields (`v2SubstFields`); specification theorems `pickFreshSelfName_fresh`, `expandStructDecl_names`, `expandStructDecl_head`, and `expandStructDecl_proj_modes` are proved strictly in `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`.
     - `Unify.lean` (`hasSameStructHead`) keeps declared structures folded during inference (unifying level and term arguments first, falling back to unfolding if needed), and `Elab.lean` (`findFoldedStructHead` + `applyStructProjChain`) resolves `.field` through `resolveStructField` and always emits qualified `.gvar (some pMod) pDecl ls` calls so local variables cannot capture projections.
     - `Validate.lean` (`V2Matches.proj`, `ProjChainMatches`, `projStepArity?`) verifies every `.field` against `resolveStructField` and exact qualified projection arity `paramCount + 1` (syntactic over declared `V2StructMeta`, while the verified `V1` kernel checks full dependent types on the resulting `V1` declarations). Structures are transparent `Σ` definitions, so the kernel does not tell two structures with the same layout apart, and the validator does not yet tie a projection to its receiver's structure (open #154).

### Abstraction features

The owner set the order of these on 2026-11-26. The preferences behind them are ADR-18 and ADR-19 in [decisions.md](../decisions.md), and each remains open to revision by a stage report.

1. **Unify arguments when unfolding gets stuck (`M10.0u`, defect `D12`; landed).** Rule 6 of §5 above. The plan proposed trying the arguments *before* unfolding; measurement reversed the order, because arguments first committed solutions for definitions that ignore or compute away an argument and rejected programs the unifier had accepted. The rule looks through `El`, so it fires on types, and it can only produce a solution that the kernel then checks, so it adds no trusted code. For `M10.3` this means a folded structure type such as `IsMonoid op unit` stays folded during unification (`hasSameStructHead`), while ordinary definitions still unfold first.
2. **Named structures (`M10.3`; landed), meeting all four acceptance criteria (`examples/v2/Algebra.fj`, `assumptions: []`).**
   - A structure's type is a named head: `IsMonoid op unit` stays folded during inference (`hasSameStructHead`), inferring `{A}`, `{op}`, `{e}` directly (`monoidOp natAddMonoid`, `monoidPow natMulMonoid`).
   - `extends` generates the parent projection as a named function (`IsMonoid_toIsSemigroup`, `IsRing_toIsAbGroup`, `IsRing_toIsMonoid`, `IsLattice_toIsPoset`), so that proofs and any later instance search share one path through a hierarchy.
   - Property structures (`IsPreorder`–`IsLattice`, `IsSemigroup`–`IsRing`, proved `isProp`) and data-carrying structures (`Magma`, `Poset`) share one `structure` declaration form; operation classes (`BinOp`, `UnOp`, `Plus`) are plain `def`s.
   - A structure that a carrier can carry twice (`Nat` carrying `natAddMonoid : IsMonoid add 0` and `natMulMonoid : IsMonoid mul 1`) takes its operations as parameters, keeping both distinct without a search rule.
3. **Sections (`M10.3s`; landed).** `section [Name]`, `universe`, `variable`, `include`, and `end [Name]` live purely in `Feijoa/Frontend/V2/Section.lean` and `Parser.lean` (`Validate.lean` and the verified `V1` kernel are completely unchanged). After module-aware dot disambiguation (`rewriteKnownModItems`), `expandSectionItems` expands each declaration (including `structure`s inside sections) by prepending the active section variables mentioned in its signature or named by `include`, transitively closed under the variables their types mention, in the exact order declared, followed by the declaration's own parameters (and analogously for section `universe`s). Five specification theorems are proved strictly within `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`: `selectSectionVars_sublist`, `selectSectionVars_direct_mem`, `selectSectionVars_dep_mem`, `expandSectionDecl_spec`, and `expandSectionDecl_body_irrelevant` (proving statically that changing a proof/body can never alter a statement). Section abbreviations remain a separate follow-up (requiring a binder-hygiene row because they expand to `let`).
4. **Selective, hiding, qualified & aliased import controls (`Phase 11.4`; landed).** `import [qualified] Mod [as Alias] [(a, b) | hiding (a, b)]` uses contextual keywords in `Parser.lean` (`qualified`/`as`/`hiding` stay ordinary identifiers outside `import` headers), rejects conflicting aliases via `buildModAliasesChecked` (proved deterministic in `buildModAliasesChecked_consistent`), and rewrites aliases canonically across `.qvar`, `@Alias.decl`, `.proj`, tactics, and `structure ... extends`. `Validate.lean` (`varVisibleUnqual`, `varResolvesToImport`, `varQual`, `noImpVarQual`, `globalAppQual`) and `Binding.lean` (`v2Matches_preserves_binding`) prevent tampered `.fjc` hints from smuggling hidden/qualified names or hijacking local/current-module references; four `[propext]` specification theorems (`resolveMetaUnqual_curMod_wins`, `resolveMetaUnqual_uniqueImport_sound`, `resolveMetaUnqual_blocked_never_unique`, `allowsImportName_all_qualified`) plus `buildModAliasesChecked_consistent` are pinned in `Feijoa/Audit.lean`, with zero `V1` kernel changes.
5. **Instance arguments ([ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower)).** A third binder form, methods and `instance` declarations, with one operator table proposed. The search runs in the untrusted elaborator, and a verified check limits what an instance slot may hold. The rules, the slot check and what each stage covers are in [instance-args.md](instance-args.md); ADR-19 records the decision and its status. Operators were not trialled, and which token is multiplication is still open, since `A * B` is the product of types today.
6. **Not planned now (ADR-18).** Module types, functors, canonical structures, instance priorities, coercions and user-defined notation.
