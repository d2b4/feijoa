# Language and Proof Development

The front end (`Feijoa/Frontend`) turns `.fj` source files, written by people and agents in the surface language, into explicit core declarations submitted to the [cubical kernel](kernel.md), and renders errors, goals, and assumption reports back in terms the author wrote.

This document describes the front end in the three stages in which it was built: the explicit core language, the surface language that `feijoa check` reads, and the server for agents.

## Staged front-end roadmap

| Stage | Status / Target phase | What it contains | How it relates to soundness |
| --- | --- | --- | --- |
| **Core: annotated `.fj`** | **Verified (`F1`–`F6b`)** | Explicit modules, imports, optional `.{u, v}` level binders & `Mod.name.{l1, l2}` instantiations (`SLvl`: `0`, `u`, `succ l`, `max l1 l2`), typed binders, eliminators, explicit path/cofibration/Kan/universe/`Glue`/`List`/`S1`/`Susp`/`Trunc`/`Id` annotations; no implicit arguments or tactics | Printed by `--emit-core` and not read back ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)); name resolution and elaboration are **directly verified** in Lean (`checkCoreModules_sound`) ([correctness.md](correctness.md)) |
| **Surface: ergonomic elaborator & batch tactics** | **Verified (`F1`–`F6b`, `M5.0`–`M6.14`)** | Parameter telescopes, `.{u, v}` level params & automatic level-meta inference (`ELvl`), implicit arguments `{x : A}` / `@f`, `A -> B` / `A * B`, `Path` / `=` / `Id`, `let`, `El`/`lift` insertion, typed holes `?h`, scoped `(Ψ, Φ, Γ)` metavariables, face-monotonic Miller unification, `match`/structural recursion compiled to eliminators (incl. `Susp` & `Trunc`), `by { ... }` batch tactics (incl. `rfl`/`sym`/`trans`/`ap` on `Id` + HoTT `rewrite`) | Untrusted total elaborator emits canonical core `CoreModule`; **verified validator (`checkSurfaceModMatches_sound`) + verified core checker** validate every declaration ([elaborator.md](elaborator.md)) |
| **Agent server (LSP)** | **Verified (`M7.1`–`M7.6`)** | LSP 3.17 server for agents (`feijoa lsp`; no text-editor features, [ADR-26](../decisions/adr-26-no-editor-features.md)), live diagnostics, `feijoa/goals` (every open goal of a document), in-memory verified incremental prefix reuse, and zero-dependency Python CLI/MCP agent bridges (`tools/`) | Shares the same verified checker; in-memory LSP prefix reuse is backed by `checkCoreModules_resume_sound` / `checkDeclPrefix_resume_sound`, and `tools/` sit 100% outside the TCB ([agent-tooling.md](agent-tooling.md)) |

## Core stage: Grammar of the printed core language

For the surface language that authors write, see [surface-grammar.md](surface-grammar.md).

The grammar below predates `F6`. The `F6a`/`F6b` forms (`Quot`, `cQuot`, `quotIn`, `quotEq`, `quotTrunc`, `quotRec`, `Pushout`, `cPushout`, `inlP`, `inrP`, `glueP`, `pushoutRec`) follow the same pattern; [rule-sheet.md §8](rule-sheet.md) states their rules, and `Feijoa/Frontend/Surface/PrettyCore.lean` is the printer.

Feijoa prints this syntax with `--emit-core` and does not read it, and no theorem ties the printed text to the grammar ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)). The core language has a small, auditable elaboration relation (`ElaboratesDecl`). Every binder carries its type, eliminators name their motives explicitly, and syntax maps almost 1-to-1 to [rule-sheet.md](rule-sheet.md).

```ebnf
Module     ::= "module" ModName Import* Decl*
Import     ::= "import" ModName

LevelParams ::= ".{" Ident ("," Ident)* "}"                           (* F5b *)
LevelInst   ::= ".{" Lvl ("," Lvl)* "}"                               (* F5b *)
Lvl         ::= NatLit | Ident | "(" "succ" Lvl ")" | "(" "max" Lvl Lvl ")"

Decl       ::= "def"     Ident LevelParams? ":" Expr ":=" Expr        (* transparent *)
             | "opaque"  Ident LevelParams? ":" Expr ":=" Expr        (* opaque *)
             | "theorem" Ident LevelParams? ":" Expr ":=" Expr        (* opaque proof *)
             | "axiom"   Ident LevelParams? ":" Expr                  (* assumption *)

Dim        ::= "0" | "1" | Ident

(* F2 verified cofibrations — precedence: forall < \/ < /\ < atom *)
Cof        ::= "forall" Ident "." Cof | CofOr
CofOr      ::= CofAnd ("\\/" CofOr)?
CofAnd     ::= CofAtom ("/\\" CofAnd)?
CofAtom    ::= Dim "=" Dim | "(" Cof ")"

Expr       ::= "Sum" Atom Atom
             | "Pi" "(" Ident ":" Expr ")" "->" Expr
             | "Sigma" "(" Ident ":" Expr ")" "*" Expr
             | "PathP" "(" Ident "." Expr ")" Atom Atom
             | "U" Lvl | "El" Atom | "lift" Atom                                   (* F3/F5b *)
             | "cEmpty" Lvl | "cUnit" Lvl | "cBool" Lvl | "cNat" Lvl               (* F3/F5b *)
             | "cU" Lvl Lvl                                                        (* F3/F5b: j < l *)
             | "cSum" Atom Atom                                                    (* F3/F5b *)
             | "cPi" "(" Ident ":" Atom ")" "->" Expr                              (* F3/F5b *)
             | "cSigma" "(" Ident ":" Atom ")" "*" Expr                            (* F3/F5b *)
             | "cPathP" "(" Ident "." Expr ")" Atom Atom                           (* F3 *)
             | "Glue"  "[" Cof "->" "(" Expr "," Expr ")" "]" Atom                 (* F3 *)
             | "cGlue" "[" Cof "->" "(" Expr "," Expr ")" "]" Atom                 (* F3 *)
             | "List" Atom | "cList" Atom | "cS1" Lvl                              (* F4/F5b *)
             | "Susp" Atom | "cSusp" Atom | "Trunc" Atom | "cTrunc" Atom           (* F5 *)
             | "Id" Atom Atom Atom | "cId" Atom Atom Atom                          (* F5c *)
             | "fun" "(" Ident ":" Expr ")" "=>" Expr
             | "<" Ident ">" Expr                                                  (* plam *)
             | "fst" Atom | "snd" Atom | "succ" Atom | "inl" Atom | "inr" Atom
             | "cons" Atom Atom | "loop" Dim                                       (* F4 *)
             | "merid" Atom Dim | "inTrunc" Atom | "squash" Atom Atom Dim          (* F5 *)
             | "idIn" "[" Cof "]" Atom | "reflId" Atom                             (* F5c *)
             | "boolRec"  "(" Ident "." Expr ")" Atom Atom Atom
             | "natRec"   "(" Ident "." Expr ")" Atom "(" Ident Ident "." Expr ")" Atom
             | "sumRec"   "(" Ident "." Expr ")" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom
             | "emptyRec" "(" Ident "." Expr ")" Atom
             | "listRec"  "(" Ident "." Expr ")" Atom "(" Ident Ident Ident "." Expr ")" Atom (* F4 *)
             | "s1Rec"    "(" Ident "." Expr ")" Atom "(" Ident "." Expr ")" Atom             (* F4 *)
             | "suspRec"  "(" Ident "." Expr ")" Atom Atom "(" Ident Ident "." Expr ")" Atom  (* F5 *)
             | "truncRec" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom Atom             (* F5 *)
             | "idRec"    "(" Ident Ident "." Expr ")" Atom Atom Atom Atom                    (* F5c *)
             | "split" "[" Cof "->" Expr "|" Cof "->" Expr "]"                                (* F2 *)
             | "com"   "(" Ident "." Expr ")" Dim Dim "[" Cof "->" Ident "." Expr "]" Atom    (* F2 *)
             | "fhcom" Atom Dim Dim "[" Cof "->" Ident "." Expr "]" Atom                      (* F2 *)
             | "coe"   "(" Ident "." Expr ")" Dim Dim Atom                                    (* F2 *)
             | "coeSusp" "(" Ident "." Expr ")" Dim Dim Atom                                  (* F5 *)
             | "coeTrunc" "(" Ident "." Expr ")" Dim Dim Atom                                 (* F5 *)
             | "coeId" "(" Ident "." Expr "," Expr "," Expr ")" Dim Dim Atom                  (* F5c *)
             | "hcom"  Atom Dim Dim "[" Cof "->" Ident "." Expr "]" Atom                      (* F2 *)
             | "glue"   "[" Cof "->" "(" Expr "," Expr "," Expr ")" "]" Atom Atom             (* F3: φ, T, e, t, B, a *)
             | "unglue" "[" Cof "->" Expr "]" Atom Atom                                       (* F3: φ, e, B, g *)
             | App

App        ::= Atom (Atom | "@" Dim)*
Atom       ::= "Empty" | "Unit" | "Bool" | "Nat" | "S1"
             | "tt" | "true" | "false" | "zero" | "abort" | "nil" | "base"                    (* F2/F4 *)
             | "north" | "south"                                                              (* F5 *)
             | NatLit                                                     (* M10.0n: Nat literal *)
             | ModName LevelInst? | "(" Expr "," Expr ")" | "(" Expr ":" Expr ")" | "(" Expr ")"
```

**Numerals (`M10.0n`).** A `NatLit` token is a maximal string of decimal digits (`007` is `7`). In an `Atom` it is a `Nat` literal (core `natLit k`, [numerals.md](numerals.md)). In a `Dim` slot it is still the endpoint `0` or `1`, and in a `Lvl` slot a level. Those slots ask for `Dim` or `Lvl`, never `Atom`, and none follows an application spine directly, so `p @ 0`, `U 0` and `.{0}` keep their meaning and every program accepted before parses to the same tree. `--emit-core` prints a literal in decimal.

### Checked explicit examples (`examples/`)

- **`F1`:** [`examples/NatAdd.fj`](../../examples/NatAdd.fj) (`add`, `add_zero_left`, proof-erased `certAdd`), [`examples/Funext.fj`](../../examples/Funext.fj), and multi-file [`examples/NatBase.fj`](../../examples/NatBase.fj) + [`examples/NatClient.fj`](../../examples/NatClient.fj).
- **`F2`:** [`examples/Path.fj`](../../examples/Path.fj) (`coeNat`, dependent-`coe` `transportCert`, `refl`, `transport`, `sym`, `trans`, `cong`, `funext`, Cartesian connection `conn`, singleton contractibility `contr`, `symRefl`, propositional `J` `symSym`) and [`examples/NatPaths.fj`](../../examples/NatPaths.fj) (`add_zero_right`, `add_succ_right`, `add_comm`, and certified dependent-`coe` `certAddComm`).
- **`F3`:** [`examples/Univalence.fj`](../../examples/Univalence.fj) (`19` declarations, `assumptions: []`: polymorphic `hfiber`, `isContr`, `Equiv`, `idEquiv`, `ua`, `notBool`, `notNot`, `negEquiv`, `uaNeg`, `negByUA`, `negByUARev`, 4 judgmental β-theorems, `dynUA`, `dynNatUA`) and multi-file [`examples/BinNat.fj`](../../examples/BinNat.fj) (`3` modules / `45` total declarations, `assumptions: []`: `conn0`, `conn1`, half-adjoint equivalence constructor `haEquiv`, `ParityNat`, `parityEquiv : ParityNat ≃ Nat`, `uaParity`, `natAddViaParity`, and `natAddViaParity_2_1`).
- **`F4`:** [`examples/List.fj`](../../examples/List.fj) (`2` modules / `19` total declarations, `assumptions: []`: polymorphic `length`, `append`, `map`, `reverse`, `flatten`, path proofs `append_length` and `length_map`, proof-erased `certAppend`) and [`examples/Circle.fj`](../../examples/Circle.fj) (`4` modules / `78` total declarations, `assumptions: []`: `Int := Sum Nat Nat`, `succPredIntEquiv` via `haEquiv`, `uaSuccInt`, `helix : S1 -> U 0`, `winding`, judgmental theorems `winding_{refl,loop,invLoop,loop2,cancel}`, object-language `¬ UIP` theorem `loop_ne_refl : (loopPath = reflBase) -> Empty`, and extractable `wind{Refl,Loop,InvLoop,Loop2,LoopCancel,Choice}`).

```text
module Examples.NatAdd

def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=
  fun (m : Nat) =>
    natRec (_. Pi (n : Nat) -> Nat)
      (fun (n : Nat) => n)
      (k rec. fun (n : Nat) => succ (rec n))
      m

theorem add_zero_left :
  Pi (n : Nat) -> PathP (_. Nat) (add zero n) n :=
  fun (n : Nat) => <i> n
```

Every token parses unambiguously, resolves in lexical term/dimension scopes, elaborates with zero hidden coercions, checks with empty assumption list `[]`, and lowers via `feijoa extract` to verified `CoreIR` and standalone native executables (with `--verify` checking `exported = IRExpr.eval exportedIR () := rfl` between the two printed Lean forms).

### From source to the kernel

1. **Lex and parse the surface language (total Lean function):** Preserve byte offsets and `(line, col)` spans on every AST node. Reject trailing garbage, duplicate module declarations, or syntax errors with exact locations.
2. **Import graph resolution:** Build the acyclic import graph from the root file; detect import cycles and missing modules deterministically.
3. **Elaboration and validation:** Fill in what the author left out, which gives a core module, and check that module against the source ([surface stage](elaborator.md)).
4. **Name & scope resolution:** In the core module, resolve ordinary variables against `Γ`, dimension variables against `Ψ`, and qualified/unqualified globals against `S`. Reject shadowed-import ambiguities explicitly unless qualified (`Mod.name`).
5. **Kernel terms:** Convert the resolved core module into explicit `Feijoa.Syntax` terms and submit each declaration in order to `Feijoa.Kernel.checkDecl`. Record the mapping `(sourceDecl, coreDecl)` for the file-checking theorem.

## Structured diagnostics (for humans and coding agents)

Both human and agent sessions depend on actionable errors. Every failure returns a typed `Diagnostic` (`Feijoa/CLI/Diagnostics.lean`), rendered as readable text by default or machine-readable JSON with `--json`:

```json
{
  "status": "error",
  "severity": "error",
  "stage": "kernel",
  "code": "BAD_OVERLAP",
  "module": "Examples.BadOverlap",
  "span": { "line": 2, "col": 1 },
  "declaration": "Examples.BadOverlap.bad",
  "message": "kernel error: split clauses disagree on overlapping face"
}
```

Implemented diagnostic behaviors (tested in `tests/extraction.sh`):
- **Distinct error stages & codes (`Feijoa/CLI/Diagnostics.lean`):** `cli` (`USAGE_ERROR`, `IO_ERROR` covering both root and imported file read failures, `EMIT_CORE_FAILED` for a module that cannot be printed faithfully, exit `2`), `lex`, `parse` (`EXPECTED_NAT_LIT`, `EXPECTED_LEVEL`, etc.), `import` (`MISSING_MODULE` exit `1`, `IMPORT_LIMIT_EXCEEDED` exit `3`), `elab`, `validate` (`SURFACE_STMT_MISMATCH`, `SURFACE_BODY_MISMATCH`, `TACTIC_IN_TRANSPARENT_DEF`, etc.), `resolve`, `kernel` (`TYPE_MISMATCH`, `COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `PATH_BOUNDARY_MISMATCH`, `INVALID_UNIVERSE_LEVEL`, `LEVEL_MISMATCH`, `LEVEL_ARITY_MISMATCH`, `UNBOUND_LEVEL_VAR`, `NOT_UNIVERSE`, `NOT_GLUE`, `BAD_GLUE_BOUNDARY`, `GLUE_EQUIV_MISMATCH`, `NOT_SUSP`, `NOT_TRUNC`, `NOT_ID`, `BAD_ID_CONSTANT`, `OUT_OF_FUEL`, etc.), and `extract` (`ENTRY_HAS_ASSUMPTIONS`, `DEPENDS_ON_AXIOM`, `DEPENDS_ON_OPAQUE`, `LIVE_CUBICAL_OP`, etc.). JSON diagnostic strings escape `"`, `\`, and the full [RFC 8259](../bibliography.md#rfc-8259) §7 control-character range (`U+0000`–`U+001F`).
- **Resource exhaustion (`OUT_OF_FUEL` / `IMPORT_LIMIT_EXCEEDED`):** Reports the failing stage (`whnf`, `conversion`, `typecheck`, or `import` loader budget `--max-imports`) and exits with status `3` rather than `1`.
- **Assumption audit output:** On success, `feijoa check` prints each declaration's transitive assumption list (`[]` for assumption-free theorems), both in text and in `--json` (`status: "ok"`, `modules`, `declarations[].assumptions`).
- **Planned enrichment:** Adding pretty-printed `expected`/`actual` terms (normalized under the same unfolding policy with restored binder names) and face/telescope context dumps to `Diagnostic`.

## Surface stage: Ergonomic elaboration and proof development

Once `F1`–`F3` check and extract cleanly in core, the surface language adds ergonomic authoring features without enlarging the trusted kernel:

1. **Scoped metavariables and Miller pattern unification:** Every metavariable `?m` carries the exact `(Ψ, Φ, Γ)` context and source span where it was created. Solutions must typecheck in that original context so a solution discovered under an extra binder or stronger face cannot escape its scope. Non-pattern constraints are postponed or reported with a clear ambiguity error—never guessed silently.
2. **Implicit arguments and level/lift insertion:** `{x : A}` binders, inferred motives where unambiguous, and automatic insertion of `El` and `lift` over Tarski universes.
3. **Surface pattern matching and structural recursion:** Compile `match` and structurally recursive definitions to `boolRec`/`natRec`/`sumRec`/`listRec`/`S1Rec` eliminators during elaboration. Keeping guardedness checkers for general `fix` out of the kernel avoids a historically common source of prover soundness bugs.
4. **Batch proof tactics and transport rewriting:**
   - Core tactics: `intro` (including `intro <i>`), `exact`, `refine`, `apply`, `rfl`, `sym`, `trans`, `ap`/`cong`, `split`, `cases`, `induction`, `rewrite` (`rewrite p` / `rewrite <- p`), and typed holes `?h` (accepted only in interactive/goal-inspection mode, **never** by `feijoa check`).
   - **HoTT-respecting `rewrite`:** Given a path `p : PathP (_. A) a b` and a goal in a family `C`, infer or request `C` and build an explicit `transport` term (`coe`)—never silently assume UIP/K.
5. **Validated elaboration contract:** Any heuristic elaborator must output explicit core terms plus evidence showing the elaborated *statement* matches the author's surface type annotation (preventing a buggy elaborator from silently changing the theorem statement before calling the kernel).

## Agent server: Module artifacts, caching, and interactive editing (Phase 7b)

Full specification in [agent-tooling.md](agent-tooling.md) and [ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture):

- **Interactive proof checking for agents (`feijoa lsp`, LSP 3.17):** Operates on immutable document snapshots with Lean-verified in-memory module-prefix and declaration-prefix reuse (`checkCoreModules_resume_sound`, `checkDeclPrefix_resume_sound`), exposing diagnostics and `feijoa/goals` while preserving each module's last-known-good snapshot for downstream dependents on broken edits. It has no text-editor features ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **Libraries and abstraction:** Plain parameterized modules and `Σ`/record interfaces (operations + laws), with restricted instance arguments on top ([instance-args.md](instance-args.md)). Instance search stays untrusted behind the kernel, and a verified check limits what an instance slot may hold. [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) records the decision and its status.

## Acceptance checks

| Capability | Stage | Status & observable check |
| --- | --- | --- |
| Unambiguous core checking (`F1`–`F6b`) | Core | **Verified:** Multi-module `.fj` files (`NatAdd`, `Funext`, `NatClient`, `Path`, `NatPaths`, `Univalence`, `BinNat`, `List`, `Circle`, plus `--emit-core` outputs of the `examples/surface/` modules incl. polymorphic `UniversePoly.fj` & Swan `Id` `Identity.fj`) check with `assumptions: []`; `COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `INVALID_UNIVERSE_LEVEL`, `DUPLICATE_LEVEL_PARAM`, `UNKNOWN_LEVEL_VAR`, `LEVEL_ARITY_MISMATCH`, `BAD_GLUE_BOUNDARY`, `PATH_BOUNDARY_MISMATCH`, `NOT_ID`, `BAD_ID_CONSTANT`, and boundary errors fail with exact `(line, col)` spans |
| Last-declaration integrity | Core | **Verified:** `BadLast.fj` (ill-typed final declaration) fails with exit code `1` and `TYPE_MISMATCH` on `Examples.BadLast.bad` |
| Scope-safe metavariables | Surface | **Verified:** A metavariable solution capturing a newer binder (`META_SCOPE_ESCAPE`) or stronger face (`META_FACE_ESCAPE`) is rejected with its creation context displayed |
| Hole rejection in batch mode | Surface | **Verified:** `feijoa check` rejects any declaration containing a named hole `?h` (`UNSOLVED_HOLE`), even one that later tactics close or that unification solves (#155), while `feijoa check --goals` reports open goals and exits `1` |
