# Language and Proof Development

The front end (`Feijoa/Frontend`) turns human- and agent-authored `.fj` source files into explicit core declarations submitted to the [cubical kernel](kernel.md), and renders errors, goals, and assumption reports back in terms the author wrote.

This document separates the front end into three explicit stages so `feijoa check` reaches a machine-checked file soundness theorem early (`V1`) without blocking on full unification or an LSP server (`V2`–`V3`).

## Staged front-end roadmap

| Stage | Status / Target phase | What authors write | How it relates to soundness |
| --- | --- | --- | --- |
| **`V1`: Annotated core `.fj`** | **Verified (`F1`–`F6b`)** | Explicit modules, imports, optional `.{u, v}` level binders & `Mod.name.{l1, l2}` instantiations (`SLvl`: `0`, `u`, `succ l`, `max l1 l2`), typed binders, eliminators, explicit path/cofibration/Kan/universe/`Glue`/`List`/`S1`/`Susp`/`Trunc`/`Id` annotations; no implicit arguments or tactics | Parser, resolver, and elaborator are **directly verified** in Lean against `Feijoa/Frontend/Grammar.lean` (`checkCharModules_sound`, `CLI.checkFiles_sound`) ([correctness.md](correctness.md)) |
| **`V2`: Ergonomic elaborator & batch tactics** | **Verified (`F1`–`F6b`, `M5.0`–`M6.14`)** | Parameter telescopes, `.{u, v}` level params & automatic level-meta inference (`ELvl`), implicit arguments `{x : A}` / `@f`, `A -> B` / `A * B`, `Path` / `=` / `Id`, `let`, `El`/`lift` insertion, typed holes `?h`, scoped `(Ψ, Φ, Γ)` metavariables, face-monotonic Miller unification, `match`/structural recursion compiled to eliminators (incl. `Susp` & `Trunc`), `by { ... }` batch tactics (incl. `rfl`/`sym`/`trans`/`ap` on `Id` + HoTT `rewrite`) | Untrusted total elaborator emits canonical `V1` `SModule`; **verified `V2` validator (`checkV2ModMatches_sound`) + verified `V1` checker** validate every declaration ([v2-elaborator.md](v2-elaborator.md)) |
| **`V3`: Agent proof server (LSP) & revalidated caches** | **Verified (`M7.1`–`M7.6`)** | Revalidated `.fjc` (`feijoa-cache-v2`, content-addressed by SHA-256) module cache (`--cache-dir`, `--strict-cache`, `feijoa cache gc`), LSP 3.17 server for agents (`feijoa lsp`; no text-editor features, [ADR-26](../decisions/adr-26-no-editor-features.md)), live diagnostics, `feijoa/goals` (every open goal of a document), in-memory verified incremental prefix reuse, and zero-dependency Python CLI/MCP agent bridges (`tools/`) | Shares the same verified checker; the verified `--cache-dir` check reads no disk object as a hint (since 2026-12-04, #154, #225), in-memory LSP prefix reuse is backed by `checkSModules_resume_sound` / `checkDeclPrefix_resume_sound`, and `tools/` sit 100% outside the TCB ([v3-tooling.md](v3-tooling.md)) |

## Stage `V1`: Concrete annotated `.fj` grammar (`F1`–`F6b` verified)

For the **authoritative grammar of Feijoa's current surface language**, see [surface-grammar.md](surface-grammar.md). On 2026-12-26 the owner decided that `V1` is no longer a target language ([ADR-27](../decisions/adr-27-core-language-not-a-target.md)). The `V1` EBNF below predates `F6` (`Quot`/`Pushout`); [rule-sheet.md §8](rule-sheet.md) states the `F6` rules, and `Feijoa/Frontend/Parser.lean` is authoritative for `V1` syntax.

`V1` prioritizes unambiguous LL(1) parsing and a small, auditable elaboration relation (`Feijoa/Frontend/Grammar.lean`). Every binder carries its type, eliminators name their motives explicitly, and syntax maps almost 1-to-1 to [rule-sheet.md](rule-sheet.md).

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

**Numerals (`M10.0n`).** A `NatLit` token is a maximal string of decimal digits (`007` is `7`). In an `Atom` it is a `Nat` literal (core `natLit k`, [numerals.md](numerals.md)). In a `Dim` slot it is still the endpoint `0` or `1`, and in a `Lvl` slot a level. Those slots ask for `Dim` or `Lvl`, never `Atom`, and none follows an application spine directly, so `p @ 0`, `U 0` and `.{0}` keep their meaning and every program accepted before parses to the same tree. `--emit-v1` prints a literal in decimal.

### Checked `V1` examples (`examples/`)

- **`F1`:** [`examples/NatAdd.fj`](../../examples/NatAdd.fj) (`add`, `add_zero_left`, proof-erased `certAdd`), [`examples/Funext.fj`](../../examples/Funext.fj), and multi-file [`examples/NatBase.fj`](../../examples/NatBase.fj) + [`examples/NatClient.fj`](../../examples/NatClient.fj).
- **`F2`:** [`examples/Path.fj`](../../examples/Path.fj) (`coeNat`, dependent-`coe` `transportCert`, `refl`, `transport`, `sym`, `trans`, `cong`, `funext`, Cartesian connection `conn`, singleton contractibility `contr`, `symRefl`, propositional `J` `symSym`) and [`examples/NatPaths.fj`](../../examples/NatPaths.fj) (`add_zero_right`, `add_succ_right`, `add_comm`, and certified dependent-`coe` `certAddComm`).
- **`F3`:** [`examples/Univalence.fj`](../../examples/Univalence.fj) (`19` declarations, `assumptions: []`: polymorphic `hfiber`, `isContr`, `Equiv`, `idEquiv`, `ua`, `notBool`, `notNot`, `negEquiv`, `uaNeg`, `negByUA`, `negByUARev`, 4 judgmental β-theorems, `dynUA`, `dynNatUA`) and multi-file [`examples/BinNat.fj`](../../examples/BinNat.fj) (`3` modules / `45` total declarations, `assumptions: []`: `conn0`, `conn1`, half-adjoint equivalence constructor `haEquiv`, `ParityNat`, `parityEquiv : ParityNat ≃ Nat`, `uaParity`, `natAddViaParity`, and `natAddViaParity_2_1`).
- **`F4`:** [`examples/List.fj`](../../examples/List.fj) (`2` modules / `19` total declarations, `assumptions: []`: polymorphic `length`, `append`, `map`, `reverse`, `flatten`, path proofs `append_length` and `length_map`, proof-erased `certAppend`) and [`examples/Circle.fj`](../../examples/Circle.fj) (`4` modules / `78` total declarations, `assumptions: []`: `Int := Sum Nat Nat`, `succPredIntEquiv` via `haEquiv`, `uaSuccInt`, `helix : S1 -> U 0`, `winding`, judgmental theorems `winding_{refl,loop,invLoop,loop2,cancel}`, object-language `¬ UIP` theorem `loop_ne_refl : (loopPath = reflBase) -> Empty`, and extractable `wind{Refl,Loop,InvLoop,Loop2,LoopCancel,Choice}`).

Note on **ADR-07 parser checkpoint (`F1`–`F4` cleared):** All `F3` and `F4` forms start with unique leading keywords (`U`, `El`, `lift`, `cEmpty`..`cGlue`, `Glue`, `glue`, `unglue`, `List`, `cList`, `nil`, `cons`, `listRec`, `S1`, `cS1`, `base`, `loop`, `s1Rec`). `Feijoa/Frontend/Parser.lean` completed `F4` at **`1,582` lines** (`Grammar.lean` `471` lines), keeping all 6 clauses of `checkCharModules_sound` directly proved within `[propext, Quot.sound]` for v1; switching to a parser with a validated elaborator waits for `V2`.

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

### `V1` pipeline steps

1. **Lex and parse (total Lean function):** Preserve byte offsets and `(line, col)` spans on every AST node. Reject trailing garbage, duplicate module declarations, or syntax errors with exact locations.
2. **Import graph resolution:** Build the acyclic import graph from the root file; detect import cycles and missing modules deterministically.
3. **Name & scope resolution:** Resolve ordinary variables against `Γ`, dimension variables against `Ψ`, and qualified/unqualified globals against `S`. Reject shadowed-import ambiguities explicitly unless qualified (`Mod.name`).
4. **Elaborate to core:** Convert resolved surface AST into explicit `Feijoa.Syntax` terms and submit each declaration in order to `Feijoa.Kernel.checkDecl`. Record the mapping `(sourceDecl, coreDecl)` for the file-checking theorem.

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
- **Distinct error stages & codes (`Feijoa/CLI/Diagnostics.lean`):** `cli` (`USAGE_ERROR`, `IO_ERROR` covering both root and imported file read failures, `EMIT_V1_FAILED` for printed `V1` that does not parse back, exit `2`), `cache` (`CACHE_TAMPERED`), `lex`, `parse` (`EXPECTED_NAT_LIT`, `EXPECTED_LEVEL`, etc.), `import` (`MISSING_MODULE` exit `1`, `IMPORT_LIMIT_EXCEEDED` exit `3`), `elab`, `validate` (`V2_STMT_MISMATCH`, `V2_BODY_MISMATCH`, `TACTIC_IN_TRANSPARENT_DEF`, etc.), `resolve`, `kernel` (`TYPE_MISMATCH`, `COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `PATH_BOUNDARY_MISMATCH`, `INVALID_UNIVERSE_LEVEL`, `LEVEL_MISMATCH`, `LEVEL_ARITY_MISMATCH`, `UNBOUND_LEVEL_VAR`, `NOT_UNIVERSE`, `NOT_GLUE`, `BAD_GLUE_BOUNDARY`, `GLUE_EQUIV_MISMATCH`, `NOT_SUSP`, `NOT_TRUNC`, `NOT_ID`, `BAD_ID_CONSTANT`, `OUT_OF_FUEL`, etc.), and `extract` (`ENTRY_HAS_ASSUMPTIONS`, `DEPENDS_ON_AXIOM`, `DEPENDS_ON_OPAQUE`, `LIVE_CUBICAL_OP`, etc.). JSON diagnostic strings escape `"`, `\`, and the full [RFC 8259](../bibliography.md#rfc-8259) §7 control-character range (`U+0000`–`U+001F`).
- **Resource exhaustion (`OUT_OF_FUEL` / `IMPORT_LIMIT_EXCEEDED`):** Reports the failing stage (`whnf`, `conversion`, `typecheck`, or `import` loader budget `--max-imports`) and exits with status `3` rather than `1`.
- **Assumption audit output:** On success, `feijoa check` prints each declaration's transitive assumption list (`[]` for assumption-free theorems), both in text and in `--json` (`status: "ok"`, `modules`, `declarations[].assumptions`).
- **Planned `V1+`/`V2` enrichment:** Adding pretty-printed `expected`/`actual` terms (normalized under the same unfolding policy with restored binder names) and face/telescope context dumps to `Diagnostic`.

## Stage `V2`: Ergonomic elaboration and proof development

Once `F1`–`F3` check and extract cleanly in `V1`, `V2` adds ergonomic authoring features without enlarging the trusted kernel:

1. **Scoped metavariables and Miller pattern unification:** Every metavariable `?m` carries the exact `(Ψ, Φ, Γ)` context and source span where it was created. Solutions must typecheck in that original context so a solution discovered under an extra binder or stronger face cannot escape its scope. Non-pattern constraints are postponed or reported with a clear ambiguity error—never guessed silently.
2. **Implicit arguments and level/lift insertion:** `{x : A}` binders, inferred motives where unambiguous, and automatic insertion of `El` and `lift` over Tarski universes.
3. **Surface pattern matching and structural recursion:** Compile `match` and structurally recursive definitions to `boolRec`/`natRec`/`sumRec`/`listRec`/`S1Rec` eliminators during elaboration. Keeping guardedness checkers for general `fix` out of the kernel avoids a historically common source of prover soundness bugs.
4. **Batch proof tactics and transport rewriting:**
   - Core tactics: `intro` (including `intro <i>`), `exact`, `refine`, `apply`, `rfl`, `sym`, `trans`, `ap`/`cong`, `split`, `cases`, `induction`, `rewrite` (`rewrite p` / `rewrite <- p`), and typed holes `?h` (accepted only in interactive/goal-inspection mode, **never** by `feijoa check`).
   - **HoTT-respecting `rewrite`:** Given a path `p : PathP (_. A) a b` and a goal in a family `C`, infer or request `C` and build an explicit `transport` term (`coe`)—never silently assume UIP/K.
5. **Validated elaboration contract:** Any `V2` heuristic elaborator must output explicit core terms plus evidence showing the elaborated *statement* matches the author's surface type annotation (preventing a buggy elaborator from silently changing the theorem statement before calling the kernel).

## Stage `V3`: Module artifacts, caching, and interactive editing (Phase 7b)

Full specification in [v3-tooling.md](v3-tooling.md) and [ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture):

- **Module artifacts (`.fjc`, `feijoa-cache-v2`):** Stored under the module's SHA-256 key, a Merkle hash of the schema version, mode, fuel, the checker binary's SHA-256, the source bytes' SHA-256 and the keys of the direct imports; each records those inputs, canonical `V1` source (`v1Source`), declaration summaries (`assumptions`, `span`, `declId`), and a SHA-256 of its own payload ([v3-tooling.md §3](v3-tooling.md#3-revalidated-disk-module-cache-feijoaclicachelean)).
- **Cache safety:** Without `--trust-cache`, `feijoa check --cache-dir` runs on the sources and reads no `.fjc` object as a hint, so the cache cannot make it accept anything the uncached check rejects (ADR-16; since 2026-12-04, #154, #225). When the sources are accepted, an object that is malformed or differs from the `V1` the run verified fails with `CACHE_TAMPERED` under `--strict-cache`, and is rewritten otherwise. The one exception is opt-in: `--trust-cache` counts modules whose cached objects match as checked without either check, and says so in its output ([v3-tooling.md §3.3](v3-tooling.md#33-trusted-cache---trust-cache-opt-in-issue-57)).
- **Interactive proof checking for agents (`feijoa lsp`, LSP 3.17):** Operates on immutable document snapshots with Lean-verified in-memory module-prefix and declaration-prefix reuse (`checkSModules_resume_sound`, `checkDeclPrefix_resume_sound`), exposing diagnostics and `feijoa/goals` while preserving each module's last-known-good snapshot for downstream dependents on broken edits. It has no text-editor features ([ADR-26](../decisions/adr-26-no-editor-features.md)).
- **Libraries and abstraction:** Plain parameterized modules and `Σ`/record interfaces (operations + laws), with restricted instance arguments on top ([instance-args.md](instance-args.md)). Instance search stays untrusted behind the kernel, and a verified check limits what an instance slot may hold. [ADR-19](../decisions.md#adr-19-explicit-structures-first-instance-search-gated-on-the-algebra-tower) records the decision and its status.

## Acceptance checks

| Capability | Stage | Status & observable check |
| --- | --- | --- |
| Unambiguous `V1` checking (`F1`–`F6b`) | `V1` | **Verified:** Multi-module `.fj` files (`NatAdd`, `Funext`, `NatClient`, `Path`, `NatPaths`, `Univalence`, `BinNat`, `List`, `Circle`, plus `--emit-v1` outputs of the `examples/v2/` modules incl. polymorphic `UniversePoly.fj` & Swan `Id` `Identity.fj`) check with `assumptions: []`; `COVER_NOT_ENTAILED`, `BAD_OVERLAP`, `BAD_CAP`, `INVALID_UNIVERSE_LEVEL`, `DUPLICATE_LEVEL_PARAM`, `UNKNOWN_LEVEL_VAR`, `LEVEL_ARITY_MISMATCH`, `BAD_GLUE_BOUNDARY`, `PATH_BOUNDARY_MISMATCH`, `NOT_ID`, `BAD_ID_CONSTANT`, and boundary errors fail with exact `(line, col)` spans |
| Last-declaration integrity | `V1` | **Verified:** `BadLast.fj` (ill-typed final declaration) fails with exit code `1` and `TYPE_MISMATCH` on `Examples.BadLast.bad` |
| Scope-safe metavariables | `V2` | **Verified:** A metavariable solution capturing a newer binder (`META_SCOPE_ESCAPE`) or stronger face (`META_FACE_ESCAPE`) is rejected with its creation context displayed |
| Hole rejection in batch mode | `V2` | **Verified:** `feijoa check` rejects any declaration containing a named hole `?h` (`UNSOLVED_HOLE`), even one that later tactics close or that unification solves (#155), while `feijoa check --goals` reports open goals and exits `1` |
| Reproducible & tamper-proof caching | `V3` | **Verified (`M7.1`–`M7.6`):** Modifying a cached `.fjc` artifact or changing a transparent dependency invalidates or rejects tampered hints (`CACHE_TAMPERED` under `--strict-cache`, automatic fallback re-elaboration otherwise; verified in `FeijoaTests/V2.lean` & `tests/extraction.sh`) |
