# Language and Proof Development

The front end (`Feijoa/Frontend`) turns human- and agent-authored `.fj` source files into explicit core declarations submitted to the [cubical kernel](kernel.md), and renders errors, goals, and assumption reports back in terms the author wrote.

This document separates the front end into three explicit stages so `feijoa check` reaches a machine-checked file soundness theorem early (`V1`) without blocking on full unification or an LSP server (`V2`–`V3`).

## Staged front-end roadmap

| Stage | Target phase | What authors write | How it relates to soundness |
| --- | --- | --- | --- |
| **`V1`: Annotated core `.fj`** | Phase 1 (`F1`–`F3`) | Explicit modules, imports, typed binders, eliminators, explicit path/cofibration/universe annotations; no implicit arguments or tactics | Parser, resolver, and elaborator are **directly verified** in Lean against the grammar and elaboration relation ([correctness.md](correctness.md)) |
| **`V2`: Ergonomic elaborator & batch tactics** | Phase 4 (`F4`+) | Implicit arguments `{x : A}`, typed holes `?h`, scoped metavariables, Miller pattern unification, surface `match`/recursion compiled to eliminators, transport-based `rewrite`, basic tactics | Untrusted elaborator emits explicit core candidates + correspondence witnesses; **verified validator + kernel** recheck every declaration |
| **`V3`: Interactive editor (LSP) & libraries** | Post-v1 | Document snapshots, goal-at-cursor, incremental module cache, record-based interfaces/typeclasses, specification search | Shares the same pure check entry point; cached artifacts are revalidated against source and core rules |

## Stage `V1`: Concrete annotated `.fj` grammar

`V1` prioritizes unambiguous parsing and a small, auditable elaboration relation. Every binder carries its type, eliminators name their motives explicitly, and syntax maps almost 1-to-1 to [rule-sheet.md](rule-sheet.md).

```ebnf
Module     ::= "module" ModName Import* Decl*
Import     ::= "import" ModName

Decl       ::= "def"     Ident ":" Expr ":=" Expr     (* transparent *)
             | "opaque"  Ident ":" Expr ":=" Expr     (* opaque *)
             | "theorem" Ident ":" Expr ":=" Expr     (* opaque proof *)
             | "axiom"   Ident ":" Expr               (* assumption *)

Dim        ::= "0" | "1" | Ident

(* F2+ cofibrations *)
Cof        ::= Dim "=" Dim
             | Cof "\\/" Cof
             | Cof "/\\" Cof
             | "forall" Ident "." Cof
             | "(" Cof ")"

Expr       ::= "Empty" | "Unit" | "Bool" | "Nat"
             | "Sum" Atom Atom
             | "Pi" "(" Ident ":" Expr ")" "->" Expr
             | "Sigma" "(" Ident ":" Expr ")" "*" Expr
             | "PathP" "(" Ident "." Expr ")" Atom Atom
             | "U" NatLit | "El" Atom | "lift" Atom                (* F3 *)
             | "Glue" "[" Cof "->" "(" Expr "," Expr ")" "]" Atom  (* F3 *)
             | "S1" | "List" Atom                                  (* F4 *)
             | "fun" "(" Ident ":" Expr ")" "=>" Expr
             | "<" Ident ">" Expr                                  (* plam *)
             | "(" Expr "," Expr ")"                               (* pair *)
             | Expr "@" Dim                                        (* papp *)
             | Expr Atom                                           (* app *)
             | "fst" Atom | "snd" Atom
             | "tt" | "true" | "false" | "zero" | "succ" Atom
             | "inl" Atom | "inr" Atom
             | "boolRec" "(" Ident "." Expr ")" Atom Atom Atom
             | "natRec"  "(" Ident "." Expr ")" Atom "(" Ident Ident "." Expr ")" Atom
             | "sumRec"  "(" Ident "." Expr ")" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom
             | "emptyRec" "(" Ident "." Expr ")" Atom
             | "com" "(" Ident "." Expr ")" Dim Dim "[" Cof "->" Ident "." Expr "]" Atom   (* F2 *)
             | "split" "[" Cof "->" Expr "|" Cof "->" Expr "]"                             (* F2 *)
             | "abort"                                                                     (* F2 *)
             | "glue" "[" Cof "->" Expr "]" Atom | "unglue" ...                            (* F3 *)
             | Ident | ModName "." Ident | "(" Expr ":" Expr ")" | "(" Expr ")"
```

### Worked `V1` example (`F1`: `Nat` addition + path proof)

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

Every token in this file parses unambiguously, resolves in lexical term/dimension scopes, elaborates with zero hidden coercions, checks in `F1`, and lets `feijoa extract Examples.NatAdd.fj --entry Examples.NatAdd.add` lower `add` to an unbounded executable Lean function.

### `V1` pipeline steps

1. **Lex and parse (total Lean function):** Preserve byte offsets and `(line, col)` spans on every AST node. Reject trailing garbage, duplicate module declarations, or syntax errors with exact locations.
2. **Import graph resolution:** Build the acyclic import graph from the root file; detect import cycles and missing modules deterministically.
3. **Name & scope resolution:** Resolve ordinary variables against `Γ`, dimension variables against `Ψ`, and qualified/unqualified globals against `S`. Reject shadowed-import ambiguities explicitly unless qualified (`Mod.name`).
4. **Elaborate to core:** Convert resolved surface AST into explicit `Feijoa.Syntax` terms and submit each declaration in order to `Feijoa.Kernel.checkDecl`. Record the mapping `(sourceDecl, coreDecl)` for the file-checking theorem.

## Structured diagnostics (for humans and coding agents)

Both human and agent sessions depend on actionable errors. Every failure returns a typed `Diagnostic` (rendered as readable text by default, or machine-readable JSON with `--json`):

```json
{
  "severity": "error",
  "stage": "kernel",
  "code": "PATH_BOUNDARY_MISMATCH",
  "file": "Examples/Neg.fj",
  "span": { "startLine": 7, "startCol": 3, "endLine": 7, "endCol": 22 },
  "declaration": "Examples.Neg.neg_path",
  "judgment": "tm_eq",
  "message": "Right path boundary (i = 1) does not match declared endpoint",
  "expected": "neg b",
  "actual": "b",
  "context": {
    "dimensions": [],
    "faces": [],
    "terms": ["b : Bool"]
  }
}
```

Key diagnostic requirements:
- **Same unfolding policy on both sides:** When printing `expected` vs. `actual` terms, pretty-print both after the same normalization step and restore the author's binder names.
- **Overlap errors in `F2+`:** For an incompatible partial system or `com` tube, report **both** conflicting clauses and their restrictions on the overlapping face.
- **Fuel exhaustion (`OUT_OF_FUEL`):** Report the stage (entailment, conversion, checking), declaration name, and current fuel budget, and exit with status `3` rather than `1`.
- **Assumption audit output:** On success, `feijoa check` can print each theorem's transitive assumption list (empty for closed theorems), matching Quince's and Loquat's assumption transparency.

## Stage `V2`: Ergonomic elaboration and proof development

Once `F1`–`F3` check and extract cleanly in `V1`, `V2` adds ergonomic authoring features without enlarging the trusted kernel:

1. **Scoped metavariables and Miller pattern unification:** Every metavariable `?m` carries the exact `(Ψ, Φ, Γ)` context and source span where it was created. Solutions must typecheck in that original context so a solution discovered under an extra binder or stronger face cannot escape its scope. Non-pattern constraints are postponed or reported with a clear ambiguity error—never guessed silently.
2. **Implicit arguments and level/lift insertion:** `{x : A}` binders, inferred motives where unambiguous, and automatic insertion of `El` and `lift` over Tarski universes.
3. **Surface pattern matching and structural recursion:** Compile `match` and structurally recursive definitions to `boolRec`/`natRec`/`sumRec`/`listRec`/`S1Rec` eliminators during elaboration. Keeping guardedness checkers for general `fix` out of the kernel avoids a historically common source of prover soundness bugs.
4. **Batch proof tactics and transport rewriting:**
   - Core tactics: `intro`, `exact`, `refine`, `apply`, `cases`, `induction`, `rfl`, `simp` (recording every propositional rewrite), and typed holes `?h` (accepted only in interactive/goal-inspection mode, **never** by `feijoa check`).
   - **HoTT-respecting `rewrite`:** Given a path `p : PathP (_. A) a b` and a goal in a family `C`, infer or request `C` and build an explicit `transport` term (`coe`)—never silently assume UIP/K.
5. **Certifying elaboration contract:** Any `V2` heuristic elaborator must output explicit core terms plus evidence showing the elaborated *statement* matches the author's surface type annotation (preventing a buggy elaborator from silently changing the theorem statement before calling the kernel).

## Stage `V3`: Module artifacts, caching, and interactive editing

- **Module artifacts:** Store resolved core types/bodies, transparency flags, assumption lists, dependency hashes, and source maps in a versioned binary/JSON artifact.
- **Cache safety:** A disk cache may supply candidate declarations to skip re-elaboration, **never** to skip trust: on a verified check, cached entries are validated against source hashes, dependency versions, and kernel rules (ADR-03 / [correctness.md](correctness.md)).
- **Interactive editing (LSP):** Operate on immutable document snapshots: an incomplete edit exposes goals at holes while preserving the last complete build artifact for downstream modules.
- **Libraries and abstraction:** Start with plain parameterized modules and `Σ`/record interfaces (operations + laws). Defer typeclass instance search until the standard library demonstrates concrete need, keeping instance search strictly untrusted behind the kernel.

## Acceptance checks

| Capability | Stage | Observable check |
| --- | --- | --- |
| Unambiguous `V1` checking | `V1` | Multi-module `.fj` files check; mutating a body or boundary fails with the exact source span |
| Last-declaration integrity | `V1` | A file whose final declaration is ill-typed always fails with exit code `1` |
| Scope-safe metavariables | `V2` | A metavariable solution capturing a newer binder or stronger face is rejected with its creation context displayed |
| Hole rejection in batch mode | `V2` | `feijoa check` rejects any file containing an unresolved hole `?h` |
| Reproducible & tamper-proof caching | `V3` | Modifying a cached artifact body or changing a transparent dependency invalidates and detects mismatch on recheck |
