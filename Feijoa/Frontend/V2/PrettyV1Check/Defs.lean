import Feijoa.Frontend.Parser
import Feijoa.Frontend.V2.PrettyV1

/-!
# Checked `V1` Emission — Executable Definitions (`Feijoa.Frontend.V2.PrettyV1Check.Defs`)

Executable `eraseModSpans`, `prettySModuleCheckedChars`, and `prettySModuleChecked` (`#150`).
When `PrettyWf m = true` (every module produced by honest elaboration), `prettySModuleCheckedChars`
returns `prettySModuleChars m` directly in linear time without re-lexing or re-parsing; its
round-trip guarantee comes statically from `parseChars_prettySModuleChars` (`PrettyV1Sound.lean`).
When `PrettyWf m = false` (synthetic malformed ASTs), it falls back to `parseChars` to preserve
exact diagnostic distinction between parse failure and AST mismatch.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- `m` with every source position set to the origin. Positions are the only part of a module
    that depends on the text it was parsed from; `SExpr` carries none. -/
def eraseModSpans (m : SModule) : SModule :=
  { m with
    imports := m.imports.map fun p => (⟨0, 0⟩, p.2)
    decls := m.decls.map fun d => { d with span := ⟨0, 0⟩ } }

/-- Structured failure kind for `prettySModuleCheckedChars` (avoids `String` in constructive core). -/
inductive PrettyCheckErr where
  | parseFailed (mod : ModName)
  | modMismatch (mod : ModName)
  deriving DecidableEq, Repr

/-- Print `m` as `V1` `List Char` and return it only when `parseChars` reads it back as `m`
    up to source positions (`PrettyWf m = true` fast path proved by `parseChars_prettySModuleChars`). -/
def prettySModuleCheckedChars (m : SModule) : Except PrettyCheckErr (List Char) :=
  let cs := prettySModuleChars m
  if PrettyWf m then .ok cs
  else
    match parseChars cs with
    | .ok m' =>
        if eraseModSpans m' = eraseModSpans m then .ok cs
        else .error (.modMismatch m.name)
    | .error _ => .error (.parseFailed m.name)

/-- Print `m` as `V1` `String` and return the text only when `parseChars` reads it back as `m`
    up to source positions. -/
def prettySModuleChecked (m : SModule) : Except String String :=
  match prettySModuleCheckedChars m with
  | .ok cs => .ok (String.ofList cs)
  | .error (.modMismatch mod) =>
      .error s!"the printed V1 of module '{ppModName mod}' parses to a different module"
  | .error (.parseFailed mod) =>
      .error s!"the printed V1 of module '{ppModName mod}' does not parse"

end Feijoa.Frontend.V2
