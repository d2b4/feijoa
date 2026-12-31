import Feijoa.LSP.Protocol.Defs

/-!
# `feijoa/goals` Responses (`Feijoa.LSP.Goals`)

The JSON the `feijoa/goals` request returns: every open goal of the document, in the shape
`feijoa check --goals --json` prints. The request takes no position (ADR-26).
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

/-- Serialize `DisplayGoal` into a `JsonVal` object matching `feijoa check --goals --json`. -/
def displayGoalToJson (g : DisplayGoal) : JsonVal :=
  let mStr := modNameToString g.mod
  let dStr := s!"{mStr}.{nameToString g.decl}"
  let holeField := match g.holeName with | some h => JsonVal.str (nameToString h) | none => .null
  .obj [
    ("module", .str mStr),
    ("declaration", .str dStr),
    ("span", .obj [("line", .int g.span.line), ("col", .int g.span.col)]),
    ("hole", holeField),
    ("dims", .arr (g.dims.map fun d => .str (nameToString d))),
    ("faces", .arr (g.faces.map fun f => .str (ppSCof f))),
    ("locals", .arr (g.locals.map fun (x, ty) =>
      .obj [("name", .str (nameToString x)), ("type", .str (prettyForReader ty))])),
    ("target", .str (prettyForReader g.target))
  ]

/-- The `feijoa/goals` result: status `goals` when the document has an open goal, and every
    open goal of the document. -/
def computeFeijoaGoals (goals : List DisplayGoal) : JsonVal :=
  let status := if goals.isEmpty then "ok" else "goals"
  .obj [
    ("status", .str status),
    ("goals", .arr (goals.map displayGoalToJson))
  ]

end Feijoa.LSP
