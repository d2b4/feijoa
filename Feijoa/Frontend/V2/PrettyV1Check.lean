import Feijoa.Frontend.Parser
import Feijoa.Frontend.V2.PrettyV1

/-!
# Checked `V1` Emission (`Feijoa.Frontend.V2.PrettyV1Check`)

`prettySModule` is not proved to round-trip through the `V1` parser (issue #150). Every place
that writes printed `V1` for later reading (the cache's `v1Source`, `--emit-v1`,
`--emit-v1-dir`) goes through `prettySModuleChecked`, which re-parses the text and returns it
only when it parses back to the same module, up to source positions. The guarantee is then a
theorem about what was written (`prettySModuleChecked_roundTrip`), at the cost of one parse per
emitted module.
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- `m` with every source position set to the origin. Positions are the only part of a module
    that depends on the text it was parsed from; `SExpr` carries none. -/
def eraseModSpans (m : SModule) : SModule :=
  { m with
    imports := m.imports.map fun p => (⟨0, 0⟩, p.2)
    decls := m.decls.map fun d => { d with span := ⟨0, 0⟩ } }

/-- Print `m` as `V1` source and return the text only when `parseChars` reads it back as `m`,
    up to source positions. -/
def prettySModuleChecked (m : SModule) : Except String String :=
  let s := prettySModule m
  match parseChars s.toList with
  | .ok m' =>
      if eraseModSpans m' = eraseModSpans m then .ok s
      else .error s!"the printed V1 of module '{ppModName m.name}' parses to a different module"
  | .error _ => .error s!"the printed V1 of module '{ppModName m.name}' does not parse"

/-- What `prettySModuleChecked` returns parses back to the module it printed, up to source
    positions. -/
theorem prettySModuleChecked_roundTrip {m : SModule} {s : String}
    (h : prettySModuleChecked m = .ok s) :
    ∃ m', parseChars s.toList = .ok m' ∧ eraseModSpans m' = eraseModSpans m := by
  unfold prettySModuleChecked at h
  dsimp only at h
  cases hp : parseChars (prettySModule m).toList with
  | error e => rw [hp] at h; cases h
  | ok m' =>
      rw [hp] at h
      by_cases hEq : eraseModSpans m' = eraseModSpans m
      · simp only [hEq, ↓reduceIte, Except.ok.injEq] at h
        subst h
        exact ⟨m', hp, hEq⟩
      · simp only [hEq, ↓reduceIte] at h
        cases h

end Feijoa.Frontend.V2
