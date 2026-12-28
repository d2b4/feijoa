import Feijoa.Frontend.ObjectFile.Checked
import Feijoa.Frontend.ObjectFile.ImportOrder
import Feijoa.Frontend.Resolve.Link.FastView
import Feijoa.Frontend.Resolve.Link.SeparateMatcher

/-!
# Checking one module over the checked interfaces of its imports

`checkOver` runs the matcher and the kernel on every declaration of one module, proofs included. It
takes the declarations of the module's imports as their checked interfaces give them, and does not
check them. So its answer means something only together with the checks of the imports, and only if
those wrote the interfaces that this one read. `ModuleChecked` says what one such check establishes,
in the terms in which `SeparateChecks.sound` and `SeparateMatches.joins` put the checks together.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Syntax
open Feijoa.Frontend.Surface

inductive CheckOverErr where
  /-- The files are not those of the modules that this one reaches, or they do not fit together. -/
  | misfit
  | matcher (err : SurfaceValErr)
  | kernel (err : FrontErr)

/-- Check the module with source `m` and core `c` over the checked interfaces `used`, each of which
    comes before those that it refers to, and give the module's own. -/
def checkOver (fuel : Nat) (m : SurfaceModule) (c : CoreModule) (used : List CheckedFile) :
    Except CheckOverErr CheckedFile :=
  let known := used.map (·.matcher)
  if coversImports (m.imports.map Prod.snd) known then
    match fastViewOf (used.reverse.map (·.checked)) with
    | none => .error .misfit
    | some view => do
        let entries := entriesOf known
        -- The matcher gets the same bound as in a full check (`checkSurfaceValidatedModules`).
        let env ← (checkSurfaceModMatches (fuel + 512) entries m c).mapError .matcher
        let state ← (checkModDecls fuel c.name (c.imports.map Prod.snd) view c.decls).mapError .kernel
        let own := matchInterfaceOf m entries.length env
        .ok { checked := interfaceOf c.name view.sig.len state
              imports := own.imports, entries := own.entries }
  else .error .misfit

/-- What the check of one module establishes: the matcher and the kernel accepted all of `m` with
    core `c` over `used`, and `f` is the checked interface that this check writes. -/
structure ModuleChecked (fuel : Nat) (m : SurfaceModule) (c : CoreModule) (used : List CheckedFile)
    (f : CheckedFile) : Prop where
  name : c.name = m.name
  imports : c.imports = m.imports
  covers : coversImports (m.imports.map Prod.snd) (used.map (·.matcher)) = true
  matcher : ∃ env,
    checkSurfaceModMatches (fuel + 512) (entriesOf (used.map (·.matcher))) m c = .ok env ∧
    f.matcher = matchInterfaceOf m (entriesOf (used.map (·.matcher))).length env
  kernel : ∃ view state,
    viewOf (used.reverse.map (·.checked)) = some view ∧
    checkModDecls fuel c.name (c.imports.map Prod.snd) view c.decls = .ok state ∧
    f.checked = interfaceOf c.name view.sig.len state

theorem checkOver_sound {fuel : Nat} {m : SurfaceModule} {c : CoreModule} {used : List CheckedFile}
    {f : CheckedFile} (h : checkOver fuel m c used = .ok f) : ModuleChecked fuel m c used f := by
  unfold checkOver at h
  simp only at h
  split at h
  case isFalse => cases h
  rename_i hcov
  split at h
  · cases h
  rename_i view hview
  rw [fastViewOf_eq] at hview
  obtain ⟨env, henv, h⟩ := except_bind_ok h
  obtain ⟨state, hstate, h⟩ := except_bind_ok h
  cases h
  have henv' := except_mapError_ok henv
  have hstate' := except_mapError_ok hstate
  obtain ⟨hn, hi, _⟩ := checkSurfaceModMatches_sound henv'
  exact ⟨hn.symm, hi.symm, hcov, ⟨env, henv', by simp [CheckedFile.matcher, matchInterfaceOf, interfaceOf, hn]⟩,
    view, state, hview, hstate', rfl⟩

end Feijoa.Frontend.ObjectFile
