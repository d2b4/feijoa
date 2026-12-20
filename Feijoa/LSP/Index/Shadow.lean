import Feijoa.LSP.Index.Defs

/-!
# A local never resolves to a global (`Feijoa.LSP.Index.Shadow`, issue #415)

Hover and go-to-definition read the name under the cursor and look it up (`resolveNameAt`). A
one-segment name that the enclosing declaration binds may be a local, and the index has no binder
scopes to tell, so it gets no answer rather than the global of the same name. Qualified names and
the field of `(e).f` cannot be shadowed by a binder and are unaffected.
-/

namespace Feijoa.LSP

open Feijoa.Frontend
open Feijoa.Frontend.V2

/-- The rule as built (issue #415): a one-segment name, not a `?hole` and not the field of `(e).f`,
    that the declaration around `pos` may bind (`DeclEntry.mayBind`: in its `boundNames`, or a name
    `cases` or `induction` could generate there) resolves to no declaration. -/
theorem resolveNameAt_mayBind_none {src : String} {pos : LspPos} {localDecls : List DeclEntry}
    {workspaceDecls : List (ModName × List DeclEntry)} {impMods : List ModName}
    {impSpecs : List V2ImportSpec} {tok : String} {encl : DeclEntry}
    (hencl : enclosingDeclAt src pos localDecls = some encl) (hbind : encl.mayBind tok = true)
    (hseg : tok.contains '.' = false) (hhole : tok.startsWith "?" = false)
    (hfield : ∀ segs idx, nameSegmentAt src pos ≠ some (segs, idx, true)) :
    resolveNameAt src pos localDecls workspaceDecls impMods impSpecs tok = none := by
  have hb : boundAt src pos localDecls tok = true := by simp [boundAt, hencl, hbind]
  unfold resolveNameAt
  simp only [hseg, hhole, hb, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · rename_i segs idx h; exact absurd h (hfield segs idx)
  · rfl

/-- The declaration-wide rule of issue #415: a one-segment name in the `boundNames` of the
    declaration around `pos` gets no answer from hover or go-to-definition, unless it is the field
    of `(e).f`. -/
theorem resolveNameAt_boundNames_none {src : String} {pos : LspPos} {localDecls : List DeclEntry}
    {workspaceDecls : List (ModName × List DeclEntry)} {impMods : List ModName}
    {impSpecs : List V2ImportSpec} {tok : String} {encl : DeclEntry}
    (hencl : enclosingDeclAt src pos localDecls = some encl) (hbound : tok ∈ encl.boundNames)
    (hseg : tok.contains '.' = false) (hhole : tok.startsWith "?" = false)
    (hfield : ∀ segs idx, nameSegmentAt src pos ≠ some (segs, idx, true)) :
    resolveNameAt src pos localDecls workspaceDecls impMods impSpecs tok = none :=
  resolveNameAt_mayBind_none hencl (by simp [DeclEntry.mayBind, hbound]) hseg hhole hfield

end Feijoa.LSP
