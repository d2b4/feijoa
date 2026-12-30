import FeijoaTests.CoreText

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend
open Feijoa.CoreText

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

private def natAddSrc : List Char :=
  String.toList
    "module Examples.NatAdd\n\
     -- Worked core example from docs/design/language.md\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     theorem add_zero_left :\n\
       Pi (n : Nat) -> PathP (_. Nat) (add zero n) n :=\n\
       fun (n : Nat) => <i> n\n"

private def natAddFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatAdd"] then some natAddSrc else none

-- Examples.NatAdd checks cleanly, covers both decls, and has zero assumptions.
#guard
    (match checkCoreCharModules natAddFiles (modName ["Examples", "NatAdd"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 2, [[], []])

private def funextSrc : List Char :=
  String.toList
    "module Examples.Funext\n\
     theorem funext :\n\
       Pi (f : Pi (x : Nat) -> Nat) ->\n\
       Pi (g : Pi (x : Nat) -> Nat) ->\n\
       Pi (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) ->\n\
       PathP (_. Pi (x : Nat) -> Nat) f g :=\n\
       fun (f : Pi (x : Nat) -> Nat) =>\n\
       fun (g : Pi (x : Nat) -> Nat) =>\n\
       fun (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) =>\n\
         <i> fun (x : Nat) => (h x) @ i\n"

private def funextFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Funext"] then some funextSrc else none

#guard
    (match checkCoreCharModules funextFiles (modName ["Examples", "Funext"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 1, [[]])

-- Transitive assumption ledger tracks axioms across def and theorem declarations.
private def axiomLedgerSrc : List Char :=
  String.toList
    "module Examples.Assumps\n\
     axiom magic : Nat\n\
     def useMagic : Nat := magic\n\
     theorem thmMagic : PathP (_. Nat) useMagic magic := <i> magic\n\
     def clean : Nat := zero\n"

private def axiomLedgerFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Assumps"] then some axiomLedgerSrc else none

#guard
    (match checkCoreCharModules axiomLedgerFiles (modName ["Examples", "Assumps"]) 64 with
     | .ok r => r.decls.map (fun d => d.assumptions)
     | .error _ => []) = [[0], [0], [0], []]

-- Qualified name disambiguates two imported modules exporting the same symbol name.
private def ambigASrc : List Char := String.toList "module A\ndef foo : Nat := zero\n"
private def ambigBSrc : List Char := String.toList "module B\ndef foo : Nat := succ zero\n"
private def qualOkSrc : List Char :=
  String.toList "module C\nimport A\nimport B\ndef ok : Nat := A.foo\n"

private def qualOkFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["A"] then some ambigASrc
  else if m = modName ["B"] then some ambigBSrc
  else if m = modName ["C"] then some qualOkSrc
  else none

#guard
    (match checkCoreCharModules qualOkFiles (modName ["C"]) 64 with
     | .ok r => r.decls.length
     | .error _ => 0) = 3

private def natDef (x : String) (body : Surface.ETm) : CoreDecl :=
  { span := ⟨2, 1⟩, kind := .defDecl, name := x.toList, ty := .leaf .nat, body := some body }

-- Kernel-checked witness (#54): `checkCoreModules` accepts the same three-module import graph.
example :
    (match checkCoreModules
        [{ name := modName ["A"], imports := [], decls := [natDef "foo" (.leaf .zero)] },
         { name := modName ["B"], imports := [], decls := [natDef "foo" (.unOp .succ (.leaf .zero))] },
         { name := modName ["C"], imports := [(⟨1, 1⟩, modName ["A"]), (⟨1, 1⟩, modName ["B"])],
           decls := [natDef "ok" (.leaf (.gvar (some (modName ["A"])) "foo".toList []))] }] 64 with
     | .ok r => r.decls.length
     | .error _ => 0) = 3 := by
  decide

end Feijoa.Frontend.Tests
