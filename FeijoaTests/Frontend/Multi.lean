import FeijoaTests.CoreText

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend
open Feijoa.CoreText

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

private def natBaseSrc : List Char :=
  String.toList
    "module Examples.NatBase\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     def one : Nat := succ zero\n\
     def double : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => add n n\n"

private def natClientSrc : List Char :=
  String.toList
    "module Examples.NatClient\n\
     import Examples.NatBase\n\
     def two : Nat := Examples.NatBase.double one\n\
     def pairDemo : Sigma (x : Nat) * Bool := (add one one, true)\n\
     def sumDemo : Pi (s : Sum Nat Bool) -> Nat :=\n\
       fun (s : Sum Nat Bool) =>\n\
         sumRec (_. Nat) (a. a) (b. boolRec (_. Nat) b one zero) s\n\
     def exfalso : Pi (e : Empty) -> Unit :=\n\
       fun (e : Empty) => emptyRec (_. Unit) e\n\
     theorem two_eq : PathP (_. Nat) two (succ (succ zero)) :=\n\
       <i> succ (succ zero)\n"

private def multiFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatBase"] then some natBaseSrc
  else if m = modName ["Examples", "NatClient"] then some natClientSrc
  else none

-- Multi-file import resolution: NatBase loaded strictly before NatClient, 8 total decls.
set_option maxHeartbeats 800000 in
#guard
    (match checkCoreCharModules multiFiles (modName ["Examples", "NatClient"]) 64 with
     | .ok r => (r.modules.map (·.name), r.decls.length)
     | .error _ => ([], 0)) =
      ([modName ["Examples", "NatBase"], modName ["Examples", "NatClient"]], 8)

/-! ## Symbols by name

`elabDecl_namedSyms` would also hold if `namedSyms` kept every entry, so this checks that it keeps those of
the names in the declaration, each once and in the order of the table. -/

#guard
  let entry (m x : String) : SymEntry := ⟨[m.toList], x.toList, 0, .defDecl⟩
  let use (x : String) : Surface.ETm := .leaf (.gvar none x.toList)
  let syms := (List.range 1000).map (fun i => entry "Other" s!"x{i}") ++
    [entry "Own" "x7", entry "Own" "y", entry "Imported" "y"]
  let sd : CoreDecl := ⟨⟨1, 1⟩, .defDecl, "d".toList, [], use "y", some (.binOp .app (use "x7") (use "y"))⟩
  namedSyms (⟨_, rfl⟩ : Tables syms []) sd =
    [entry "Other" "x7", entry "Own" "x7", entry "Own" "y", entry "Imported" "y"]

end Feijoa.Frontend.Tests
