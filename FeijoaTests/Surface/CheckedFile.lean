import FeijoaTests.Surface.Base
import Feijoa.CLI.ObjectFiles
import Feijoa.Frontend.ObjectFile.Checked
import Feijoa.Frontend.Resolve.Link.Separate
import Feijoa.Frontend.Resolve.Link.SeparateMatcher

/-! # Checked Interfaces and Check Records

What is written reads back, whatever term it holds, and a file that does not describe a term is
refused. Modules that are each checked over the files of their imports pass. -/

namespace Feijoa.Surface.Tests.CheckedFile

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile
open Feijoa.CLI

/-! ## Every constructor can be stored

`encodeChecked` reads back what it wrote and compares, so `isSome` is the whole test. Fields of one
type differ from each other, so that two that were swapped would show. -/

private def nm (i : Nat) : Name := ['x', Char.ofNat (0x3b1 + i)]
private def ty {d n : Nat} (i : Nat) : Ty d n := .el (.natLit i)
private def tm {d n : Nat} (i : Nat) : Tm d n := .natLit i
private def φ1 {d : Nat} : Cof (d + 1) := .ceq (.var 0) .one
private def φ2 {d : Nat} : Cof (d + 1) := .ceq .zero (.var 0)

/-- Types in scope of two dimensions and two variables. -/
private def everyTy : List (Ty 2 2) := [
  .empty, .unit, .bool, .nat, .s1, .u (.lvar 3), .list (ty 1), .susp (ty 1), .trunc (ty 1),
  .sum (ty 1) (ty 2), .pi (ty 1) (ty 2), .sigma (ty 1) (ty 2), .pathP (ty 1) (tm 2) (tm 3),
  .el (tm 1), .glue φ1 (ty 1) (tm 2) (ty 3), .id (ty 1) (tm 2) (tm 3), .quot (ty 1) (ty 2),
  .pushout (ty 1) (ty 2) (ty 3) (tm 4) (tm 5)]

private def everyTm : List (Tm 2 2) := [
  .var 0, .var 1, .const 201 [.zero, .succ (.lmax (.lvar 1) (.lvar 2))], .const 0,
  .tt, .true, .false, .zero, .abort, .nil, .base, .north, .south, .natLit 1000000,
  .cEmpty (.lvar 1), .cUnit (.lvar 1), .cBool (.lvar 1), .cNat (.lvar 1), .cS1 (.lvar 1),
  .cU (.lvar 1) (.lvar 2), .succ (tm 1), .inl (tm 1), .inr (tm 1), .fst (tm 1), .snd (tm 1),
  .lift (tm 1), .cList (tm 1), .cSusp (tm 1), .inTrunc (tm 1), .cTrunc (tm 1), .quotIn (tm 1),
  .inlP (tm 1), .inrP (tm 1), .app (tm 1) (tm 2), .pair (tm 1) (tm 2), .cSum (tm 1) (tm 2),
  .cons (tm 1) (tm 2), .cPi (tm 1) (tm 2), .cSigma (tm 1) (tm 2), .papp (tm 1) (.var 1),
  .merid (tm 1) (.var 1), .quotEq (tm 1) (tm 2) (tm 3) (.var 0),
  .glueP (tm 1) (tm 2) (tm 3) (.var 0), .coeHit (.susp (ty 1)) (.var 0) (.var 1) (tm 2),
  .emptyRec (ty 1) (tm 2), .boolRec (ty 1) (tm 2) (tm 3) (tm 4),
  .natRec (ty 1) (tm 2) (tm 3) (tm 4), .sumRec (ty 1) (tm 2) (tm 3) (tm 4), .lam (ty 1) (tm 2),
  .plam (tm 1), .split φ1 (tm 1) φ2 (tm 2),
  .com (ty 1) (.var 0) (.var 1) φ1 (tm 2) (tm 3), .fhcom (ty 1) (.var 0) (.var 1) φ1 (tm 2) (tm 3),
  .ann (tm 1) (ty 2), .cPathP (tm 1) (tm 2) (tm 3), .cGlue φ1 (tm 1) (tm 2) (tm 3),
  .glueTm φ1 (ty 1) (tm 2) (ty 3) (tm 4) (tm 5), .unglue φ1 (tm 1) (ty 2) (tm 3),
  .listRec (ty 1) (tm 2) (tm 3) (tm 4), .loop (.var 1), .s1Rec (ty 1) (tm 2) (tm 3) (tm 4),
  .suspRec (ty 1) (tm 2) (tm 3) (tm 4) (tm 5), .squash (tm 1) (tm 2) (.var 1),
  .truncRec (ty 1) (tm 2) (tm 3) (tm 4), .idIn φ1 (tm 1),
  .idRec (ty 1) (tm 2) (ty 3) (tm 4) (tm 5), .cId (tm 1) (tm 2) (tm 3),
  .quotTrunc (tm 1) (tm 2) (tm 3) (tm 4) (.var 0) (.var 1),
  .quotRec (ty 1) (tm 2) (tm 3) (tm 4) (tm 5), .cQuot (tm 1) (tm 2),
  .pushoutRec (ty 1) (tm 2) (tm 3) (tm 4) (tm 5), .cPushout (tm 1) (tm 2) (tm 3) (tm 4) (tm 5)]

/-- Bind both variables and both dimensions. -/
private def close (t : Tm 2 2) : Tm 0 0 := .lam .nat (.lam .bool (.plam (.plam t)))

private def fileWith (ty : Ty 0 0) (kind : DeclKind) : CheckedFile where
  checked := {
    name := [nm 0, nm 1], refs := [([nm 2], nm 3), ([nm 4], nm 5)]
    decls := [{ name := nm 6, kind := .theoremDecl, core := { ty, kind, levelParams := 7 }
                axioms := [0, 200] }] }
  imports := [[nm 2], [nm 3, nm 4]]
  entries := [{ mod := [nm 0, nm 1], name := nm 6, modes := [.explicit, .implicit, .inst]
                levelArity := 7, isInstance := true
                structMeta? := some { paramCount := 2, ownFields := [nm 7, nm 8], parents := [
                  { fieldName := nm 1, parentMod? := some [nm 2], parentName := nm 3 },
                  { fieldName := nm 4, parentName := nm 5 }] } },
              { mod := [nm 0, nm 1], name := nm 7, modes := [] }]

#guard everyTm.all fun t => (encodeChecked (fileWith .nat (.defDecl (close t)))).isSome
#guard everyTy.all fun A => (encodeChecked (fileWith .nat (.opaqueDecl (close (.ann (tm 1) A))))).isSome
#guard (encodeChecked (fileWith (.pi .nat (.u (.lvar 0))) .axiomDecl)).isSome
#guard ([.cor (.ceq .one .zero) (.ceq .zero .one), .cand (.ceq .one .zero) (.ceq .zero .one),
    .call (.ceq (.var 0) .one)] : List (Cof 2)).all fun φ =>
  (encodeChecked (fileWith .nat (.defDecl (close (.idIn φ (tm 1)))))).isSome
#guard [SDeclKind.defDecl, .opaqueDecl, .theoremDecl, .axiomDecl].all fun kind =>
  let f := fileWith .nat .axiomDecl
  (encodeChecked { f with checked := { f.checked with
    decls := f.checked.decls.map ({ · with kind }) } }).isSome

private def record : CheckRecord :=
  { name := [nm 0, nm 1], written := ⟨#[1, 200]⟩, read := [([nm 2], ⟨#[3]⟩), ([nm 3], .empty)] }
#guard (encodeRecord record).isSome

/-! ## What is refused -/

private def small : ByteArray := (encodeChecked (fileWith .nat (.defDecl .zero))).getD .empty

private def refusal {α : Type} : Except ReadErr α → Option ReadErr
  | .ok _ => none
  | .error e => some e

#guard small.size > 40 && refusal (decodeChecked small) == none
#guard (List.range small.size).all fun i =>
  (refusal (decodeChecked ⟨small.data.modify i (· ^^^ 1)⟩)).isSome
#guard (List.range small.size).all fun n => (refusal (decodeChecked (small.extract 0 n))).isSome
#guard refusal (decodeRecord small) == some (.wrongKind .record)
#guard refusal (decodeChecked ((encodeRecord record).getD .empty)) == some (.wrongKind .checked)

/-- What reading a file says whose body is one closed term, with the node that `put` writes. -/
private def closedTerm (put : Put Nat) : Option ReadErr :=
  match encode .checked (do emit (← put)) with
  | none => none
  | some b => refusal (decode .checked getCheckedNode (getKTm 0 0) b)

#guard closedTerm (putKTm (.lam .nat (.var 0) : Tm 0 0)) == none
-- A term from another scope, a type where a term belongs, and a variable that is not in scope.
#guard closedTerm (putKTm (.var 0 : Tm 0 1)) == some .damaged
#guard closedTerm (putKTm (.zero : Tm 1 0)) == some .damaged
#guard closedTerm (putKTy (.nat : Ty 0 0)) == some .damaged
#guard closedTerm (node 24 [0, 0, 0]) == some .damaged
-- A tag that no node has.
#guard closedTerm (node 61 [0, 0, 0, 0, 0, 0, 0]) == some .damaged
-- The last operator of each kind, and one more: a term without parts, a term with one, and a type
-- without parts, as the type of a function's variable. Node 2 is the universe level zero.
#guard closedTerm (do let l ← node 2 []; node 26 [0, 0, 15, l, l]) == none
#guard closedTerm (do let l ← node 2 []; node 26 [0, 0, 16, l, l]) == some .damaged
#guard closedTerm (do node 27 [0, 0, 12, ← putKTm (.zero : Tm 0 0)]) == none
#guard closedTerm (do node 27 [0, 0, 13, ← putKTm (.zero : Tm 0 0)]) == some .damaged

/-- A function whose variable has the type without parts number `op`. -/
private def lamOver (op : Nat) : Put Nat := do
  let A ← node 14 [0, 0, op, ← node 2 []]
  node 37 [0, 0, A, ← putKTm (.var 0 : Tm 0 1)]

#guard closedTerm (lamOver 5) == none
#guard closedTerm (lamOver 6) == some .damaged

-- A file that would not read back the same is not written.
#guard (readsBack (fun _ => .ok 1) 2 .empty).isNone
#guard (readsBack (fun _ => .ok 2) 2 .empty).isSome

/-! ## Checking modules over the files of their imports -/

/-- The files of the modules that `need` reaches, each before those that it imports. `files` has the
    last module first. -/
private def reached : List ModName → List CheckedFile → List CheckedFile
  | _, [] => []
  | need, f :: fs =>
      if need.contains f.checked.name then f :: reached (need ++ f.imports) fs else reached need fs

/-- Check the module with source `src` over the files of its imports, and give its own. The core is
    `core`, made by the elaborator. -/
private def checkAlone (files : List CheckedFile) (src : String) (core : CoreModule) :
    Option ByteArray := do
  let m ← (parseSurfaceChars src.toList).toOption
  let imports := m.imports.map Prod.snd
  let used := reached imports files
  guard (coversImports imports (used.map (·.matcher)))
  let view ← viewOf (used.reverse.map (·.checked))
  let state ← (checkModDecls 128 core.name (core.imports.map Prod.snd) view core.decls).toOption
  let known := entriesOf (used.map (·.matcher))
  let env ← (checkSurfaceModMatches 128 known m core).toOption
  let own := matchInterfaceOf m known.length env
  encodeChecked {
    checked := interfaceOf m.name view.sig.len state, imports := own.imports, entries := own.entries }

/-- The checked interface files of the modules `srcs`, each made from the files before it. The last
    comes first. -/
private def filesOf (srcs : List String) : Option (List ByteArray) := do
  let mut interfaces : List (Interface × ByteArray) := []
  let mut files : List ByteArray := []
  for src in srcs do
    let (i, c) ← (objectFiles 128 interfaces src.toList).toOption
    interfaces := (← (decodeInterface i).toOption, sha256 i) :: interfaces
    let core ← (decodeCore c).toOption
    let read ← files.mapM fun b => (decodeChecked b).toOption
    files := (← checkAlone read src core.module) :: files
  return files

private def base (proof : String) : String :=
  "module Base\n\
    structure Pointed (A : U 0) : U 0 where point : A end\n\
    def idf.{u} {A : U u} (x : A) : A := x\n\
    axiom ax : Nat\n\
    theorem two : Nat := " ++ proof ++ "\n"
private def middle : String :=
  "module Middle\nimport Base\ndef get {A : U 0} (p : Pointed A) : A := idf p.point\n"
private def client : String :=
  "module Client\nimport Middle\nimport Base\n\
    def k {A : U 0} (p : Pointed A) : A := get p\n\
    theorem rests : Nat := idf two\n"

private def made (proof : String) : List ByteArray :=
  (filesOf [base proof, "module Unrelated\ndef two : Bool := true\n", middle, client]).getD []

#guard (made "succ zero").length == 4
-- A file has the axioms behind each declaration, and no proof.
private def axiomsOf (files : List ByteArray) (x : String) : Option (List (ModName × Name)) := do
  let f ← (decodeChecked (← files.head?)).toOption
  let d ← f.checked.decls.find? (·.name == x.toList)
  d.axioms.mapM (f.checked.names[·]?)
#guard axiomsOf (made "succ zero") "rests" == some []
#guard axiomsOf (made "ax") "rests" == some [(pathToModName "Base", "ax".toList)]
-- Another proof leaves every file as it was, unless it rests on other axioms.
#guard made "succ zero" == made "succ (succ zero)"
#guard (made "succ zero").getLast? != (made "ax").getLast?
-- A proof that the kernel or the matcher refuses gives no file.
#guard (filesOf [base "true"]).isNone

end Feijoa.Surface.Tests.CheckedFile
