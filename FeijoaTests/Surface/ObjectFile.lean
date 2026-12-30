import FeijoaTests.Surface.Base
import Feijoa.CLI.ObjectFiles

/-! # Object Files

What is written reads back, a damaged file is refused, and a module elaborated from its imports'
interface files has the core that a run from source gives it. `tests/boundaries.sh` tests the
commands. -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile
open Feijoa.CLI

/-! ## Every constructor can be stored

`encodeCore` and `encodeInterface` read back what they wrote and compare, so `isSome` is the whole
test. Fields of one type differ from each other, so that two that were swapped would show. -/

private def nm (i : Nat) : Name := ['x', Char.ofNat (0x3b1 + i)]
private def ex (i : Nat) : CoreExpr := .natLit i
private def tm (i : Nat) : ETm := .lvar i

private def everyExpr : List CoreExpr := [
  .empty, .unit, .bool, .nat, .sum (ex 1) (ex 2), .pi (nm 1) (ex 2) (ex 3),
  .sigma (nm 1) (ex 2) (ex 3), .pathP (nm 1) (ex 2) (ex 3) (ex 4),
  .var (nm 1) [.nat 2, .succ (.var (nm 2))],
  .qvar [nm 1, nm 0] (nm 2) [.nat 3, .succ (.var (nm 3))], .emptyRec (nm 1) (ex 2) (ex 3), .tt,
  .true, .false, .boolRec (nm 1) (ex 2) (ex 3) (ex 4) (ex 5), .zero, .succ (ex 1), .natLit 201,
  .natRec (nm 1) (ex 2) (ex 3) (nm 4) (nm 5) (ex 6) (ex 7), .inl (ex 1), .inr (ex 1),
  .sumRec (nm 1) (ex 2) (nm 3) (ex 4) (nm 5) (ex 6) (ex 7), .lam (nm 1) (ex 2) (ex 3),
  .app (ex 1) (ex 2), .pair (ex 1) (ex 2), .fst (ex 1), .snd (ex 1), .plam (nm 1) (ex 2),
  .papp (ex 1) (.var (nm 2)), .abort,
  .split (.eq (.var (nm 1)) .one) (ex 2) (.eq (.var (nm 3)) .one) (ex 4),
  .com (nm 1) (ex 2) (.var (nm 3)) (.var (nm 4)) (.eq (.var (nm 5)) .one) (nm 6) (ex 7) (ex 8),
  .fhcom (ex 1) (.var (nm 2)) (.var (nm 3)) (.eq (.var (nm 4)) .one) (nm 5) (ex 6) (ex 7),
  .coe (nm 1) (ex 2) (.var (nm 3)) (.var (nm 4)) (ex 5),
  .hcom (ex 1) (.var (nm 2)) (.var (nm 3)) (.eq (.var (nm 4)) .one) (nm 5) (ex 6) (ex 7),
  .ann (ex 1) (ex 2), .u (.var (nm 1)), .el (ex 1),
  .glue (.eq (.var (nm 1)) .one) (ex 2) (ex 3) (ex 4), .cEmpty (.var (nm 1)),
  .cUnit (.var (nm 1)), .cBool (.var (nm 1)), .cNat (.var (nm 1)),
  .cU (.var (nm 1)) (.var (nm 2)), .cSum (ex 1) (ex 2), .cPi (nm 1) (ex 2) (ex 3),
  .cSigma (nm 1) (ex 2) (ex 3), .cPathP (nm 1) (ex 2) (ex 3) (ex 4),
  .cGlue (.eq (.var (nm 1)) .one) (ex 2) (ex 3) (ex 4), .lift (ex 1),
  .glueTm (.eq (.var (nm 1)) .one) (ex 2) (ex 3) (ex 4) (ex 5) (ex 6),
  .unglue (.eq (.var (nm 1)) .one) (ex 2) (ex 3) (ex 4), .list (ex 1), .cList (ex 1), .nil,
  .cons (ex 1) (ex 2), .listRec (nm 1) (ex 2) (ex 3) (nm 4) (nm 5) (nm 6) (ex 7) (ex 8), .s1,
  .cS1 (.var (nm 1)), .base, .loop (.var (nm 1)),
  .s1Rec (nm 1) (ex 2) (ex 3) (nm 4) (ex 5) (ex 6), .susp (ex 1), .cSusp (ex 1), .north, .south,
  .merid (ex 1) (.var (nm 2)), .suspRec (nm 1) (ex 2) (ex 3) (ex 4) (nm 5) (nm 6) (ex 7) (ex 8),
  .coeSusp (nm 1) (ex 2) (.var (nm 3)) (.var (nm 4)) (ex 5), .trunc (ex 1), .cTrunc (ex 1),
  .inTrunc (ex 1), .squash (ex 1) (ex 2) (.var (nm 3)),
  .truncRec (nm 1) (ex 2) (nm 3) (ex 4) (ex 5) (ex 6),
  .coeTrunc (nm 1) (ex 2) (.var (nm 3)) (.var (nm 4)) (ex 5), .id (ex 1) (ex 2) (ex 3),
  .cId (ex 1) (ex 2) (ex 3), .idIn (.eq (.var (nm 1)) .one) (ex 2),
  .idRec (nm 1) (nm 2) (ex 3) (ex 4) (ex 5) (ex 6) (ex 7),
  .coeId (nm 1) (ex 2) (ex 3) (ex 4) (.var (nm 5)) (.var (nm 6)) (ex 7),
  .quot (ex 1) (nm 2) (nm 3) (ex 4), .cQuot (ex 1) (nm 2) (nm 3) (ex 4), .quotIn (ex 1),
  .quotEq (ex 1) (ex 2) (ex 3) (.var (nm 4)),
  .quotTrunc (ex 1) (ex 2) (ex 3) (ex 4) (.var (nm 5)) (.var (nm 6)),
  .quotRec (nm 1) (ex 2) (nm 3) (ex 4) (ex 5) (ex 6) (ex 7),
  .coeQuot (nm 1) (ex 2) (nm 3) (nm 4) (ex 5) (.var (nm 6)) (.var (nm 7)) (ex 8),
  .pushout (ex 1) (ex 2) (ex 3) (ex 4) (ex 5), .cPushout (ex 1) (ex 2) (ex 3) (ex 4) (ex 5),
  .inlP (ex 1), .inrP (ex 1), .glueP (ex 1) (ex 2) (ex 3) (.var (nm 4)),
  .pushoutRec (nm 1) (ex 2) (nm 3) (ex 4) (nm 5) (ex 6) (nm 7) (nm 8) (ex 9) (ex 10),
  .coePushout (nm 1) (ex 2) (ex 3) (ex 4) (ex 5) (ex 6) (.var (nm 7)) (.var (nm 8)) (ex 9)]

private def moduleOf (types : List CoreExpr) (body : Option CoreExpr := none) : CoreModule :=
  { name := [nm 0, nm 1], imports := [(⟨3, 400⟩, [nm 2])]
    decls := types.map fun ty =>
      { span := ⟨1, 2⟩, kind := .theoremDecl, name := nm 3, levelParams := [nm 4, nm 5]
        ty, body } }

private def fileOf (m : CoreModule) : CoreFile :=
  { module := m, source := ⟨#[1, 200]⟩, interface := ⟨#[3]⟩, imports := [([nm 2], ⟨#[4, 5]⟩), ([nm 3], .empty)], program := ⟨#[6]⟩, fuel := 700 }

#guard everyExpr.all fun e => (encodeCore (fileOf <| moduleOf [e] (some e))).isSome
#guard (encodeCore (fileOf <| moduleOf everyExpr)).isSome
#guard [SDeclKind.defDecl, .opaqueDecl, .theoremDecl, .axiomDecl].all fun kind =>
  let d : CoreDecl := { span := ⟨0, 0⟩, kind, name := nm 1, ty := .nat, body := none }
  (encodeCore (fileOf { moduleOf [] with decls := [d] })).isSome
#guard ([.eq .zero (.var (nm 1)), .or (.eq .one .zero) (.eq .zero .one),
    .and (.eq .one .zero) (.eq .zero .one), .all (nm 1) (.eq .one .zero)] : List SCof).all fun φ =>
  (encodeCore (fileOf <| moduleOf [.cGlue φ (ex 1) (ex 2) (ex 3)])).isSome
#guard ([.nat 1000000, .lmax (.var (nm 1)) (.succ (.nat 0))] : List SLvl).all fun l =>
  (encodeCore (fileOf <| moduleOf [.u l])).isSome

private def everyTm : List ETm := [
  .leaf .empty, .leaf .unit, .leaf .bool, .leaf .nat, .leaf .s1, .leaf (.u (.lparam (nm 1))),
  .leaf (.cEmpty (.lparam (nm 1))), .leaf (.cUnit (.lparam (nm 1))),
  .leaf (.cBool (.lparam (nm 1))), .leaf (.cNat (.lparam (nm 1))), .leaf (.cS1 (.lparam (nm 1))),
  .leaf (.cU (.lparam (nm 1)) (.lparam (nm 2))), .leaf .tt, .leaf .true, .leaf .false,
  .leaf .zero, .leaf .nil, .leaf .base, .leaf .north, .leaf .south, .leaf .abort,
  .leaf (.natLit 201), .leaf (.gvar (some [nm 1]) (nm 2) [.zero, .succ (.lparam (nm 3))]),
  .leaf (.gvar none (nm 1) []), .unOp .el (tm 1), .unOp .lift (tm 1), .unOp .list (tm 1),
  .unOp .cList (tm 1), .unOp .susp (tm 1), .unOp .cSusp (tm 1), .unOp .trunc (tm 1),
  .unOp .cTrunc (tm 1), .unOp .inTrunc (tm 1), .unOp .quotIn (tm 1), .unOp .inlP (tm 1),
  .unOp .inrP (tm 1), .unOp .succ (tm 1), .unOp .inl (tm 1), .unOp .inr (tm 1), .unOp .fst (tm 1),
  .unOp .snd (tm 1), .binOp .sum (tm 1) (tm 2), .binOp .cSum (tm 1) (tm 2),
  .binOp .cons (tm 1) (tm 2), .binOp .pair (tm 1) (tm 2), .binOp .app (tm 1) (tm 2),
  .binOp .ann (tm 1) (tm 2), .lvar 201, .loop (.var 1), .merid (tm 1) (.var 2),
  .squash (tm 1) (tm 2) (.var 3), .pi .implicit (nm 2) (tm 3) (tm 4), .sigma (nm 1) (tm 2) (tm 3),
  .pathP (nm 1) (tm 2) (tm 3) (tm 4), .cPi (nm 1) (tm 2) (tm 3), .cSigma (nm 1) (tm 2) (tm 3),
  .cPathP (nm 1) (tm 2) (tm 3) (tm 4), .id (tm 1) (tm 2) (tm 3), .cId (tm 1) (tm 2) (tm 3),
  .idIn (.eq (.var 1) .one) (tm 2), .quot (tm 1) (nm 2) (nm 3) (tm 4),
  .cQuot (tm 1) (nm 2) (nm 3) (tm 4), .quotEq (tm 1) (tm 2) (tm 3) (.var 4),
  .quotTrunc (tm 1) (tm 2) (tm 3) (tm 4) (.var 5) (.var 6),
  .pushout (tm 1) (tm 2) (tm 3) (tm 4) (tm 5), .cPushout (tm 1) (tm 2) (tm 3) (tm 4) (tm 5),
  .glueP (tm 1) (tm 2) (tm 3) (.var 4), .lam (nm 1) (tm 2) (tm 3), .plam (nm 1) (tm 2),
  .papp (tm 1) (.var 2), .split (.eq (.var 1) .one) (tm 2) (.eq (.var 3) .one) (tm 4),
  .glue (.eq (.var 1) .one) (tm 2) (tm 3) (tm 4), .cGlue (.eq (.var 1) .one) (tm 2) (tm 3) (tm 4),
  .glueTm (.eq (.var 1) .one) (tm 2) (tm 3) (tm 4) (tm 5) (tm 6),
  .unglue (.eq (.var 1) .one) (tm 2) (tm 3) (tm 4),
  .com (nm 1) (tm 2) (.var 3) (.var 4) (.eq (.var 5) .one) (nm 6) (tm 7) (tm 8),
  .fhcom (tm 1) (.var 2) (.var 3) (.eq (.var 4) .one) (nm 5) (tm 6) (tm 7),
  .coe (nm 1) (tm 2) (.var 3) (.var 4) (tm 5), .coeSusp (nm 1) (tm 2) (.var 3) (.var 4) (tm 5),
  .coeTrunc (nm 1) (tm 2) (.var 3) (.var 4) (tm 5),
  .coeId (nm 1) (tm 2) (tm 3) (tm 4) (.var 5) (.var 6) (tm 7),
  .coeQuot (nm 1) (tm 2) (nm 3) (nm 4) (tm 5) (.var 6) (.var 7) (tm 8),
  .coePushout (nm 1) (tm 2) (tm 3) (tm 4) (tm 5) (tm 6) (.var 7) (.var 8) (tm 9),
  .hcom (tm 1) (.var 2) (.var 3) (.eq (.var 4) .one) (nm 5) (tm 6) (tm 7),
  .emptyRec (nm 1) (tm 2) (tm 3), .boolRec (nm 1) (tm 2) (tm 3) (tm 4) (tm 5),
  .natRec (nm 1) (tm 2) (tm 3) (nm 4) (nm 5) (tm 6) (tm 7),
  .sumRec (nm 1) (tm 2) (nm 3) (tm 4) (nm 5) (tm 6) (tm 7),
  .listRec (nm 1) (tm 2) (tm 3) (nm 4) (nm 5) (nm 6) (tm 7) (tm 8),
  .s1Rec (nm 1) (tm 2) (tm 3) (nm 4) (tm 5) (tm 6),
  .suspRec (nm 1) (tm 2) (tm 3) (tm 4) (nm 5) (nm 6) (tm 7) (tm 8),
  .truncRec (nm 1) (tm 2) (nm 3) (tm 4) (tm 5) (tm 6),
  .idRec (nm 1) (nm 2) (tm 3) (tm 4) (tm 5) (tm 6) (tm 7),
  .quotRec (nm 1) (tm 2) (nm 3) (tm 4) (tm 5) (tm 6) (tm 7),
  .pushoutRec (nm 1) (tm 2) (nm 3) (tm 4) (nm 5) (tm 6) (nm 7) (nm 8) (tm 9) (tm 10)]

private def interfaceOf (types : List ETm) : Interface :=
  { name := [nm 0, nm 1], imports := [[nm 2], [nm 3, nm 4]]
    globals := types.map fun ty =>
      { mod := [nm 0, nm 1], name := nm 5, levelParams := [nm 6], ty
        modes := [.explicit, .implicit, .inst], body? := some ty, isInstance := true
        structMeta? := some { paramCount := 2, ownFields := [nm 7, nm 8], parents := [
          { fieldName := nm 1, parentMod? := some [nm 2], parentName := nm 3 },
          { fieldName := nm 4, parentName := nm 5 }] } } }

#guard everyTm.all fun t => (encodeInterface (interfaceOf [t])).isSome
#guard (encodeInterface (interfaceOf everyTm)).isSome
#guard ([.or (.eq .one .zero) (.eq .zero .one), .and (.eq .one .zero) (.eq .zero .one),
    .all (.eq .one .zero)] : List ECof).all fun φ =>
  (encodeInterface (interfaceOf [.idIn φ (tm 1)])).isSome
#guard (encodeInterface (interfaceOf [.leaf (.u (.lmax (.succ .zero) .zero))])).isSome

-- A term with an unsolved hole cannot be stored.
#guard (encodeInterface (interfaceOf [.lam (nm 1) (tm 1) (.emeta 0 [] [])])).isNone
#guard (encodeInterface (interfaceOf [.leaf (.u (.lmeta 0))])).isNone

/-! ## A damaged file is refused -/

private def small : ByteArray := (encodeCore (fileOf <| moduleOf [.pi (nm 1) .nat .nat])).getD .empty

private def refusal (b : ByteArray) : Option ReadErr :=
  match decodeCore b with
  | .ok _ => none
  | .error e => some e

private def change (b : ByteArray) (i : Nat) (f : UInt8 → UInt8) : ByteArray :=
  ⟨b.data.modify i f⟩

#guard small.size > 40 && refusal small == none
-- Any one byte, changed in one bit or in all of them.
#guard (List.range small.size).all fun i =>
  (refusal (change small i (· ^^^ 1))).isSome && (refusal (change small i (~~~ ·))).isSome
-- Cut short anywhere, or with something after its end.
#guard (List.range small.size).all fun n => (refusal (small.extract 0 n)).isSome
#guard refusal (small.push 0) == some .damaged
#guard refusal (change small 0 (· + 1)) == some .notObjectFile
#guard refusal (change small 4 (· + 1)) == some (.otherVersion (formatVersion + 1))
#guard refusal ((encodeInterface (interfaceOf [])).getD .empty) == some (.wrongKind .core)
-- The checksum is CRC-32, by its standard check value.
#guard crc32 "123456789".toUTF8 == 0xCBF43926

/-! ## Elaborating against interfaces -/

private abbrev Sources := List (String × String)

private def sourceFiles (srcs : Sources) : ModName → Option (List Char) := fun mn =>
  (srcs.find? fun s => pathToModName s.1 == mn).map (·.2.toList)

/-- The interface and core files of each module, made in this order from its source and the stored
    interfaces of the ones before it. -/
private def separately (srcs : Sources) : Option (List (ByteArray × ByteArray)) :=
  srcs.foldlM (init := []) fun done (_, src) => do
    let interfaces ← done.mapM fun (i, _) => do some (← (decodeInterface i).toOption, sha256 i)
    some (done ++ [← (objectFiles 128 interfaces src.toList).toOption])

private def coresOf (files : List (ByteArray × ByteArray)) : ModName → Option CoreFile := fun mn =>
  (files.filterMap fun (_, c) => (decodeCore c).toOption).find? (·.module.name == mn)

/-- The report on `root` from its sources is the one from separately made core files. -/
private def sameReport (srcs : Sources) (root : String) : Bool :=
  match checkSurfaceCharModules (sourceFiles srcs) (pathToModName root) 128,
      checkFilesFromCore (sourceFiles srcs) (coresOf ((separately srcs).getD [])) (pathToModName root) 128 with
  | .ok a, .ok b =>
      decide (a.coreReport.modules = b.coreReport.modules) &&
        a.coreReport.decls.map (·.assumptions) == b.coreReport.decls.map (·.assumptions)
  | _, _ => false

/-- `Client` uses a structure, an implicit argument and an axiom that it imports. `Unrelated` also
    has a `twice`, which `Client` must not see. -/
private def srcs : Sources := [
  ("Base", "module Base\n\
    structure Pointed (A : U 0) : U 0 where point : A end\n\
    def idf.{u} {A : U u} (x : A) : A := x\n\
    axiom ax : Nat\n\
    def twice (n : Nat) : Nat := succ (succ n)\n\
    theorem two : Path Nat (twice zero) (succ (succ zero)) := <_> succ (succ zero)\n"),
  ("Unrelated", "module Unrelated\ndef twice (b : Bool) : Bool := b\n"),
  ("Middle", "module Middle\nimport Base\n\
    def get {A : U 0} (p : Pointed A) : A := idf p.point\n"),
  ("Client", "module Client\nimport Middle\nimport Base\n\
    def g (a b : Nat) : Nat := a\n\
    def f (n : Nat) : Nat := let x := twice n in g (twice x) (twice x)\n\
    def h : Nat := f ax\n\
    def k {A : U 0} (p : Pointed A) : A := get p\n"),
  ("Root", "module Root\nimport Unrelated\nimport Client\n")]

#guard sameReport srcs "Root"
#guard sameReport srcs "Client"

private def pick (names : List String) : List (Interface × ByteArray) :=
  let made := ((separately srcs).getD []).filterMap fun (i, _) =>
    (decodeInterface i).toOption.map (·, sha256 i)
  names.filterMap fun n => made.find? (·.1.name == pathToModName n)

/-- What elaborating `Client` against these interfaces reports. -/
private def clientVerdict (names : List String) : String :=
  match objectFiles 128 (pick names) ((srcs.lookup "Client").getD "").toList with
  | .ok _ => "ok"
  | .error e => e.code

/-- The interface file and the core file of `Client`, elaborated against these interfaces. -/
private def clientWith (names : List String) : Option (ByteArray × ByteArray) :=
  (objectFiles 128 (pick names) ((srcs.lookup "Client").getD "").toList).toOption

#guard clientVerdict ["Base", "Middle"] == "ok"
#guard clientVerdict ["Unrelated", "Base", "Middle"] == "ok"
#guard clientVerdict ["Base"] == "MISSING_INTERFACE"
-- An indirect import is needed too. The order does not matter.
#guard clientVerdict ["Middle"] == "MISSING_INTERFACE"
#guard clientVerdict ["Middle", "Base"] == "ok"
#guard (clientWith ["Middle", "Unrelated", "Base"]).isSome
#guard clientWith ["Middle", "Unrelated", "Base"] == clientWith ["Base", "Middle"]
#guard clientVerdict ["Base", "Base", "Middle"] == "DUPLICATE_OBJECT_FILE"

/-! A module that imports itself, directly or through interfaces made from other versions. -/

private def cycleVerdict (interfaces : List Interface) (src : String) : String :=
  match elaborate 128 interfaces src.toList with
  | .ok _ => "ok"
  | .error e => (diagnosticOfElabErr e).code

private def importing (m : String) (imports : List String) : Interface :=
  { name := pathToModName m, imports := imports.map pathToModName, globals := [] }

#guard cycleVerdict [] "module M\nimport M\n" == "IMPORT_CYCLE"
#guard cycleVerdict [importing "M" []] "module M\nimport M\n" == "IMPORT_CYCLE"
#guard cycleVerdict [importing "A" ["M"], importing "M" []] "module M\nimport A\n" == "IMPORT_CYCLE"
#guard cycleVerdict [importing "A" ["M"], importing "M" ["A"]] "module M\nimport A\n"
  == "IMPORT_CYCLE"
#guard cycleVerdict [importing "A" ["B"], importing "B" ["A"]] "module M\nimport A\n"
  == "IMPORT_CYCLE"
-- An interface that nothing asks for is ignored.
#guard cycleVerdict [importing "M" []] "module M\n" == "ok"

/-! ### What changes an interface file -/

private def interfaceBytes (src : String) : Option ByteArray :=
  (objectFiles 128 [] src.toList).toOption.map Prod.fst

private def original : String :=
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat n n := <_> n\n"

#guard (interfaceBytes original).isSome
-- A comment or another proof of the theorem does not.
#guard interfaceBytes original == interfaceBytes ("-- a comment\n\n" ++ original)
#guard interfaceBytes original == interfaceBytes
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat n n := <i> (<_> n) @ i\n"
-- The body of a `def` does, and so does a statement.
#guard interfaceBytes original != interfaceBytes
  "module M\ndef d : Nat := succ zero\ntheorem t (n : Nat) : Path Nat n n := <_> n\n"
#guard interfaceBytes original != interfaceBytes
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat zero zero := <_> zero\n"

/-- The statement leaves out the argument `n` of `k`, and the proof has `n`. -/
private def settledByProof (n : String) : String :=
  "module M\naxiom k {n : Nat} (m : Nat) : Nat\n\
    def same {A : U 0} (x : A) : Path A x x := <_> x\n\
    theorem t : Path Nat (k zero) (k zero) := same (@k " ++ n ++ " zero)\n"

-- So does a proof that settles an argument which the statement leaves out. The build refuses such a
-- statement (`fromStatements` below).
#guard (interfaceBytes (settledByProof "zero")).isSome
#guard interfaceBytes (settledByProof "zero") != interfaceBytes (settledByProof "(succ zero)")

/-! ### An interface made without proofs -/

private def filesOf (names : List String) (src : String) (same : Option ByteArray := none) :
    Except Diagnostic (ByteArray × ByteArray) := do
  objectFiles 128 (pick names) src.toList (same.bind fun b => (decodeInterface b).toOption)

private def fromStatements (names : List String) (src : String) : Except Diagnostic ByteArray :=
  statementsFile 128 ((pick names).map Prod.fst) src.toList

/-- Made without proofs, the interface file has the bytes that the full elaboration gives it. The full
    elaboration accepts it, and makes the core that it makes on its own. -/
private def statementsSuffice (names : List String) (src : String) : Bool :=
  match filesOf names src, fromStatements names src with
  | .ok made, .ok early =>
      made.1 == early && (filesOf names src early).toOption == some made
  | _, _ => false

#guard statementsSuffice [] ((srcs.lookup "Base").getD "")
#guard statementsSuffice ["Base"] ((srcs.lookup "Middle").getD "")
#guard statementsSuffice ["Base", "Middle"] ((srcs.lookup "Client").getD "")
#guard statementsSuffice [] original
#guard statementsSuffice [] "module M\nopaque o : Nat := zero\ndef d : Nat := o\n"

private def codeOf {α : Type} : Except Diagnostic α → String
  | .ok _ => "ok"
  | .error e => e.code

-- A wrong proof does not stop the interface, but the module's own elaboration fails.
private def unknownProof : String := "module M\ntheorem t : Path Nat zero zero := nothing\n"
#guard codeOf (fromStatements [] unknownProof) == "ok"
#guard codeOf (filesOf [] unknownProof (fromStatements [] unknownProof).toOption) == "UNKNOWN_NAME"
-- A wrong `def` stops both, because importers see its body.
#guard codeOf (fromStatements [] "module M\ndef d : Nat := nothing\n") == "UNKNOWN_NAME"
-- A statement that leaves an argument to its proof has to write it out.
#guard match fromStatements [] (settledByProof "zero") with
  | .ok _ => false
  | .error e => e.code == "UNSOLVED_META" &&
      (e.message.splitOn "a statement must write out what only its proof determines").length == 2

/-- What the full elaboration of `original` says to the interface of another source. -/
private def comparedWith (src : String) : String :=
  match fromStatements [] src with
  | .error e => e.code
  | .ok early => match filesOf [] original early with
    | .ok _ => "ok"
    | .error e => s!"{e.code} {e.declaration.getD "-"}"

#guard comparedWith original == "ok"
#guard comparedWith "module M\ndef d : Nat := succ zero\ntheorem t (n : Nat) : Path Nat n n := <_> n\n"
  == "INTERFACE_MISMATCH M.d"
#guard comparedWith "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat zero zero := <_> zero\n"
  == "INTERFACE_MISMATCH M.t"
#guard comparedWith "module M\ndef d : Nat := zero\n" == "INTERFACE_MISMATCH -"
#guard comparedWith (original.replace "module M" "module N") != "ok"

/-! ## Checking from core files -/

/-- What a check of `now` reports when its core files were made from `before`. With `forged`, each
    core file has the digests of an up-to-date one, so that only the matcher and the kernel are
    left to notice. -/
private def verdictFrom (before now : Sources) (root : String) (forged := false) : String :=
  let old := coresOf ((separately before).getD [])
  let new := coresOf ((separately now).getD [])
  let core := fun mn =>
    if forged then do some { ← new mn with module := (← old mn).module } else old mn
  match checkFilesFromCore (sourceFiles now) core (pathToModName root) 128 with
  | .ok _ => "ok"
  | .error e => (diagnosticOfCoreCheckErr e).code

private def staleVerdict (src : String) (forged := false) : String :=
  verdictFrom [("M", src)] [("M", original)] "M" forged

#guard staleVerdict original == "ok"
#guard staleVerdict original (forged := true) == "ok"
#guard verdictFrom [] [("M", original)] "M" == "MISSING_CORE_FILE"

-- Core made from a source with another statement, or with another `def` body.
private def otherStatement : String :=
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat zero zero := <_> zero\n"
private def otherBody : String :=
  "module M\ndef d : Nat := succ zero\ntheorem t (n : Nat) : Path Nat n n := <_> n\n"
#guard staleVerdict otherStatement == "STALE_CORE_FILE"
#guard staleVerdict otherBody == "STALE_CORE_FILE"
#guard staleVerdict otherStatement (forged := true) == "SURFACE_STMT_MISMATCH"
#guard staleVerdict otherBody (forged := true) == "SURFACE_BODY_MISMATCH"

-- The matcher and the kernel accept core with another proof. Only the digest tells that the present
-- proof was never elaborated, so a source whose proof is wrong is refused for that reason.
private def wrongProof : String :=
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat n n := nothing\n"
#guard verdictFrom [("M", original)] [("M", wrongProof)] "M" == "STALE_CORE_FILE"
#guard (match checkFilesFromCore (sourceFiles [("M", wrongProof)])
    (fun mn => do
      let f ← coresOf ((separately [("M", original)]).getD []) mn
      some { f with source := sourceDigest wrongProof.toList }) (pathToModName "M") 128 with
  | .ok _ => true
  | .error _ => false)

-- When an import's interface changes, the core files of its importers are out of date. When only a
-- proof changes in it, they are not.
private def pair (base : String) : Sources :=
  [("M", base), ("N", "module N\nimport M\ntheorem s : Path Nat d d := <_> d\n")]
private def mixedVerdict (base : String) : String :=
  let old := coresOf ((separately (pair original)).getD [])
  let new := coresOf ((separately (pair base)).getD [])
  let core := fun mn => if mn == pathToModName "N" then old mn else new mn
  match checkFilesFromCore (sourceFiles (pair base)) core (pathToModName "N") 128 with
  | .ok _ => "ok"
  | .error e => (diagnosticOfCoreCheckErr e).code
#guard mixedVerdict otherBody == "STALE_CORE_FILE"
#guard mixedVerdict
  "module M\ndef d : Nat := zero\ntheorem t (n : Nat) : Path Nat n n := <i> (<_> n) @ i\n" == "ok"

-- An indirect import counts too, even if the interface file of the module between stays the same.
private def chain (base : String) : Sources :=
  [("M", base), ("N", "module N\nimport M\ndef e : Nat := zero\n"),
    ("P", "module P\nimport N\ntheorem s : Path Nat e e := <_> e\n")]
private def chainVerdict (base : String) : String :=
  let old := coresOf ((separately (chain original)).getD [])
  let new := coresOf ((separately (chain base)).getD [])
  let core := fun mn => if mn == pathToModName "P" then old mn else new mn
  match checkFilesFromCore (sourceFiles (chain base)) core (pathToModName "P") 128 with
  | .ok _ => "ok"
  | .error e => (diagnosticOfCoreCheckErr e).code
private def interfacesOf (srcs : Sources) : List ByteArray := ((separately srcs).getD []).map Prod.fst
#guard (interfacesOf (chain original)).length == 3
#guard (interfacesOf (chain original)).drop 1 == (interfacesOf (chain otherBody)).drop 1
#guard chainVerdict original == "ok"
#guard chainVerdict otherBody == "STALE_CORE_FILE"

end Feijoa.Surface.Tests
