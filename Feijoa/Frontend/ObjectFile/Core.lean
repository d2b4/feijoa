import Feijoa.Frontend.ObjectFile.Term

/-!
# Core Files (`Feijoa.Frontend.ObjectFile.Core`)

A core file (`.fjo`) holds one module in core, with its proofs and source positions, and digests of
what it was made from. With these digests a check refuses a file that is out of date.
-/

namespace Feijoa.Frontend.ObjectFile

/-- What a core file holds. A digest is the SHA-256 of a file. -/
structure CoreFile where
  module : CoreModule
  /-- The digest of the module's source. -/
  source : ByteArray
  /-- The digest of the module's own interface file. -/
  interface : ByteArray
  /-- Every module that this one imports, directly or not, with the digest of the interface file
      that it was elaborated against. -/
  imports : List (ModName × ByteArray)
  /-- Which `feijoa` elaborated the module: the text that `--program-digest-file` gave, or nothing.
      Only `feijoa lsp` reads it. Under Bazel the program is an input of every step. -/
  program : ByteArray
  /-- The bound on recursion that the module was elaborated with. -/
  fuel : Nat
  deriving DecidableEq

/-! ## Writing -/

def kindCode : SDeclKind → Nat
  | .defDecl => 0
  | .opaqueDecl => 1
  | .theoremDecl => 2
  | .axiomDecl => 3

def emitSpan (sp : Span) : Put Unit := do
  emit sp.line
  emit sp.col

def emitDecl (d : CoreDecl) : Put Unit := do
  emitSpan d.span
  emit (kindCode d.kind)
  emit (← putName d.name)
  emitList d.levelParams fun x => do emit (← putName x)
  emit (← putTm d.ty)
  emitList d.body.toList fun e => do emit (← putTm e)

def emitCore (f : CoreFile) : Put Unit := do
  emitBytes f.source
  emitBytes f.interface
  emitList f.imports fun (n, digest) => do
    emit (← putModName n)
    emitBytes digest
  emitBytes f.program
  emit f.fuel
  let m := f.module
  emit (← putModName m.name)
  emitList m.imports fun (sp, n) => do
    emitSpan sp
    emit (← putModName n)
  emitList m.decls emitDecl

/-! ## Reading -/

def getKind : Get SDeclKind := do
  match ← getNat with
  | 0 => return .defDecl
  | 1 => return .opaqueDecl
  | 2 => return .theoremDecl
  | 3 => return .axiomDecl
  | _ => failure

def getSpan : Get Span := return { line := ← getNat, col := ← getNat }

def getDecl : Get CoreDecl := return {
  span := ← getSpan
  kind := ← getKind
  name := ← getName
  levelParams := ← getList getName
  ty := ← getTm
  body := ← getOption getTm }

def getModule : Get CoreModule := return {
  name := ← getModName
  imports := ← getList (return (← getSpan, ← getModName))
  decls := ← getList getDecl }

def getCore : Get CoreFile := return {
  source := ← getBytes
  interface := ← getBytes
  imports := ← getList (return (← getModName, ← getBytes))
  program := ← getBytes
  fuel := ← getNat
  module := ← getModule }

def decodeCore (b : ByteArray) : Except ReadErr CoreFile :=
  decode .core getTermNode getCore b

/-- The bytes of a core file. They are read back before they are returned, so that a mistake in this
    file is an error here and never a wrong core file. -/
def encodeCore (f : CoreFile) : Option ByteArray := do
  readsBack decodeCore f (← encode .core (emitCore f))

end Feijoa.Frontend.ObjectFile
