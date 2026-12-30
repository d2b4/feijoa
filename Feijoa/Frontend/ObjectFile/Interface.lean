import Feijoa.Frontend.ObjectFile.Term
import Feijoa.Frontend.Surface.Elab

/-!
# Interface Files (`Feijoa.Frontend.ObjectFile.Interface`)

An interface file (`.fji`) holds what the elaborator needs to know about a module to elaborate one
that imports it: the `GlobalInfo` of each declaration, and the names of the module's own imports.
A `theorem` has no body there, so a changed proof leaves the file as it was, unless the statement
leaves out an argument that the elaborator can infer only from the proof.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend.Surface

/-- What importers see of a module. -/
structure Interface where
  name : ModName
  /-- The modules it imports itself, in source order. -/
  imports : List ModName
  /-- The entries of its declarations, newest first, as in `ElabBlock`. -/
  globals : List GlobalInfo
  deriving DecidableEq

/-! ## Writing -/

def emitName (x : Name) : Put Unit := do emit (← putName x)

def emitModName (m : ModName) : Put Unit := do emit (← putModName m)

def emitStructMeta (s : SurfaceStructMeta) : Put Unit := do
  emit s.paramCount
  emitList s.parents fun p => do
    emitName p.fieldName
    emitList p.parentMod?.toList emitModName
    emitName p.parentName
  emitList s.ownFields emitName

def emitGlobal (g : GlobalInfo) : Put Unit := do
  emitModName g.mod
  emitName g.name
  emitList g.levelParams emitName
  emit (← putTm g.ty)
  emitList g.modes fun m => emit (modeCode m)
  emitList g.body?.toList fun t => do emit (← putTm t)
  emitList g.structMeta?.toList emitStructMeta
  emit g.isInstance.toNat

def emitInterface (i : Interface) : Put Unit := do
  emitModName i.name
  emitList i.imports emitModName
  emitList i.globals emitGlobal

/-! ## Reading -/

def getStructMeta : Get SurfaceStructMeta := return {
  paramCount := ← getNat
  parents := ← getList (return {
    fieldName := ← getName
    parentMod? := ← getOption getModName
    parentName := ← getName })
  ownFields := ← getList getName }

def getBool : Get Bool := do
  match ← getNat with
  | 0 => return false
  | 1 => return true
  | _ => failure

def getGlobal : Get GlobalInfo := return {
  mod := ← getModName
  name := ← getName
  levelParams := ← getList getName
  ty := ← getTm
  modes := ← getList getMode
  body? := ← getOption getTm
  structMeta? := ← getOption getStructMeta
  isInstance := ← getBool }

def getInterface : Get Interface := return {
  name := ← getModName
  imports := ← getList getModName
  globals := ← getList getGlobal }

def decodeInterface (b : ByteArray) : Except ReadErr Interface :=
  decode .interface getTermNode getInterface b

/-- The interface file of a module, or `none` if an entry has an unsolved hole. As with a core file, the
    bytes are read back before they are returned. -/
def encodeInterface (i : Interface) : Option ByteArray := do
  readsBack decodeInterface i (← encode .interface (emitInterface i))

end Feijoa.Frontend.ObjectFile
