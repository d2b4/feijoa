import Feijoa
import Lean.CompactedRegion
/-! Times each step of `feijoa check` per declaration, then saves and maps the whole checked state. A throwaway spike for docs/design/object-files.md; not built by lake. -/

open Feijoa Feijoa.Syntax Feijoa.Kernel Feijoa.Frontend Feijoa.Frontend.V2

/-- run a pure step after its inputs are forced; the result tag is inspected so it is evaluated -/
@[noinline] def timed {α} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def ex {ε α} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError what)

def readMod (root : String) (m : ModName) : IO (Option (List Char)) := do
  let p := root ++ "/" ++ String.intercalate "/" (m.map String.ofList) ++ ".fj"
  if ← System.FilePath.pathExists p then return some (← IO.FS.readFile p).toList else return none

/-- What a later module needs, per the V3 server's ModPrefixEntry, without checkpoints. -/
structure Obj where
  mods : List V2Module
  syms : List SymEntry
  sig : Sig
  ledger : List (DeclId × List DeclId)
  env : V2MetaEnv
  globals : List GlobalInfo

unsafe def saveLoad (o : Obj) (path : String) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let _ ← Lean.CompactedRegion.save path `feijoaObj o #[] none
  let t1 ← IO.monoNanosNow
  let (o2, r) ← Lean.CompactedRegion.read (α := Obj) path #[]
  let t2 ← IO.monoNanosNow
  -- structural equality walks both; proves the loaded data is the same
  let same := decide (o2.sig = o.sig) && decide (o2.syms = o.syms)
  let t3 ← IO.monoNanosNow
  IO.println s!"SAVE us {(t1-t0)/1000} READ us {(t2-t1)/1000} COMPARE us {(t3-t2)/1000} same {same} bytes {r.size} mmap {r.isMemoryMapped}"

unsafe def main (args : List String) : IO Unit := do
  let [root, listing, modn] := args | throw (IO.userError "args")
  let names := (← IO.FS.lines listing).toList.filter (· ≠ "")
  let mut tbl : List (ModName × List Char) := []
  for n in names do
    let mn := (n.splitOn ".").map String.toList
    if let some cs ← readMod root mn then tbl := (mn, cs) :: tbl
  let files : ModName → Option (List Char) := fun m => (tbl.find? (fun p => p.1 == m)).map (·.2)
  let rt := (modn.splitOn ".").map String.toList
  let fuel := 1024
  let (g, tl) ← timed fun _ => loadV2ModuleGraph (fuel+64) files rt
  let mods ← ex "load" g
  let mut globals : List GlobalInfo := []
  let mut env : V2MetaEnv := []
  let mut st := initCheckState
  let mut te := 0; let mut tv := 0; let mut tr := 0; let mut tk := 0
  for m in mods do
    let specs := m.effectiveImportSpecs
    let imps := m.imports.map Prod.snd
    for d in m.decls do
      let (r, e) ← timed fun _ => elabV2Decl fuel m.name specs globals d
      let (sd, gi) ← ex "elab" r
      let env0 := env
      let (r, v) ← timed fun _ => checkV2DeclMatches (fuel+512) env0 m.name specs d sd
      let _ ← ex "val" r
      env := { mod := m.name, name := d.name, modes := declModes d, levelArity := d.levelParams.length, structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs env0 m.name specs), isInstance := d.isInstance } :: env
      let st0 := st
      let (r, rs) ← timed fun _ => elabDecl st0.syms m.name imps sd
      let cd ← ex "resolve" r
      let (r, k) ← timed fun _ => checkDecl fuel st0.sig cd
      match r with | .ok () => pure () | _ => throw (IO.userError "kernel")
      st ← ex "one" (Feijoa.CLI.assumeOneDecl m.name imps st0 sd)
      globals := gi :: globals
      te := te+e; tv := tv+v; tr := tr+rs; tk := tk+k
      IO.println s!"D\t{String.ofList d.name}\t{Feijoa.CLI.modNameToPath m.name}\t{e/1000}\t{v/1000}\t{rs/1000}\t{k/1000}\t{match d.kind with | .axiomDecl => "ax" | .theoremDecl => "thm" | _ => "def"}"
  IO.println s!"TOTAL ms load {tl/1000000} elab {te/1000000} validate {tv/1000000} resolve {tr/1000000} kernel {tk/1000000}"
  saveLoad { mods := mods, syms := st.syms, sig := st.sig, ledger := st.ledger, env := env, globals := globals } "state.bin"
