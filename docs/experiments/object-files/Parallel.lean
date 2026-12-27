import Feijoa
import Lean.CompactedRegion
/-! `size` measures bytes without proofs and hashing; `par` rechecks declarations in parallel. A throwaway spike for docs/design/object-files.md; not built by lake. -/

open Feijoa Feijoa.Syntax Feijoa.Kernel Feijoa.Frontend Feijoa.Frontend.V2

/-- Prototype stage-1 object: the module's elaborated core, and what importers' elaboration needs. -/
structure FObj where
  core : SModule
  globals : List GlobalInfo   -- entries this module adds, newest first

def ms (a b : Nat) : String := toString ((b-a)/1000000) ++ "ms"
def ex {ε α} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError what)
def readMod (root : String) (m : ModName) : IO (Option (List Char)) := do
  let p := root ++ "/" ++ String.intercalate "/" (m.map String.ofList) ++ ".fj"
  if ← System.FilePath.pathExists p then return some (← IO.FS.readFile p).toList else return none
def pth (d : String) (m : ModName) := d ++ "/" ++ Feijoa.CLI.modNameToPath m ++ ".fjo"


def dropProof (d : SDecl) : SDecl := match d.kind with | .theoremDecl => { d with body := none } | _ => d

unsafe def main (args : List String) : IO Unit := do
  let mode :: root :: listing :: dir :: roots := args | throw (IO.userError "args")
  let names := (← IO.FS.lines listing).toList.filter (· ≠ "")
  let mut tbl : List (ModName × List Char) := []
  for n in names do
    let mn := (n.splitOn ".").map String.toList
    if let some cs ← readMod root mn then tbl := (mn, cs) :: tbl
  let files : ModName → Option (List Char) := fun m => (tbl.find? (fun p => p.1 == m)).map (·.2)
  let fuel := 1024
  for r in roots do
    let mods ← ex "load" (loadV2ModuleGraph (fuel+64) files ((r.splitOn ".").map String.toList))
    let mut core : List SModule := []
    let mut noProof := 0
    for m in mods do
      let (o, _) ← Lean.CompactedRegion.read (α := FObj) (pth dir m.name) #[]
      core := o.core :: core
      if mode == "size" then
        let o' : FObj := { o with core := { o.core with decls := o.core.decls.map dropProof } }
        let _ ← Lean.CompactedRegion.save (dir ++ "/no-proofs.tmp") `o o' #[] none
        noProof := noProof + (← System.FilePath.metadata (dir ++ "/no-proofs.tmp")).byteSize.toNat
    core := core.reverse
    if mode == "size" then
      IO.println s!"{r}: bytes without theorem proofs {noProof}"
      let mut h := 0; let mut hs := 0
      for m in mods do
        let b ← IO.FS.readBinFile (pth dir m.name)
        let a0 ← IO.monoNanosNow
        let x ← IO.lazyPure fun _ => hash b
        if x == 0 then IO.println "z"
        let a1 ← IO.monoNanosNow
        let y ← IO.lazyPure fun _ => Feijoa.CLI.sha256Hex b
        if y == "" then IO.println "z"
        let a2 ← IO.monoNanosNow
        h := h + (a1-a0); hs := hs + (a2-a1)
      IO.println s!"hash64 {h/1000}us sha256 {hs/1000000}ms"
    else
      let t0 ← IO.monoNanosNow
      -- sequential reference
      let seqOk := match checkV2ValidatedModules fuel mods core with | .ok (_, rep) => some rep.sig | .error _ => none
      let t1 ← IO.monoNanosNow
      let some sigSeq := seqOk | throw (IO.userError "seq rejected")
      let t1 ← pure t1
      -- parallel: the symbol table comes from names alone; every declaration is then independent
      let mut syms : List SymEntry := []
      let mut n := 0
      let mut rs : Array (Task (Except FrontErr Decl)) := #[]
      for m in core do
        let imps := m.imports.map Prod.snd
        for d in m.decls do
          let sy := syms
          rs := rs.push (Task.spawn fun _ => elabDecl sy m.name imps d)
          syms := { mod := m.name, name := d.name, declId := n, kind := d.kind } :: syms
          n := n + 1
      let mut decls : Array Decl := #[]
      for t in rs do
        decls := decls.push (← ex "resolve" t.get)
      let t2 ← IO.monoNanosNow
      let full := decls
      let mut ks : Array (Task Bool) := #[]
      let mut i := 0
      for d in full do
        let k := i
        ks := ks.push (Task.spawn fun _ => match checkDecl fuel ⟨full.extract 0 k⟩ d with | .ok _ => true | _ => false)
        i := i + 1
      let mut env : V2MetaEnv := []
      let mut vs : Array (Task Bool) := #[]
      for (m2, m1) in mods.zip core do
        let specs := m2.effectiveImportSpecs
        for (d2, d1) in m2.decls.zip m1.decls do
          let e0 := env
          vs := vs.push (Task.spawn fun _ => match checkV2DeclMatches (fuel+512) e0 m2.name specs d2 d1 with | .ok _ => true | _ => false)
          env := { mod := m2.name, name := d2.name, modes := declModes d2, levelArity := d2.levelParams.length, structMeta? := d2.structMeta?.map (resolveStructMetaParentsSpecs e0 m2.name specs), isInstance := d2.isInstance } :: env
      let okK := ks.all (·.get)
      let okV := vs.all (·.get)
      let t3 ← IO.monoNanosNow
      IO.println s!"{r}: sequential {ms t0 t1}; parallel {ms t1 t3} (resolve {ms t1 t2}, kernel+validate {ms t2 t3}) ok {okK && okV} same-signature {decide (sigSeq.decls = full)}"
