import Feijoa.CLI

/-! Times name resolution, the kernel and the assumption lists, per declaration and summed, over the
core of a module and all its imports. See `docs/research-log/2026-12-27-visible-symbols.md`. -/

open Feijoa Feijoa.CLI Feijoa.Frontend Feijoa.Frontend.V2 Feijoa.Syntax Feijoa.Kernel

/-- Run `f` and return its result with the time it took, in nanoseconds. -/
def timed {ε α} (msg : String) (f : Unit → Except ε α) : IO (α × Nat) := do
  let t ← IO.monoNanosNow
  match f () with
  | .error _ => throw (IO.userError msg)
  | .ok a => return (a, (← IO.monoNanosNow) - t)

def main (args : List String) : IO Unit := do
  let root :: dir :: _ := args | throw (IO.userError "usage: stages MODULE LIBRARY-DIR")
  let mut files : List (String × String) := []
  for p in ← System.FilePath.walkDir dir do
    if p.extension == some "fj" then
      let name := ((p.toString.drop (dir.length + 1)).toString.dropEnd 3).toString.replace "/" "."
      files := (name, ← IO.FS.readFile p) :: files
  let table := files
  let find : ModulePath → Option String := fun p => (table.find? (·.1 == p)).map (·.2)
  let (mods, _) ← timed "load" fun _ => loadV2ModuleGraph 1088 (filesToCharMap find) (pathToModName root)
  let (core, _) ← timed "elaborate" fun _ => elabV2Modules 1024 mods
  let mut st := initCheckState
  let mut whole := 0; let mut visible := 0; let mut kernel := 0; let mut assumptions := 0
  let mut all := 0; let mut seen := 0
  for m in core do
    let imps := m.imports.map Prod.snd
    for sd in m.decls do
      let s := st
      let (d, t1) ← timed "resolve" fun _ => elabDecl s.syms m.name imps sd
      let (d', t2) ← timed "resolve" fun _ => elabDecl (visibleSyms s.syms m.name imps) m.name imps sd
      if d != d' then throw (IO.userError "different core")
      let (_, t3) ← timed "kernel" fun _ =>
        match checkDecl 1024 s.sig d with | .ok u => .ok u | _ => .error ()
      let (as, t4) ← timed (ε := Unit) "assumptions" fun _ => .ok (computeDeclAssumps s.ledger s.sig.len d)
      whole := whole + t1; visible := visible + t2; kernel := kernel + t3; assumptions := assumptions + t4
      all := all + s.syms.length; seen := seen + (visibleSyms s.syms m.name imps).length
      let c := s.sig.len
      st := { s with
        syms := ⟨m.name, sd.name, c, sd.kind⟩ :: s.syms, sig := s.sig.snoc d, ledger := (c, as) :: s.ledger }
  let ms (n : Nat) := s!"{n / 1000000} ms"
  IO.println s!"{st.sig.len} declarations: resolve {ms whole} (all symbols), {ms visible} (visible symbols); kernel {ms kernel}; assumptions {ms assumptions}; visible entries {seen} of {all}"
