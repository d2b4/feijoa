import Feijoa.Frontend.ObjectFile.Checked
import Feijoa.Frontend.Resolve.Link.SeparateMatcher
import Feijoa.Frontend.Resolve.Link.Separate
import Feijoa.Frontend.Resolve.Link.FastView
import Feijoa.Frontend.Surface.Parser
import Feijoa.CLI.ObjectFiles

/-! Checks every module given on the command line alone, over checked interfaces that it wrote for the
modules before, and prints the time of each part. A prototype for docs/design/object-files.md; not
built by Bazel. docs/research-log/2026-12-27-checked-interface-files.md says how to run it. It used `viewOf` then. -/

open Feijoa Feijoa.CLI Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

def ex {ε α} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError what)

def main (args : List String) : IO UInt32 := do
  let dir :: rest := args | return 2
  let mut done : List CheckedFile := []   -- newest first
  let mut total := 0
  let mut i := 0
  let mut times : List (Nat × Nat × Nat × Nat × String) := []
  let mut rest := rest
  while true do
    let src :: core :: more := rest | break
    rest := more
    i := i + 1
    let m ← ex s!"parse {src}" (parseSurfaceChars (← IO.FS.readFile src).toList)
    let c ← ex s!"core {core}" (decodeCore (← IO.FS.readBinFile core))
    let mut need := m.imports.map Prod.snd
    let mut used : List CheckedFile := []
    for f in done do
      if need.contains f.checked.name then
        used := used ++ [f]
        need := need ++ f.imports
    unless coversImports (m.imports.map Prod.snd) (used.map (·.matcher)) do throw (IO.userError s!"covers {src}")
    let t0 ← IO.monoMsNow
    let some view := fastViewOf (used.reverse.map (·.checked)) | throw (IO.userError s!"view {src}")
    let nv := view.sig.len
    let t1 ← IO.monoMsNow
    let st ← ex s!"kernel {src}" (checkModDecls 1024 c.module.name (c.module.imports.map Prod.snd) view c.module.decls)
    let env0 := entriesOf (used.map (·.matcher))
    let env ← ex s!"matcher {src}" (checkSurfaceModMatches 1024 env0 m c.module)
    let t2 ← IO.monoMsNow
    let mi := matchInterfaceOf m env0.length env
    let f : CheckedFile := { checked := interfaceOf m.name nv st, imports := mi.imports, entries := mi.entries }
    let some b := encodeChecked f | throw (IO.userError s!"encode {src}")
    let t3 ← IO.monoMsNow
    let f' ← ex "decode" (decodeChecked b)
    IO.FS.writeBinFile s!"{dir}/{modNameToString m.name}.fjk" b
    let t4 ← IO.monoMsNow
    total := total + b.size
    times := (t1-t0, t2-t1, t3-t2, t4-t3, s!"{modNameToString m.name} view decls {nv} own {f.checked.decls.length} bytes {b.size}") :: times
    done := f' :: done
  for (a,b,c,d,s) in times.reverse do IO.println s!"view {a} check {b} enc {c} dec {d} {s}"
  IO.println s!"{i} modules, {total} bytes"
  return 0
