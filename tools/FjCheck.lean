import Lean.Data.Json

/-!
# A `feijoa check` That Rejects Unlisted Assumptions (`fj-check`)

`feijoa check` accepts a file that declares or uses an `axiom` and lists the axiom under
`assumptions`: exit status 0 means "checked", not "proved outright". The Bazel build
(`bazel/feijoa.bzl`) runs this program instead, which fails unless every assumption in the report
is one that the caller allows. A report it cannot read is a failure too.

Usage: `fj-check <feijoa> <output> <module> [--allow <axiom>]... -- <arguments of feijoa check>`
-/

open Lean

/-- A declaration of the report: its kind, its name and the assumptions it rests on. -/
structure Decl where
  kind : String
  name : String
  assumptions : Array String

def parseDecl (j : Json) : Except String Decl := do
  return {
    kind := ← j.getObjValAs? String "kind"
    name := ← j.getObjValAs? String "name"
    assumptions := ← j.getObjValAs? (Array String) "assumptions"
  }

/-- The declarations of a successful report on `module`. -/
def parseReport (module text : String) : Except String (Array Decl) := do
  let report ← Json.parse text
  let status ← report.getObjValAs? String "status"
  unless status == "ok" do throw s!"the status is '{status}', not 'ok'"
  let modules ← report.getObjValAs? (Array String) "modules"
  unless modules.contains module do throw s!"the report is not about module {module}"
  (← report.getObjValAs? (Array Json) "declarations").mapM parseDecl

def parseAllowed : List String → Array String → Except String (Array String × Array String)
  | "--allow" :: name :: rest, allowed => parseAllowed rest (allowed.push name)
  | "--" :: rest, allowed => .ok (allowed, rest.toArray)
  | _, _ => .error "usage: fj-check <feijoa> <output> <module> [--allow <axiom>]... -- <arguments>"

/-- What is wrong with the assumptions of `decls`, given the allowed ones. -/
def violations (decls : Array Decl) (allowed : Array String) : Array String :=
  let unlisted := decls.filterMap fun d =>
    let bad := d.assumptions.filter (!allowed.contains ·)
    if bad.isEmpty then none
    else some s!"{d.kind} {d.name} rests on {", ".intercalate bad.toList}"
  let unused := allowed.filter fun a => !decls.any (·.assumptions.contains a)
  unlisted ++ unused.map fun a => s!"{a} is allowed, but nothing rests on it"

def main (args : List String) : IO UInt32 := do
  let feijoa :: output :: module :: rest := args
    | IO.eprintln "error: fj-check needs a feijoa program, an output file and a module"; return 2
  let (allowed, checkArgs) ← match parseAllowed rest #[] with
    | .ok r => pure r
    | .error e => IO.eprintln s!"error: {e}"; return 2
  let run ← IO.Process.output { cmd := feijoa, args := #["check", "--json"] ++ checkArgs }
  unless run.exitCode == 0 do
    IO.eprintln s!"{run.stdout}{run.stderr}error: feijoa check failed on {module}"
    return 1
  match parseReport module run.stdout with
  | .error e =>
    IO.eprintln s!"error: cannot use the report of feijoa check on {module}: {e}"
    return 1
  | .ok decls =>
    let bad := violations decls allowed
    unless bad.isEmpty do
      IO.eprintln s!"error: {module} has assumptions that its target does not allow:"
      for b in bad do IO.eprintln s!"  - {b}"
      return 1
    -- No file paths, so that the output is the same in every checkout.
    IO.FS.writeFile output <| String.join <| decls.toList.map fun d =>
      s!"{d.kind} {d.name} [{", ".intercalate d.assumptions.toList}]\n"
    return 0
