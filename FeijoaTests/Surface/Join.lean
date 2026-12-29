import FeijoaTests.Surface.Base
import Feijoa.CLI.Join

/-! # Joining separate checks

Modules that are each checked over the files of their imports join, and the report is that of a full
check. A join of checks that were not about the same modules is refused. `holds_of_check` shows that
the assumptions of `joinFiles_sound` hold for such runs, so the theorem is about something. -/

namespace Feijoa.Surface.Tests.Join

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile
open Feijoa.CLI

/-! ## Runs of `feijoa elaborate` and `feijoa check-module` -/

/-- One run for each module of `srcs`, over the files of those before it. The last comes first. -/
private def runsOf (srcs : List String) (fuel : Nat := 128) : Option (List CheckRun) := do
  let mut interfaces : List (Interface × ByteArray) := []
  let mut runs : List CheckRun := []
  for src in srcs do
    let (i, c) ← (objectFiles 128 interfaces src.toList).toOption
    interfaces := (← (decodeInterface i).toOption, sha256 i) :: interfaces
    let core ← (decodeCore c).toOption
    let read := runs.map (·.files.checked)
    let supplied ← (read.mapM checkedInput).toOption
    let files ← (checkModule fuel src.toList core supplied).toOption
    runs := { fuel, source := src.toList, core, read, files } :: runs
  return runs

private def base (body : String) : String :=
  "module Base\ndef T : U 0 := " ++ body ++ "\naxiom ax : Nat\ntheorem two : Nat := succ zero\n"
private def middle (proof : String) : String :=
  "module Middle\nimport Base\ndef id {A : U 0} (x : A) : A := x\ntheorem rests : Nat := " ++ proof ++ "\n"
private def client : String := "module Client\nimport Middle\nimport Base\ndef t : T := id tt\n"
private def sources (proof : String) : List String :=
  [base "Unit", "module Unrelated\ndef two : Bool := true\n", middle proof, client]

private def runs : List CheckRun := (runsOf (sources "id ax")).getD []
private def given : List ModuleFiles := runs.map (·.files)
#guard given.length == 4

private def root : ModName := pathToModName "Client"
private def names (l : List String) : List ModName := l.map (pathToModName ·)

private def join (files : List ModuleFiles) (root : ModName := root) : Except JoinFilesErr JoinReport :=
  joinFiles root files

private def refusal : Except JoinFilesErr JoinReport → Option JoinErr
  | .error (.join e) => some e
  | _ => none

/-! ## What is accepted -/

/-- What the full check reports, in the form of the join's report. -/
private def fullReport (srcs : List String) : Option JoinReport := do
  let files (m : ModName) : Option (List Char) := (srcs.find? fun s =>
    (parseSurfaceChars s.toList).toOption.any (·.name == m)).map String.toList
  let r := (← (checkSurfaceCharModules files root 128).toOption).coreReport
  return {
    modules := r.modules.map (·.name)
    decls := r.decls.map fun d => {
      mod := d.mod, name := d.source.name, kind := d.source.kind
      axioms := d.assumptions.filterMap fun a =>
        (r.decls.find? (·.declId == a)).map fun b => (b.mod, b.source.name) } }

#guard (join given).toOption.map (·.modules) == some (names ["Base", "Middle", "Client"])
#guard (join given).toOption.isSome && (join given).toOption == fullReport (sources "id ax")
#guard (join given).toOption.map (fun r => r.decls.map fun d => (String.ofList d.name, d.axioms.length)) ==
  some [("T", 0), ("ax", 1), ("two", 0), ("id", 0), ("rests", 1), ("t", 0)]
-- The order of the files changes nothing, and another module can be the root.
#guard (join given.reverse).toOption == (join given).toOption
#guard (join given (pathToModName "Middle")).toOption.map (·.modules) == some (names ["Base", "Middle"])

/-! ## What is refused -/

private def fileOf (l : List CheckRun) (m : String) : Option ModuleFiles :=
  (l.find? (·.core.module.name == pathToModName m)).map (·.files)
private def pick (l : List (List CheckRun × String)) : List ModuleFiles :=
  (l.mapM fun (r, m) => fileOf r m).getD []

#guard refusal (join (pick [(runs, "Middle"), (runs, "Base")])) == some (.noRoot root)
#guard refusal (join (pick [(runs, "Client"), (runs, "Middle")])) matches some (.imports (.missing _ _))
#guard refusal (join (given ++ pick [(runs, "Base")])) == some (.imports (.twice (pathToModName "Base")))

-- `T` is `Empty` here. `Client`'s check used that `T` is `Unit`, and with this `Base` it would have
-- given an element of `Empty`. Each check on its own is right.
private def empty : List CheckRun := (runsOf [base "Empty", middle "id ax"]).getD []
#guard refusal (join (pick [(runs, "Client"), (empty, "Middle"), (empty, "Base")])) matches
  some (.otherChecked _ _)
#guard refusal (join (pick [(runs, "Client"), (runs, "Middle"), (empty, "Base")])) ==
  some (.otherChecked root (pathToModName "Base"))

-- A checked interface with the record of another run.
private def other : List CheckRun := (runsOf (sources "two")).getD []
private def mixed : Option (List ModuleFiles) := do
  let f ← fileOf other "Middle"
  return pick [(runs, "Client"), (runs, "Base")] ++ [{ f with record := (← fileOf runs "Middle").record }]
#guard refusal (join (mixed.getD []) (pathToModName "Middle")) == some (.otherResult (pathToModName "Middle"))
#guard refusal (join (mixed.getD [])) == some (.otherChecked root (pathToModName "Middle"))

-- A core file that was made against another interface file.
private def staleCore : Option (List ModuleFiles) := do
  let f ← fileOf runs "Client"
  let r ← (decodeRecord f.record).toOption
  let record ← encodeRecord { r with imports := r.imports.map fun i => (i.1, .empty) }
  return pick [(runs, "Middle"), (runs, "Base")] ++ [{ f with record }]
#guard refusal (join (staleCore.getD [])) matches some (.otherInterface _ _)

-- A damaged file, or one of another kind. The error says which of the pairs it is in.
#guard joinFiles root ((pick [(runs, "Client")]) ++ (pick [(runs, "Base")]).map fun g => { g with checked := g.record })
  matches .error (.read 1 false (.wrongKind _))
#guard joinFiles root ((pick [(runs, "Client")]) ++ (pick [(runs, "Base")]).map fun g => { g with record := g.checked })
  matches .error (.read 1 true (.wrongKind _))

-- Checks with different bounds on recursion.
private def longer : List CheckRun := (runsOf (sources "id ax") 129).getD []
#guard refusal (join (pick [(runs, "Client"), (runs, "Middle"), (longer, "Base")])) ==
  some (.otherFuel (pathToModName "Base"))

/-! ## The assumptions of the theorem hold -/

private def sourceIn (l : List CheckRun) (m : ModName) : Option (List Char) :=
  (l.find? (·.core.module.name = m)).map (·.source)
private def coreIn (l : List CheckRun) (m : ModName) : Option CoreFile :=
  (l.find? (·.core.module.name = m)).map (·.core)

private def runHolds (l : List CheckRun) (r : CheckRun) : Bool :=
  (match parseSurfaceChars r.source with
    | .ok m => decide (sourceIn l m.name = some r.source)
    | .error _ => true) &&
  decide (coreIn l r.core.module.name = some r.core) &&
  match r.read.mapM checkedInput with
  | .ok supplied =>
      match checkModule r.fuel r.source r.core supplied with
      | .ok f => decide (f.checked = r.files.checked) && decide (f.record = r.files.record)
      | .error _ => false
  | .error _ => false

private def readBytes (l : List CheckRun) : List ByteArray :=
  (l.map (·.files)).map (·.checked) ++ l.flatMap fun r => r.files.checked :: r.read

private def holds (l : List CheckRun) : Bool :=
  l.all (runHolds l) &&
  (readBytes l).all fun a => (readBytes l).all fun b => decide (sha256 a = sha256 b → a = b)

/-- If the test `holds` passes, the assumptions of `joinFiles_sound` hold for the files that these
    runs wrote, whatever the root. -/
theorem holds_of_check {l : List CheckRun} (h : holds l = true) :
    (∀ g ∈ l.map (·.files), ∃ r ∈ l, r.files.record = g.record ∧ r.Accepted (sourceIn l) (coreIn l)) ∧
    NoCollision ((l.map (·.files)).map (·.checked) ++ l.flatMap fun r => r.files.checked :: r.read) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have := List.all_eq_true.mp h1 r hr
    unfold runHolds at this
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp this
    obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h3
    refine ⟨r, hr, rfl, ?_, of_decide_eq_true h6, ?_⟩
    · intro m hm
      rw [hm] at h5
      exact of_decide_eq_true h5
    · split at h4
      case h_2 => cases h4
      rename_i supplied hs
      split at h4
      case h_2 => cases h4
      rename_i f hf
      obtain ⟨h7, h8⟩ := Bool.and_eq_true_iff.mp h4
      refine ⟨supplied, fun u hu => ?_, hf.trans ?_⟩
      · obtain ⟨b, hb, hbu⟩ := except_mapM_mem hs u hu
        exact ⟨b, hb, hbu⟩
      · obtain ⟨a, b⟩ := f
        exact congrArg _ (by
          rw [show a = _ from of_decide_eq_true h7, show b = _ from of_decide_eq_true h8])
  · intro a ha b hb
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h2 a ha) b hb)

#guard runs.length == 4 && holds runs

end Feijoa.Surface.Tests.Join
