import Feijoa.CLI.Diagnostics

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-!
# Pure Top-Level File Checker & `checkFiles_sound` (`Feijoa/CLI/Check.lean`)

Wraps `Feijoa.Frontend.checkCharModules` with a `String`-keyed file map
(`ModulePath → Option String`), providing the exact top-level pure entry point
and 6-clause soundness theorem specified in `docs/design/correctness.md`:

- `checkFiles`
- `checkFiles_sound`
- `checkFiles_syms_sound`

Note (ADR-05): Any Lean `4.36.0` UTF-8 `String.toList` `Classical.choice`
dependency stays isolated here at the `String` CLI boundary; the underlying
character-stream checker (`Feijoa.Frontend.checkCharModules_sound`) remains
strictly within `[propext, Quot.sound]`.
-/

/-- Dot-separated module identifier string, e.g. `"Examples.NatAdd"`. -/
abbrev ModulePath := String

/-- Convert a dot-separated `ModulePath` to a structured `ModName`. -/
def pathToModName (p : ModulePath) : ModName :=
  (p.splitOn ".").map String.toList

/-- Convert a structured `ModName` back to its canonical dot-separated `ModulePath`. -/
def modNameToPath (m : ModName) : ModulePath :=
  modNameToString m

/-- Lift a `String`-valued immutable file map to a `List Char`-valued module map. -/
def filesToCharMap (files : ModulePath → Option String) : ModName → Option (List Char) :=
  fun m => (files (modNameToPath m)).map String.toList

/-- Pure top-level multi-file checker for Fragment `F1` (`V1` annotated `.fj`). -/
def checkFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except FrontErr CheckCharReport :=
  checkCharModules (filesToCharMap files) (pathToModName root) fuel

/-- **Top-Level 6-Clause File-Checking Soundness Theorem (`docs/design/correctness.md`):**
    Whenever `checkFiles files root fuel = .ok report`:
    1. Reachable module graph is finite, acyclic, and complete in `files`.
    2. Every reachable module's exact `String` source in `files` parses cleanly (`ParsesCharSource`).
    3. Every source declaration in every reachable module appears in `report.decls`
       in exact topological and declaration order (no silently skipped declarations),
       and `report.sig.len = report.decls.length`.
    4. Every declaration satisfies `ElaboratesDecl` for both type and body (statement
       faithfulness) and is stored at `report.sig.lookup cd.declId = some cd.core`.
    5. The resulting global signature is derivable in `Feijoa.Rules.SigWf`.
    6. Every declaration's reported transitive assumption list is sound (`AssumptionsSound`). -/
theorem checkFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkFiles files root fuel = .ok report) :
    ModuleGraphValid (filesToCharMap files) (pathToModName root) report.modules ∧
    (∀ m ∈ report.modules, ∃ src, files (modNameToPath m.name) = some src ∧
      ParsesCharSource src.toList m) ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.modules ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  have hCore := checkCharModules_sound h
  obtain ⟨hGraph, hParse, hCov, hElab, hSig, hAssump⟩ := hCore
  refine ⟨hGraph, ?_, hCov, hElab, hSig, hAssump⟩
  intro m hm
  obtain ⟨cs, hMap, hP⟩ := hParse m hm
  unfold filesToCharMap at hMap
  cases hF : files (modNameToPath m.name) with
  | none => rw [hF] at hMap; cases hMap
  | some src =>
      rw [hF] at hMap
      simp only [Option.map_some, Option.some.injEq] at hMap
      subst hMap
      exact ⟨src, rfl, hP⟩

/-- Symbol table uniqueness and signature correspondence for `checkFiles`. -/
theorem checkFiles_syms_sound
    {files : ModulePath → Option String} {root : ModulePath} {fuel : Nat}
    {report : CheckCharReport}
    (h : checkFiles files root fuel = .ok report) :
    (∀ e1 ∈ report.syms, ∀ e2 ∈ report.syms, e1.mod = e2.mod → e1.name = e2.name → e1 = e2) ∧
    (∀ e ∈ report.syms, ∃ cd ∈ report.decls,
      cd.mod = e.mod ∧ cd.source.name = e.name ∧ cd.declId = e.declId ∧
      cd.source.kind = e.kind ∧ report.sig.lookup e.declId = some cd.core) :=
  checkCharModules_syms_sound h

/-- Pure top-level multi-file certifying checker for `V2` ergonomic `.fj` modules. -/
def checkV2Files (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModules (filesToCharMap files) (pathToModName root) fuel

/-- Pure top-level hint-assisted `V2` checker (skipping `V2` elaboration on valid cached
    canonical `V1` hints while ALWAYS re-running verified `Validate.lean` + `Kernel`). -/
def checkV2FilesWithHints (files : ModulePath → Option String)
    (hints : ModName → Option SModule) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModulesWithHints (filesToCharMap files) hints (pathToModName root) fuel

/-- Strict hint-assisted `V2` checker (surfaces tampered hints directly via `Validate.lean`). -/
def checkV2FilesWithHintsStrict (files : ModulePath → Option String)
    (hints : ModName → Option SModule) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  V2.checkV2CharModulesWithHintsStrict (filesToCharMap files) hints (pathToModName root) fuel

/-- Pure top-level goal inspector for `feijoa check --goals` (non-certifying inspection pass). -/
def inspectV2FileGoals (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr (List V2.DisplayGoal) :=
  V2.inspectV2CharGoals (filesToCharMap files) (pathToModName root) fuel

/-- **Top-Level Certifying `V2` File-Checking Soundness Theorem (7 clauses, ADR-15, ADR-05):**
    Whenever `checkV2Files files root fuel = .ok report`:
    1. Reachable `V2` module graph is finite, acyclic, and rooted at `root` (`V2ModuleGraphValid`).
    2. Every module in `report.v2Modules` parses from its exact `String` source in `files` (`ParsesV2CharSource`).
    3. Every declaration type skeleton AND every term-bodied transparent `def` body skeleton
       in `report.v2Modules` matches `report.v1Report.modules` (`V2ModsMatch`), with zero `?h` holes.
    4. Exact 1-to-1 declaration coverage (`allSourceDecls`) and `report.v1Report.sig.len = decls.length`.
    5. Every declaration satisfies `ElaboratesDecl` into `report.v1Report.sig`.
    6. Core cubical signature validity `Feijoa.Rules.SigWf report.v1Report.sig`.
    7. Sound transitive assumption ledger `AssumptionsSound`. -/
theorem checkV2Files_sound
    {files : ModulePath → Option String} {root : ModulePath} {fuel : Nat}
    {report : V2.CheckV2Report}
    (h : checkV2Files files root fuel = .ok report) :
    V2.V2ModuleGraphValid (filesToCharMap files) (pathToModName root) report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ src, files (modNameToPath m.name) = some src ∧
      V2.ParsesV2CharSource src.toList m) ∧
    V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) := by
  obtain ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩ := V2.checkV2CharModules_sound h
  refine ⟨hGraph, ?_, hMatch, hCov, hElab, hSig, hAssump⟩
  intro m hm
  obtain ⟨cs, hMap, hP⟩ := hParse m hm
  unfold filesToCharMap at hMap
  cases hF : files (modNameToPath m.name) with
  | none => rw [hF] at hMap; cases hMap
  | some src =>
      rw [hF] at hMap
      simp only [Option.map_some, Option.some.injEq] at hMap
      subst hMap
      exact ⟨src, rfl, hP⟩

/-- **Hint-assisted `V2` file-checking soundness.** `feijoa check --cache-dir` called
    `checkV2FilesWithHintsStrict` until 2026-12-04; it now runs `checkV2Files`, because a hint can
    choose the `V1` term where `V2ModsMatch` leaves it free (issues #154, #225).
    Whatever the (untrusted) hints are, an accepted run establishes the same seven clauses as
    `checkV2Files_sound`, stated over the character view `filesToCharMap files` of the caller's
    files so the theorem stays within `[propext, Quot.sound]` (ADR-05). -/
theorem checkV2FilesWithHintsStrict_sound
    {files : ModulePath → Option String} {hints : ModName → Option SModule}
    {root : ModulePath} {fuel : Nat} {report : V2.CheckV2Report}
    (h : checkV2FilesWithHintsStrict files hints root fuel = .ok report) :
    V2.V2ModuleGraphValid (filesToCharMap files) (pathToModName root) report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, filesToCharMap files m.name = some cs ∧
      V2.ParsesV2CharSource cs m) ∧
    V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) :=
  V2.checkV2CharModulesWithHintsStrict_sound h

end Feijoa.CLI
