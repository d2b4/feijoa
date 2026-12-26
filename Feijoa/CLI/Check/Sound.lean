import Feijoa.CLI.Check.Defs
import Feijoa.Frontend.V2.Lower

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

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

/-- **Hint-assisted `V2` file-checking soundness.** No command calls
    `checkV2FilesWithHintsStrict`: a hint can choose the core term where `V2ModsMatch` leaves it
    free (issues #154, #225). The tests use it to hand the validator core modules that the
    elaborator would not produce.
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
