import Feijoa.CLI.Check.Defs
import Feijoa.Frontend.Surface.Lower

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Frontend.ObjectFile (CoreFile)

/-- **Top-Level Validated Surface File-Checking Soundness Theorem (7 clauses, ADR-15, ADR-05):**
    Whenever `checkSurfaceFiles files root fuel = .ok report`:
    1. Reachable surface module graph is finite, acyclic, and rooted at `root` (`SurfaceModuleGraphValid`).
    2. Every module in `report.surfaceModules` parses from its exact `String` source in `files` (`ParsesSurfaceCharSource`).
    3. Every declaration type skeleton AND every term-bodied transparent `def` body skeleton
       in `report.surfaceModules` matches `report.coreReport.modules` (`SurfaceModsMatch`), with zero `?h` holes.
    4. Exact 1-to-1 declaration coverage (`allSourceDecls`) and `report.coreReport.sig.len = decls.length`.
    5. Every declaration satisfies `ElaboratesDecl` into `report.coreReport.sig`.
    6. Core cubical signature validity `Feijoa.Rules.SigWf report.coreReport.sig`.
    7. Sound transitive assumption ledger `AssumptionsSound`. -/
theorem checkSurfaceFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {fuel : Nat}
    {report : Surface.CheckSurfaceReport}
    (h : checkSurfaceFiles files root fuel = .ok report) :
    Surface.SurfaceModuleGraphValid (filesToCharMap files) (pathToModName root) report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ src, files (modNameToPath m.name) = some src ∧
      Surface.ParsesSurfaceCharSource src.toList m) ∧
    Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId) := by
  obtain ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩ := Surface.checkSurfaceCharModules_sound h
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

private theorem coreFor_ok {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {m : ModName} {c : CoreModule} (h : coreFor files core m = .ok c) :
    ∃ f, core m = some f ∧ f.module = c ∧ CoreCurrent files core m f := by
  unfold coreFor at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · rename_i hcur
      cases h
      exact ⟨f, hf, rfl, hcur⟩
    · split at h <;> cases h

private theorem core_of_mapM {files : ModName → Option (List Char)}
    {core : ModName → Option CoreFile} :
    ∀ {env env' : Surface.SurfaceMetaEnv} {sources : List Surface.SurfaceModule} {cores : List CoreModule},
      Surface.SurfaceModsMatch env sources cores env' →
      sources.mapM (fun m => coreFor files core m.name) = .ok cores →
      ∀ c ∈ cores, ∃ f, core c.name = some f ∧ f.module = c ∧ CoreCurrent files core c.name f
  | _, _, _, _, .nil, _ => nofun
  | _, _, _, _, .cons (m1 := c) hm hrest, h => by
      rw [List.mapM_cons] at h
      obtain ⟨c', hhead, h⟩ := except_bind_ok h
      obtain ⟨cs', htail, h⟩ := except_bind_ok h
      cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← hm.1]
        exact coreFor_ok hhead
      · exact core_of_mapM hrest htail x hx

/-- **Soundness of the check that reads core files.** Whatever `core` holds, an accepted run
    establishes the seven clauses of `Surface.checkSurfaceCharModules_sound`. The core that it checked is the
    one given, and every core file is up to date: its digests are those of the source in `files` and
    of the interface files that its imports' core files were written with. -/
theorem checkFilesFromCore_sound
    {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {root : ModName} {fuel : Nat} {report : Surface.CheckSurfaceReport}
    (h : checkFilesFromCore files core root fuel = .ok report) :
    Surface.SurfaceModuleGraphValid files root report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ Surface.ParsesSurfaceCharSource cs m) ∧
    Surface.SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId) ∧
    (∀ c ∈ report.coreReport.modules,
      ∃ f, core c.name = some f ∧ f.module = c ∧ CoreCurrent files core c.name f) := by
  unfold checkFilesFromCore at h
  obtain ⟨sources, hLoad, h1⟩ := except_bind_ok h
  obtain ⟨cores, hCores, h2⟩ := except_bind_ok h1
  obtain ⟨⟨env, rep⟩, hCert, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq] at h3
  subst h3
  obtain ⟨hGraph, hParse⟩ := Surface.loadSurfaceModuleGraph_sound (except_mapError_ok hLoad)
  obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ :=
    Surface.checkSurfaceValidatedModules_sound (except_mapError_ok hCert)
  have hGiven := core_of_mapM hMatch hCores
  rw [← hModsEq] at hMatch hCov hElab hGiven
  exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump, hGiven⟩

private theorem mapM_core_of_match {files : ModName → Option (List Char)}
    {core : ModName → Option CoreFile} :
    ∀ {env env' : Surface.SurfaceMetaEnv} {sources : List Surface.SurfaceModule} {cores : List CoreModule},
      Surface.SurfaceModsMatch env sources cores env' →
      (∀ c ∈ cores, ∃ f, core c.name = some f ∧ f.module = c ∧ CoreCurrent files core c.name f) →
      sources.mapM (fun m => coreFor files core m.name) = .ok cores
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons (m1 := c) hm hrest, hc => by
      obtain ⟨f, hf, hmod, hcur⟩ := hc c (List.mem_cons_self ..)
      have htail := mapM_core_of_match hrest fun c' h => hc c' (List.mem_cons_of_mem _ h)
      rw [List.mapM_cons, htail, coreFor, hm.1, hf]
      simp only [hcur, ite_true, hmod]
      rfl

/-- **The check that reads core files agrees with a plain one.** If a check from source accepts, and
    `core` holds the core that it checked in files that are up to date, then the check that reads
    `core` gives the same report. -/
theorem checkFilesFromCore_agrees
    {files : ModName → Option (List Char)} {core : ModName → Option CoreFile}
    {root : ModName} {fuel : Nat} {report : Surface.CheckSurfaceReport}
    (h : Surface.checkSurfaceCharModules files root fuel = .ok report)
    (hCore : ∀ c ∈ report.coreReport.modules,
      ∃ f, core c.name = some f ∧ f.module = c ∧ CoreCurrent files core c.name f) :
    checkFilesFromCore files core root fuel = .ok report := by
  unfold Surface.checkSurfaceCharModules at h
  obtain ⟨sources, hLoad, h1⟩ := except_bind_ok h
  obtain ⟨cores, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨env, rep⟩, hCert, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq] at h3
  subst h3
  have hLoad' := except_mapError_ok hLoad
  have hCert' := except_mapError_ok hCert
  obtain ⟨hMatch, hModsEq, _⟩ := Surface.checkSurfaceValidatedModules_sound hCert'
  have hCores := mapM_core_of_match hMatch (hModsEq ▸ hCore)
  simp [checkFilesFromCore, hLoad', hCores, hCert', Except.mapError, bind, Except.bind]


end Feijoa.CLI
