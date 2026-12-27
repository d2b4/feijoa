import Feijoa.CLI.Check.Defs
import Feijoa.Frontend.V2.Lower

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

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

/-- **Top-Level Validated `V2` File-Checking Soundness Theorem (7 clauses, ADR-15, ADR-05):**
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

private theorem core_of_mapM {core : ModName → Option SModule} :
    ∀ {env env' : V2.V2MetaEnv} {sources : List V2.V2Module} {cores : List SModule},
      V2.V2ModsMatch env sources cores env' →
      sources.mapM (fun m => coreFor core m.name) = .ok cores → ∀ c ∈ cores, core c.name = some c
  | _, _, _, _, .nil, _ => nofun
  | _, _, _, _, .cons (m1 := c) hm hrest, h => by
      rw [List.mapM_cons] at h
      obtain ⟨c', hhead, h⟩ := except_bind_ok h
      obtain ⟨cs', htail, h⟩ := except_bind_ok h
      cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · unfold coreFor at hhead
        split at hhead
        · rename_i hc
          cases hhead
          rw [← hm.1]
          exact hc
        · cases hhead
      · exact core_of_mapM hrest htail x hx

/-- **Soundness of the check that reads core files.** Whatever `core` holds, an accepted run
    establishes the seven clauses of `V2.checkV2CharModules_sound`, and the core that it checked is
    the one given. -/
theorem checkFilesFromCore_sound
    {files : ModName → Option (List Char)} {core : ModName → Option SModule}
    {root : ModName} {fuel : Nat} {report : V2.CheckV2Report}
    (h : checkFilesFromCore files core root fuel = .ok report) :
    V2.V2ModuleGraphValid files root report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ V2.ParsesV2CharSource cs m) ∧
    V2.V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) ∧
    (∀ c ∈ report.v1Report.modules, core c.name = some c) := by
  unfold checkFilesFromCore at h
  obtain ⟨sources, hLoad, h1⟩ := except_bind_ok h
  obtain ⟨cores, hCores, h2⟩ := except_bind_ok h1
  obtain ⟨⟨env, rep⟩, hCert, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq] at h3
  subst h3
  obtain ⟨hGraph, hParse⟩ := V2.loadV2ModuleGraph_sound (except_mapError_ok hLoad)
  obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ :=
    V2.checkV2ValidatedModules_sound (except_mapError_ok hCert)
  have hGiven := core_of_mapM hMatch hCores
  rw [← hModsEq] at hMatch hCov hElab hGiven
  exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump, hGiven⟩

private theorem mapM_core_of_match {core : ModName → Option SModule} :
    ∀ {env env' : V2.V2MetaEnv} {sources : List V2.V2Module} {cores : List SModule},
      V2.V2ModsMatch env sources cores env' → (∀ c ∈ cores, core c.name = some c) →
      sources.mapM (fun m => coreFor core m.name) = .ok cores
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons (m1 := c) hm hrest, hc => by
      have hhead := hc c (List.mem_cons_self ..)
      have htail := mapM_core_of_match hrest fun c' h => hc c' (List.mem_cons_of_mem _ h)
      rw [List.mapM_cons, htail, coreFor, hm.1, hhead]
      rfl

/-- **The check that reads core files agrees with a plain one.** If a check from source accepts, and
    `core` holds the core that it checked, then the check that reads `core` gives the same report. -/
theorem checkFilesFromCore_agrees
    {files : ModName → Option (List Char)} {core : ModName → Option SModule}
    {root : ModName} {fuel : Nat} {report : V2.CheckV2Report}
    (h : V2.checkV2CharModules files root fuel = .ok report)
    (hCore : ∀ c ∈ report.v1Report.modules, core c.name = some c) :
    checkFilesFromCore files core root fuel = .ok report := by
  unfold V2.checkV2CharModules at h
  obtain ⟨sources, hLoad, h1⟩ := except_bind_ok h
  obtain ⟨cores, _, h2⟩ := except_bind_ok h1
  obtain ⟨⟨env, rep⟩, hCert, h3⟩ := except_bind_ok h2
  simp only [Except.ok.injEq] at h3
  subst h3
  have hLoad' := except_mapError_ok hLoad
  have hCert' := except_mapError_ok hCert
  obtain ⟨hMatch, hModsEq, _⟩ := V2.checkV2ValidatedModules_sound hCert'
  have hCores := mapM_core_of_match hMatch (hModsEq ▸ hCore)
  simp [checkFilesFromCore, hLoad', hCores, hCert', Except.mapError, bind, Except.bind]


end Feijoa.CLI
