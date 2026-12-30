import Feijoa.Frontend.Resolve.Check
import Feijoa.Frontend.Surface.Lower.Defs
import Feijoa.Frontend.Surface.Validate.Decls

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-- **End-to-End Surface Validation Soundness (strictly `[propext, Quot.sound]`):**
    Composes `checkSurfaceModsMatches_sound` and `checkCoreModules_sound` so no untrusted elaborator,
    unifier, `match` compiler, or tactic can violate statement faithfulness, transparent-`def`
    body faithfulness, cubical typing (`SigWf`), or assumption tracking (`AssumptionsSound`). -/
theorem checkSurfaceValidatedModules_sound {fuel : Nat} {surfaceMods : List SurfaceModule} {coreMods : List CoreModule}
    {env : SurfaceMetaEnv} {report : CheckCharReport}
    (h : checkSurfaceValidatedModules fuel surfaceMods coreMods = .ok (env, report)) :
    SurfaceModsMatch [] surfaceMods coreMods env ∧
    report.modules = coreMods ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls coreMods ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ coreMods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkSurfaceValidatedModules at h
  obtain ⟨env1, hVal, h1⟩ := except_bind_ok h
  obtain ⟨rep1, hChk, h2⟩ := except_bind_ok h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases hV : checkSurfaceModsMatches (fuel + 512) [] surfaceMods coreMods with
  | error _ => rw [hV] at hVal; cases hVal
  | ok ev =>
      rw [hV] at hVal; simp only [Except.mapError, Except.ok.injEq] at hVal; subst hVal
      cases hC : checkCoreModules coreMods fuel with
      | error _ => rw [hC] at hChk; cases hChk
      | ok rp =>
          rw [hC] at hChk; simp only [Except.mapError, Except.ok.injEq] at hChk; subst hChk
          exact ⟨checkSurfaceModsMatches_sound hV, checkCoreModules_sound hC⟩

/-- **End-to-End Constructive Surface File-Checking Soundness (7 clauses, strictly `[propext, Quot.sound]`):**
    Whenever `checkSurfaceCharModules files root fuel = .ok report`:
    1. Reachable surface module graph is finite, acyclic, and rooted at `root` (`SurfaceModuleGraphValid`).
    2. Every module in `report.surfaceModules` parses from `files` (`ParsesSurfaceCharSource`).
    3. Every declaration type skeleton AND every term-bodied transparent `def` body skeleton
       in `report.surfaceModules` matches `report.coreReport.modules` (`SurfaceModsMatch`), with zero `?h` holes.
    4. Exact 1-to-1 declaration coverage (`allSourceDecls`) and `report.coreReport.sig.len = decls.length`.
    5. Every declaration satisfies `ElaboratesDecl` into `report.coreReport.sig`.
    6. Core cubical signature validity `Feijoa.Rules.SigWf report.coreReport.sig`.
    7. Sound transitive assumption ledger `AssumptionsSound`. -/
theorem checkSurfaceCharModules_sound {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {report : CheckSurfaceReport}
    (h : checkSurfaceCharModules files root fuel = .ok report) :
    SurfaceModuleGraphValid files root report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId) := by
  unfold checkSurfaceCharModules at h
  obtain ⟨surfaceMods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨coreMods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadSurfaceModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadSurfaceModuleGraph_sound hLoad
      cases hC : checkSurfaceValidatedModules fuel loadedMods coreMods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkSurfaceValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩

/-- **Hint-Assisted Surface Revalidation Soundness (ADR-16, strictly `[propext, Quot.sound]`):**
    Universally over ANY untrusted `hints : ModName → Option CoreModule` (including arbitrary
    corrupted or adversarially tampered ones), `checkSurfaceCharModulesWithHints` guarantees
    the exact same 7 clauses as `checkSurfaceCharModules_sound`. -/
theorem checkSurfaceCharModulesWithHints_sound {files : ModName → Option (List Char)}
    {hints : ModName → Option CoreModule} {root : ModName}
    {fuel : Nat} {report : CheckSurfaceReport}
    (h : checkSurfaceCharModulesWithHints files hints root fuel = .ok report) :
    SurfaceModuleGraphValid files root report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId) := by
  unfold checkSurfaceCharModulesWithHints at h
  obtain ⟨surfaceMods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨coreMods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadSurfaceModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadSurfaceModuleGraph_sound hLoad
      cases hC : checkSurfaceValidatedModules fuel loadedMods coreMods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkSurfaceValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩

theorem checkSurfaceCharModulesWithHintsStrict_sound {files : ModName → Option (List Char)}
    {hints : ModName → Option CoreModule} {root : ModName}
    {fuel : Nat} {report : CheckSurfaceReport}
    (h : checkSurfaceCharModulesWithHintsStrict files hints root fuel = .ok report) :
    SurfaceModuleGraphValid files root report.surfaceModules ∧
    (∀ m ∈ report.surfaceModules, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    SurfaceModsMatch [] report.surfaceModules report.coreReport.modules report.metaEnv ∧
    (report.coreReport.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.coreReport.modules ∧
     report.coreReport.sig.len = report.coreReport.decls.length) ∧
    (∀ cd ∈ report.coreReport.decls,
      report.coreReport.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.coreReport.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.coreReport.sig ∧
    (AssumptionsSound report.coreReport.sig report.coreReport.ledger ∧
     ∀ cd ∈ report.coreReport.decls, cd.assumptions = lookupAssumptions report.coreReport.ledger cd.declId) := by
  unfold checkSurfaceCharModulesWithHintsStrict at h
  obtain ⟨surfaceMods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨coreMods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadSurfaceModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadSurfaceModuleGraph_sound hLoad
      cases hC : checkSurfaceValidatedModules fuel loadedMods coreMods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkSurfaceValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩


end Feijoa.Frontend.Surface
