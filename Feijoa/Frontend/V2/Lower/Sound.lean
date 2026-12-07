import Feijoa.Frontend.Resolve.Check
import Feijoa.Frontend.V2.Lower.Defs
import Feijoa.Frontend.V2.Validate.Sound

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-- **End-to-End Certifying `V2` Validation Soundness (strictly `[propext, Quot.sound]`):**
    Composes `checkV2ModsMatches_sound` and `checkSModules_sound` so no untrusted elaborator,
    unifier, `match` compiler, or tactic can violate statement faithfulness, transparent-`def`
    body faithfulness, cubical typing (`SigWf`), or assumption tracking (`AssumptionsSound`). -/
theorem checkV2ValidatedModules_sound {fuel : Nat} {v2Mods : List V2Module} {v1Mods : List SModule}
    {env : V2MetaEnv} {report : CheckCharReport}
    (h : checkV2ValidatedModules fuel v2Mods v1Mods = .ok (env, report)) :
    V2ModsMatch [] v2Mods v1Mods env ∧
    report.modules = v1Mods ∧
    (report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls v1Mods ∧
     report.sig.len = report.decls.length) ∧
    (∀ cd ∈ report.decls,
      report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ v1Mods, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.sig ∧
    (AssumptionsSound report.sig report.ledger ∧
     ∀ cd ∈ report.decls, cd.assumptions = lookupAssumptions report.ledger cd.declId) := by
  unfold checkV2ValidatedModules at h
  obtain ⟨env1, hVal, h1⟩ := except_bind_ok h
  obtain ⟨rep1, hChk, h2⟩ := except_bind_ok h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  cases hV : checkV2ModsMatches (fuel + 512) [] v2Mods v1Mods with
  | error _ => rw [hV] at hVal; cases hVal
  | ok ev =>
      rw [hV] at hVal; simp only [Except.mapError, Except.ok.injEq] at hVal; subst hVal
      cases hC : checkSModules v1Mods fuel with
      | error _ => rw [hC] at hChk; cases hChk
      | ok rp =>
          rw [hC] at hChk; simp only [Except.mapError, Except.ok.injEq] at hChk; subst hChk
          exact ⟨checkV2ModsMatches_sound hV, checkSModules_sound hC⟩

/-- **End-to-End Constructive `V2` File-Checking Soundness (7 clauses, strictly `[propext, Quot.sound]`):**
    Whenever `checkV2CharModules files root fuel = .ok report`:
    1. Reachable `V2` module graph is finite, acyclic, and rooted at `root` (`V2ModuleGraphValid`).
    2. Every module in `report.v2Modules` parses from `files` (`ParsesV2CharSource`).
    3. Every declaration type skeleton AND every term-bodied transparent `def` body skeleton
       in `report.v2Modules` matches `report.v1Report.modules` (`V2ModsMatch`), with zero `?h` holes.
    4. Exact 1-to-1 declaration coverage (`allSourceDecls`) and `report.v1Report.sig.len = decls.length`.
    5. Every declaration satisfies `ElaboratesDecl` into `report.v1Report.sig`.
    6. Core cubical signature validity `Feijoa.Rules.SigWf report.v1Report.sig`.
    7. Sound transitive assumption ledger `AssumptionsSound`. -/
theorem checkV2CharModules_sound {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {report : CheckV2Report}
    (h : checkV2CharModules files root fuel = .ok report) :
    V2ModuleGraphValid files root report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
    V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) := by
  unfold checkV2CharModules at h
  obtain ⟨v2Mods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨v1Mods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadV2ModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadV2ModuleGraph_sound hLoad
      cases hC : checkV2ValidatedModules fuel loadedMods v1Mods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkV2ValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩

/-- **Hint-Assisted `V2` Cache-Revalidation Soundness (`V3`, ADR-16, strictly `[propext, Quot.sound]`):**
    Universally over ANY untrusted `hints : ModName → Option SModule` (including arbitrary
    corrupted or adversarially tampered disk caches), `checkV2CharModulesWithHints` guarantees
    the exact same 7 clauses as `checkV2CharModules_sound`. -/
theorem checkV2CharModulesWithHints_sound {files : ModName → Option (List Char)}
    {hints : ModName → Option SModule} {root : ModName}
    {fuel : Nat} {report : CheckV2Report}
    (h : checkV2CharModulesWithHints files hints root fuel = .ok report) :
    V2ModuleGraphValid files root report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
    V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) := by
  unfold checkV2CharModulesWithHints at h
  obtain ⟨v2Mods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨v1Mods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadV2ModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadV2ModuleGraph_sound hLoad
      cases hC : checkV2ValidatedModules fuel loadedMods v1Mods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkV2ValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩

theorem checkV2CharModulesWithHintsStrict_sound {files : ModName → Option (List Char)}
    {hints : ModName → Option SModule} {root : ModName}
    {fuel : Nat} {report : CheckV2Report}
    (h : checkV2CharModulesWithHintsStrict files hints root fuel = .ok report) :
    V2ModuleGraphValid files root report.v2Modules ∧
    (∀ m ∈ report.v2Modules, ∃ cs, files m.name = some cs ∧ ParsesV2CharSource cs m) ∧
    V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) := by
  unfold checkV2CharModulesWithHintsStrict at h
  obtain ⟨v2Mods, hLoadMap, h1⟩ := except_bind_ok h
  obtain ⟨v1Mods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hLoad : loadV2ModuleGraph (fuel + 64) files root with
  | error _ => rw [hLoad] at hLoadMap; cases hLoadMap
  | ok loadedMods =>
      rw [hLoad] at hLoadMap; simp only [Except.mapError, Except.ok.injEq] at hLoadMap; subst hLoadMap
      obtain ⟨hGraph, hParse⟩ := loadV2ModuleGraph_sound hLoad
      cases hC : checkV2ValidatedModules fuel loadedMods v1Mods with
      | error _ => rw [hC] at hCert; cases hCert
      | ok p =>
          rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
          obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkV2ValidatedModules_sound hC
          rw [← hModsEq] at hMatch hCov hElab
          exact ⟨hGraph, hParse, hMatch, hCov, hElab, hSig, hAssump⟩


end Feijoa.Frontend.V2
