import Feijoa.CLI.Check
import Feijoa.CLI.Trust.Defs

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel
open Feijoa.Frontend
open Feijoa.Frontend.V2

/-- Whenever the kernel accepts a declaration, assuming it gives the same state. -/
theorem assumeOneDecl_of_check {fuel : Nat} {curMod : ModName} {impMods : List ModName}
    {st st' : CheckState} {sd : SDecl}
    (h : checkOneDecl fuel curMod impMods st sd = .ok st') :
    assumeOneDecl curMod impMods st sd = .ok st' := by
  unfold checkOneDecl at h
  unfold assumeOneDecl
  rw [elabDecl_visibleSyms] at h ⊢
  split at h
  · cases h
  · rename_i hdup
    simp only [hdup, Bool.false_eq_true, ↓reduceIte]
    cases hE : elabDecl st.syms curMod impMods sd with
    | error e => simp [hE, Except.mapError, bind, Except.bind] at h
    | ok core =>
        simp only [hE, Except.mapError, bind, Except.bind] at h ⊢
        split at h
        · cases h
        · cases h
        · exact h

theorem assumeModDecls_of_check {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {st st' : CheckState} {sds : List SDecl},
      checkModDecls fuel curMod impMods st sds = .ok st' →
      assumeModDecls curMod impMods st sds = .ok st'
  | _, _, [], h => by simpa [checkModDecls, assumeModDecls] using h
  | _, _, sd :: rest, h => by
      simp only [checkModDecls] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      simp only [assumeModDecls, assumeOneDecl_of_check h1, bind, Except.bind]
      exact assumeModDecls_of_check h2

theorem checkModListTrusted_of_check {fuel : Nat} {trusted : ModName → Bool} :
    ∀ {st st' : CheckState} {ms : List SModule},
      checkModList fuel st ms = .ok st' → checkModListTrusted fuel trusted st ms = .ok st'
  | _, _, [], h => by simpa [checkModList, checkModListTrusted] using h
  | st, _, m :: rest, h => by
      simp only [checkModList] at h
      obtain ⟨st1, h1, h2⟩ := except_bind_ok h
      rw [checkModListTrusted]
      split
      · rw [assumeModDecls_of_check h1]
        exact checkModListTrusted_of_check h2
      · rw [h1]
        exact checkModListTrusted_of_check h2

theorem checkModListTrusted_untrusted {fuel : Nat} {trusted : ModName → Bool}
    (hNone : ∀ m, trusted m = false) :
    ∀ (st : CheckState) (ms : List SModule),
      checkModListTrusted fuel trusted st ms = checkModList fuel st ms
  | _, [] => by simp [checkModListTrusted, checkModList]
  | st, m :: rest => by
      simp only [checkModListTrusted, checkModList, hNone, Bool.false_eq_true, ↓reduceIte]
      cases checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls with
      | error e => rfl
      | ok st1 => exact checkModListTrusted_untrusted hNone st1 rest

theorem checkSModulesTrusted_of_check {fuel : Nat} {trusted : ModName → Bool}
    {mods : List SModule} {report : CheckCharReport}
    (h : checkSModules mods fuel = .ok report) :
    checkSModulesTrusted fuel trusted mods = .ok report := by
  unfold checkSModules at h
  obtain ⟨st, h1, h2⟩ := except_bind_ok h
  simp only [checkSModulesTrusted, checkModListTrusted_of_check h1, bind, Except.bind]
  exact h2

theorem checkSModulesTrusted_untrusted {fuel : Nat} {trusted : ModName → Bool}
    (hNone : ∀ m, trusted m = false) (mods : List SModule) :
    checkSModulesTrusted fuel trusted mods = checkSModules mods fuel := by
  simp only [checkSModulesTrusted, checkSModules, checkModListTrusted_untrusted hNone]

theorem assumeV2DeclsEnv_of_check {fuel : Nat} {curMod : ModName} {impSpecs : List V2ImportSpec} :
    ∀ {env env' : V2MetaEnv} {ds2 : List V2Decl} {ds1 : List SDecl},
      checkV2DeclsMatches fuel curMod impSpecs env ds2 ds1 = .ok env' →
      assumeV2DeclsEnv curMod impSpecs env ds2 ds1 = .ok env'
  | _, _, [], [], h => by simpa [checkV2DeclsMatches, assumeV2DeclsEnv] using h
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkV2DeclsMatches] at h
      obtain ⟨_, _, h2⟩ := except_bind_ok h
      simp only [assumeV2DeclsEnv]
      exact assumeV2DeclsEnv_of_check h2
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [checkV2DeclsMatches] at h

theorem assumeV2ModEnv_of_check {fuel : Nat} {env env' : V2MetaEnv} {m2 : V2Module} {m1 : SModule}
    (h : checkV2ModMatches fuel env m2 m1 = .ok env') : assumeV2ModEnv env m2 m1 = .ok env' := by
  unfold checkV2ModMatches at h
  unfold assumeV2ModEnv
  split at h
  · cases h
  · rename_i hHdr
    simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
    exact assumeV2DeclsEnv_of_check h

theorem checkV2ModsMatchesTrusted_of_check {fuel : Nat} {trusted : ModName → Bool} :
    ∀ {env env' : V2MetaEnv} {ms2 : List V2Module} {ms1 : List SModule},
      checkV2ModsMatches fuel env ms2 ms1 = .ok env' →
      checkV2ModsMatchesTrusted fuel trusted env ms2 ms1 = .ok env'
  | _, _, [], [], h => by simpa [checkV2ModsMatches, checkV2ModsMatchesTrusted] using h
  | env, _, m2 :: ms2, m1 :: ms1, h => by
      simp only [checkV2ModsMatches] at h
      obtain ⟨env1, h1, h2⟩ := except_bind_ok h
      rw [checkV2ModsMatchesTrusted]
      split
      · rw [assumeV2ModEnv_of_check h1]
        exact checkV2ModsMatchesTrusted_of_check h2
      · rw [h1]
        exact checkV2ModsMatchesTrusted_of_check h2
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp [checkV2ModsMatches] at h

theorem checkV2ModsMatchesTrusted_untrusted {fuel : Nat} {trusted : ModName → Bool}
    (hNone : ∀ m, trusted m = false) :
    ∀ (env : V2MetaEnv) (ms2 : List V2Module) (ms1 : List SModule),
      checkV2ModsMatchesTrusted fuel trusted env ms2 ms1 = checkV2ModsMatches fuel env ms2 ms1
  | _, [], [] => by simp [checkV2ModsMatchesTrusted, checkV2ModsMatches]
  | env, m2 :: ms2, m1 :: ms1 => by
      simp only [checkV2ModsMatchesTrusted, checkV2ModsMatches, hNone, Bool.false_eq_true,
        ↓reduceIte]
      cases checkV2ModMatches fuel env m2 m1 with
      | error e => rfl
      | ok env1 => exact checkV2ModsMatchesTrusted_untrusted hNone env1 ms2 ms1
  | _, [], _ :: _ | _, _ :: _, [] => by simp [checkV2ModsMatchesTrusted, checkV2ModsMatches]

theorem checkV2TrustedModules_of_validated {fuel : Nat} {trusted : ModName → Bool}
    {v2Mods : List V2Module} {v1Mods : List SModule} {r : V2MetaEnv × CheckCharReport}
    (h : checkV2ValidatedModules fuel v2Mods v1Mods = .ok r) :
    checkV2TrustedModules fuel trusted v2Mods v1Mods = .ok r := by
  unfold checkV2ValidatedModules at h
  obtain ⟨env, hV, h1⟩ := except_bind_ok h
  obtain ⟨rep, hC, h2⟩ := except_bind_ok h1
  cases hV' : checkV2ModsMatches (fuel + 512) [] v2Mods v1Mods with
  | error e => simp [hV', Except.mapError] at hV
  | ok env0 =>
      simp only [hV', Except.mapError, Except.ok.injEq] at hV
      subst hV
      cases hC' : checkSModules v1Mods fuel with
      | error e => simp [hC', Except.mapError] at hC
      | ok rep0 =>
          simp only [hC', Except.mapError, Except.ok.injEq] at hC
          subst hC
          simp only [checkV2TrustedModules, checkV2ModsMatchesTrusted_of_check hV',
            checkSModulesTrusted_of_check hC', Except.mapError, bind, Except.bind]
          exact h2

theorem checkV2TrustedModules_untrusted {fuel : Nat} {trusted : ModName → Bool}
    (hNone : ∀ m, trusted m = false) (v2Mods : List V2Module) (v1Mods : List SModule) :
    checkV2TrustedModules fuel trusted v2Mods v1Mods =
      checkV2ValidatedModules fuel v2Mods v1Mods := by
  simp only [checkV2TrustedModules, checkV2ValidatedModules,
    checkV2ModsMatchesTrusted_untrusted hNone, checkSModulesTrusted_untrusted hNone]

theorem checkV2CharModulesTrusted_agrees {files : ModName → Option (List Char)}
    {hints : ModName → Option SModule} {trusted : ModName → Bool} {root : ModName} {fuel : Nat}
    {report : CheckV2Report}
    (h : checkV2CharModulesWithHintsStrict files hints root fuel = .ok report) :
    checkV2CharModulesTrusted files hints trusted root fuel = .ok report := by
  unfold checkV2CharModulesWithHintsStrict at h
  unfold checkV2CharModulesTrusted
  cases hL : loadV2ModuleGraph (fuel + 64) files root with
  | error e => simp [hL, Except.mapError, bind, Except.bind] at h
  | ok v2Mods =>
      simp only [hL, Except.mapError, bind, Except.bind] at h ⊢
      cases hE : elabV2ModulesWithHintsStrict fuel hints v2Mods with
      | error e => simp [hE] at h
      | ok v1Mods =>
          simp only [hE] at h ⊢
          cases hC : checkV2ValidatedModules fuel v2Mods v1Mods with
          | error e => simp [hC] at h
          | ok r =>
              simp only [hC] at h
              simp only [checkV2TrustedModules_of_validated hC]
              exact h

theorem checkV2CharModulesTrusted_untrusted {files : ModName → Option (List Char)}
    {hints : ModName → Option SModule} {trusted : ModName → Bool} {root : ModName} {fuel : Nat}
    (hNone : ∀ m, trusted m = false) :
    checkV2CharModulesTrusted files hints trusted root fuel =
      checkV2CharModulesWithHintsStrict files hints root fuel := by
  simp only [checkV2CharModulesTrusted, checkV2CharModulesWithHintsStrict,
    checkV2TrustedModules_untrusted hNone]

/-- **Trusting adds nothing to an accepting hint-assisted check.** Whenever the hint-assisted
    checker accepts the input with the same hints (so `checkV2FilesWithHintsStrict_sound` holds of
    `report`), the trusted checker returns the same report, whatever it trusts. It says nothing when
    that checker would reject: that gap is what `--trust-cache` trusts (ADR-16). -/
theorem checkV2FilesTrusted_agrees {files : ModulePath → Option String}
    {hints : ModName → Option SModule} {trusted : ModName → Bool} {root : ModulePath}
    {fuel : Nat}
    {report : V2.CheckV2Report}
    (h : checkV2FilesWithHintsStrict files hints root fuel = .ok report) :
    checkV2FilesTrusted files hints trusted root fuel = .ok report :=
  checkV2CharModulesTrusted_agrees h

/-- **With nothing trusted, the trusted checker is the verified checker.** -/
theorem checkV2FilesTrusted_untrusted {files : ModulePath → Option String}
    {hints : ModName → Option SModule} {trusted : ModName → Bool} {root : ModulePath}
    {fuel : Nat}
    (hNone : ∀ m, trusted m = false) :
    checkV2FilesTrusted files hints trusted root fuel =
      checkV2FilesWithHintsStrict files hints root fuel :=
  checkV2CharModulesTrusted_untrusted hNone


end Feijoa.CLI
