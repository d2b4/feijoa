import Feijoa.CLI.Check

/-!
# Trusted Cache Checking (`Feijoa.CLI.Trust`, `feijoa check --trust-cache`)

`feijoa check --cache-dir DIR --trust-cache` counts a module as checked when its `.fjc` object
matches the module's SHA-256 key (issue #57, step 2). For such a **trusted** module this file
skips the two verified checks that every other path runs:

- the validator (`checkV2ModMatches`), whose environment entries are rebuilt from the module's
  `V2` declarations instead (`assumeV2ModEnv`);
- the kernel (`checkDecl`), whose state update is applied without the check
  (`assumeOneDecl`, which still resolves names and records assumptions exactly as
  `checkOneDecl` does).

Every other module is validated and kernel-checked as usual, in the same order, from the state
the trusted modules leave.

**What is proved, and what is not.** There is no soundness theorem for this checker: a trusted
module is not checked, so whatever its object holds is accepted. What is proved is that skipping
is the only difference:
- `checkV2FilesTrusted_agrees`: whenever the hint-assisted checker (`checkV2FilesWithHintsStrict`,
  covered by `checkV2FilesWithHintsStrict_sound`) accepts the same input and hints, the trusted
  checker returns exactly the same report, whatever is trusted;
- `checkV2FilesTrusted_untrusted`: with nothing trusted, it *is* the hint-assisted checker.

`Main.lean` passes hints only for the trusted modules, so every other module is elaborated from its
source (issues #154, #225).

So the assumption a trusted run adds is that the validator and kernel calls it skipped would have
succeeded. Each trusted object records an earlier full check by this same binary of the same
source, imports and `--fuel` (the key covers all four), so this holds unless the checker would
judge the module differently in the current import graph, or there is a bug. This is the trust
model of Lean's `.olean` files. ADR-16 records the decision and its limits.
-/

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel
open Feijoa.Frontend
open Feijoa.Frontend.V2

/-! ## 1. Kernel State Without the Kernel -/

/-- `checkOneDecl` without `checkDecl`: refuses a duplicate name and resolves the declaration as
    usual, then records it as if the kernel had accepted it. -/
def assumeOneDecl (curMod : ModName) (impMods : List ModName)
    (st : CheckState) (sd : SDecl) : Except FrontErr CheckState :=
  if hasDecl st.syms curMod sd.name then
    .error (.duplicateDecl sd.span curMod sd.name)
  else do
    let coreDecl ← (elabDecl st.syms curMod impMods sd).mapError (.inModule curMod)
    let c := st.sig.len
    let assumps := computeDeclAssumps st.ledger c coreDecl
    let cd : CheckedDecl := {
      mod := curMod
      source := sd
      declId := c
      core := coreDecl
      symsBefore := st.syms
      impMods := impMods
      assumptions := assumps
    }
    let entry : SymEntry := {
      mod := curMod
      name := sd.name
      declId := c
      kind := sd.kind
    }
    .ok {
      revDecls := cd :: st.revDecls
      syms := entry :: st.syms
      sig := st.sig.snoc coreDecl
      ledger := (c, assumps) :: st.ledger
    }

/-- Whenever the kernel accepts a declaration, assuming it gives the same state. -/
theorem assumeOneDecl_of_check {fuel : Nat} {curMod : ModName} {impMods : List ModName}
    {st st' : CheckState} {sd : SDecl}
    (h : checkOneDecl fuel curMod impMods st sd = .ok st') :
    assumeOneDecl curMod impMods st sd = .ok st' := by
  unfold checkOneDecl at h
  unfold assumeOneDecl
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

/-- `checkModDecls` with every declaration assumed. -/
def assumeModDecls (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← assumeOneDecl curMod impMods st sd
      assumeModDecls curMod impMods st' rest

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

/-- `checkModList`, except that every module `trusted` names is assumed rather than checked. -/
def checkModListTrusted (fuel : Nat) (trusted : ModName → Bool) :
    CheckState → List SModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ←
        if trusted m.name then assumeModDecls m.name (m.imports.map Prod.snd) st m.decls
        else checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModListTrusted fuel trusted st' rest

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

/-- `checkSModules` with trusted modules assumed. -/
def checkSModulesTrusted (fuel : Nat) (trusted : ModName → Bool) (mods : List SModule) :
    Except FrontErr CheckCharReport := do
  let st ← checkModListTrusted fuel trusted initCheckState mods
  .ok (reportOfCheckState mods st)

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

/-! ## 2. Validator Environment Without the Validator -/

/-- `checkV2DeclsMatches` without `checkV2DeclMatches`: extends the environment with each
    declaration's binder modes, level arity and structure metadata, exactly as the validator does
    after a successful match. -/
def assumeV2DeclsEnv (curMod : ModName) (impSpecs : List V2ImportSpec) :
    V2MetaEnv → List V2Decl → List SDecl → Except V2ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, d2 :: ds2, _ :: ds1 =>
      assumeV2DeclsEnv curMod impSpecs
        ({ mod := curMod, name := d2.name, modes := declModes d2,
           levelArity := d2.levelParams.length,
           structMeta? :=
             d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs) } :: env)
        ds2 ds1
  | _, _, _ => .error (.declCountMismatch curMod)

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

/-- `checkV2ModMatches` without the declaration matches: the module header must still agree. -/
def assumeV2ModEnv (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) : Except V2ValErr V2MetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error (.moduleHeaderMismatch m2.name)
  else
    assumeV2DeclsEnv m2.name m2.effectiveImportSpecs env m2.decls m1.decls

theorem assumeV2ModEnv_of_check {fuel : Nat} {env env' : V2MetaEnv} {m2 : V2Module} {m1 : SModule}
    (h : checkV2ModMatches fuel env m2 m1 = .ok env') : assumeV2ModEnv env m2 m1 = .ok env' := by
  unfold checkV2ModMatches at h
  unfold assumeV2ModEnv
  split at h
  · cases h
  · rename_i hHdr
    simp only [hHdr, Bool.false_eq_true, ↓reduceIte]
    exact assumeV2DeclsEnv_of_check h

/-- `checkV2ModsMatches`, except that every module `trusted` names is assumed. -/
def checkV2ModsMatchesTrusted (fuel : Nat) (trusted : ModName → Bool) :
    V2MetaEnv → List V2Module → List SModule → Except V2ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, m2 :: ms2, m1 :: ms1 => do
      let env1 ←
        if trusted m2.name then assumeV2ModEnv env m2 m1 else checkV2ModMatches fuel env m2 m1
      checkV2ModsMatchesTrusted fuel trusted env1 ms2 ms1
  | _, _, _ => .error .moduleCountMismatch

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

/-! ## 3. The Trusted Checker -/

/-- `checkV2ValidatedModules` with trusted modules assumed by both the validator and the kernel. -/
def checkV2TrustedModules (fuel : Nat) (trusted : ModName → Bool) (v2Mods : List V2Module)
    (v1Mods : List SModule) : Except V2CertErr (V2MetaEnv × CheckCharReport) := do
  let env ← (checkV2ModsMatchesTrusted (fuel + 512) trusted [] v2Mods v1Mods).mapError
    V2CertErr.valErr
  let rep ← (checkSModulesTrusted fuel trusted v1Mods).mapError V2CertErr.v1Err
  .ok (env, rep)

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

/-- `checkV2CharModulesWithHintsStrict` with trusted modules assumed. -/
def checkV2CharModulesTrusted (files : ModName → Option (List Char))
    (hints : ModName → Option SModule) (trusted : ModName → Bool) (root : ModName)
    (fuel : Nat) : Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (elabV2ModulesWithHintsStrict fuel hints v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2TrustedModules fuel trusted v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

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

/-! ## 4. CLI Entry Point -/

/-- The checker `feijoa check --cache-dir DIR --trust-cache` runs: `checkV2FilesWithHintsStrict`,
    except that the modules `trusted` names are assumed rather than validated and kernel-checked.
    There is no soundness theorem for it; see the module header. -/
def checkV2FilesTrusted (files : ModulePath → Option String) (hints : ModName → Option SModule)
    (trusted : ModName → Bool) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  checkV2CharModulesTrusted (filesToCharMap files) hints trusted (pathToModName root) fuel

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
