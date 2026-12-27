import Feijoa.CLI.Check.Defs

namespace Feijoa.CLI

open Feijoa.Syntax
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
    let coreDecl ←
      (elabDecl (visibleSyms st.syms curMod impMods) curMod impMods sd).mapError (.inModule curMod)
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

/-- `checkModDecls` with every declaration assumed. -/
def assumeModDecls (curMod : ModName) (impMods : List ModName) :
    CheckState → List SDecl → Except FrontErr CheckState
  | st, [] => .ok st
  | st, sd :: rest => do
      let st' ← assumeOneDecl curMod impMods st sd
      assumeModDecls curMod impMods st' rest

/-- `checkModList`, except that every module `trusted` names is assumed rather than checked. -/
def checkModListTrusted (fuel : Nat) (trusted : ModName → Bool) :
    CheckState → List SModule → Except FrontErr CheckState
  | st, [] => .ok st
  | st, m :: rest => do
      let st' ←
        if trusted m.name then assumeModDecls m.name (m.imports.map Prod.snd) st m.decls
        else checkModDecls fuel m.name (m.imports.map Prod.snd) st m.decls
      checkModListTrusted fuel trusted st' rest

/-- `checkSModules` with trusted modules assumed. -/
def checkSModulesTrusted (fuel : Nat) (trusted : ModName → Bool) (mods : List SModule) :
    Except FrontErr CheckCharReport := do
  let st ← checkModListTrusted fuel trusted initCheckState mods
  .ok (reportOfCheckState mods st)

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
             d2.structMeta?.map (resolveStructMetaParentsSpecs env curMod impSpecs),
           isInstance := d2.isInstance } :: env)
        ds2 ds1
  | _, _, _ => .error (.declCountMismatch curMod)

/-- `checkV2ModMatches` without the declaration matches: the module header must still agree. -/
def assumeV2ModEnv (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) : Except V2ValErr V2MetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error (.moduleHeaderMismatch m2.name)
  else
    assumeV2DeclsEnv m2.name m2.effectiveImportSpecs env m2.decls m1.decls

/-- `checkV2ModsMatches`, except that every module `trusted` names is assumed. -/
def checkV2ModsMatchesTrusted (fuel : Nat) (trusted : ModName → Bool) :
    V2MetaEnv → List V2Module → List SModule → Except V2ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, m2 :: ms2, m1 :: ms1 => do
      let env1 ←
        if trusted m2.name then assumeV2ModEnv env m2 m1 else checkV2ModMatches fuel env m2 m1
      checkV2ModsMatchesTrusted fuel trusted env1 ms2 ms1
  | _, _, _ => .error .moduleCountMismatch

/-! ## 3. The Trusted Checker -/

/-- `checkV2ValidatedModules` with trusted modules assumed by both the validator and the kernel. -/
def checkV2TrustedModules (fuel : Nat) (trusted : ModName → Bool) (v2Mods : List V2Module)
    (v1Mods : List SModule) : Except V2CertErr (V2MetaEnv × CheckCharReport) := do
  let env ← (checkV2ModsMatchesTrusted (fuel + 512) trusted [] v2Mods v1Mods).mapError
    V2CertErr.valErr
  let rep ← (checkSModulesTrusted fuel trusted v1Mods).mapError V2CertErr.v1Err
  .ok (env, rep)

/-- `checkV2CharModulesWithHintsStrict` with trusted modules assumed. -/
def checkV2CharModulesTrusted (files : ModName → Option (List Char))
    (hints : ModName → Option SModule) (trusted : ModName → Bool) (root : ModName)
    (fuel : Nat) : Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (elabV2ModulesWithHintsStrict fuel hints v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2TrustedModules fuel trusted v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

/-! ## 4. CLI Entry Point -/

/-- The checker `feijoa check --cache-dir DIR --trust-cache` runs: `checkV2FilesWithHintsStrict`,
    except that the modules `trusted` names are assumed rather than validated and kernel-checked.
    There is no soundness theorem for it; see the module header. -/
def checkV2FilesTrusted (files : ModulePath → Option String) (hints : ModName → Option SModule)
    (trusted : ModName → Bool) (root : ModulePath) (fuel : Nat) :
    Except V2.V2FrontErr V2.CheckV2Report :=
  checkV2CharModulesTrusted (filesToCharMap files) hints trusted (pathToModName root) fuel


end Feijoa.CLI
