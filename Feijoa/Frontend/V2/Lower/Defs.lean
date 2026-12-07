import Feijoa.Frontend.Resolve.Check.Defs
import Feijoa.Frontend.V2.Validate.Defs
import Feijoa.Frontend.V2.Parser
import Feijoa.Frontend.V2.PrettyV1
import Feijoa.Frontend.V2.Elab

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Frontend


/-- Certifying error combining skeleton validation and verified `V1` resolution/kernel checking. -/
inductive V2CertErr where
  | valErr (err : V2ValErr)
  | v1Err (err : FrontErr)
  deriving DecidableEq, Repr

/-- **Mainline Certifying Validation Gate:**
    Regardless of how an untrusted `V2` elaborator produced `v1Mods`, `checkV2ValidatedModules`
    verifies (1) `checkV2ModsMatches` (statement skeleton on all decls + body skeleton on all
    term-bodied transparent `def`s + zero `?h` holes) and (2) unmodified mainline
    `Feijoa.Frontend.checkSModules` (`ElaboratesDecl` + `SigWf` + `AssumptionsSound`). -/
def checkV2ValidatedModules (fuel : Nat) (v2Mods : List V2Module) (v1Mods : List SModule) :
    Except V2CertErr (V2MetaEnv × CheckCharReport) := do
  let env ← (checkV2ModsMatches (fuel + 512) [] v2Mods v1Mods).mapError V2CertErr.valErr
  let rep ← (checkSModules v1Mods fuel).mapError V2CertErr.v1Err
  .ok (env, rep)

/-- Unified `V2` front-end error type. -/
inductive V2FrontErr where
  | parseOrGraph (err : FrontErr)
  | elabErr (err : V2ElabErr)
  | certErr (err : V2CertErr)
  deriving Repr

/-- Verified report returned by `checkV2CharModules`. -/
structure CheckV2Report where
  v2Modules : List V2Module
  metaEnv : V2MetaEnv
  v1Report : CheckCharReport

/-- Top-level pure character-stream `V2` certifying checker (`[propext, Quot.sound]`):
    loads acyclic `V2` module graph → runs untrusted `V2 → V1` elaboration → verifies
    every module through `checkV2ValidatedModules` (`checkV2ModsMatches` + verified `checkSModules`). -/
def checkV2CharModules (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (elabV2Modules fuel v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2ValidatedModules fuel v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

/-- Hint-assisted `V2` certifying checker (`V3`, ADR-16, strictly `[propext, Quot.sound]`):
    accepts optional untrusted cached canonical `V1` `SModule` hints (e.g. from disk `.fjc`
    artifacts) to skip `V2` elaboration while ALWAYS re-validating through `checkV2ValidatedModules`
    (`checkV2ModsMatches` + verified `checkSModules`). -/
def checkV2CharModulesWithHints (files : ModName → Option (List Char))
    (hints : ModName → Option SModule) (root : ModName) (fuel : Nat) :
    Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (elabV2ModulesWithHints fuel hints v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2ValidatedModules fuel v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

/-- Strict hint-assisted `V2` certifying checker (never silently falls back on header-mismatched
    hints, so `--strict-cache` and adversarial tests detect tampered `.fjc` payloads directly). -/
def checkV2CharModulesWithHintsStrict (files : ModName → Option (List Char))
    (hints : ModName → Option SModule) (root : ModName) (fuel : Nat) :
    Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (elabV2ModulesWithHintsStrict fuel hints v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2ValidatedModules fuel v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

/-- Goal-inspection entry point for `feijoa check --goals` (does NOT certify or exit `0` when holes exist). -/
def inspectV2CharGoals (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except V2FrontErr (List DisplayGoal) := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  (inspectV2ModulesGoals fuel v2Mods).mapError V2FrontErr.elabErr


end Feijoa.Frontend.V2
