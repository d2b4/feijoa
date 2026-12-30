import Feijoa.Frontend.Resolve.Check.Defs
import Feijoa.Frontend.Surface.Validate.Decls
import Feijoa.Frontend.Surface.Parser
import Feijoa.Frontend.Surface.Elab
import Feijoa.Frontend.Surface.Explain

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Frontend


/-- Error combining validation and verified core resolution/kernel checking. -/
inductive SurfaceCertErr where
  | valErr (err : SurfaceValErr)
  | coreErr (err : FrontErr)
  deriving DecidableEq, Repr

/-- **Mainline Validation Gate:**
    Regardless of how an untrusted surface elaborator produced `coreMods`, `checkSurfaceValidatedModules`
    verifies (1) `checkSurfaceModsMatches` (statement skeleton on all decls + body skeleton on all
    term-bodied transparent `def`s + zero `?h` holes) and (2) unmodified mainline
    `Feijoa.Frontend.checkCoreModules` (`ElaboratesDecl` + `SigWf` + `AssumptionsSound`). -/
def checkSurfaceValidatedModules (fuel : Nat) (surfaceMods : List SurfaceModule) (coreMods : List CoreModule) :
    Except SurfaceCertErr (SurfaceMetaEnv × CheckCharReport) := do
  let env ← (checkSurfaceModsMatches (fuel + 512) [] surfaceMods coreMods).mapError SurfaceCertErr.valErr
  let rep ← (checkCoreModules coreMods fuel).mapError SurfaceCertErr.coreErr
  .ok (env, rep)

/-- Unified surface front-end error type. -/
inductive SurfaceFrontErr where
  | parseOrGraph (err : FrontErr)
  | elabErr (err : SurfaceElabErr)
  | certErr (err : SurfaceCertErr)
  /-- The kernel's refusal `err`, with the equation that explains it. -/
  | falseEq (err : FrontErr) (eq : FalseEq)
  deriving Repr

/-- `e`, with the equation that `why` finds if `e` is the kernel's refusal of a declaration over one. -/
def SurfaceCertErr.explain (e : SurfaceCertErr) (why : ModName → Name → Option FalseEq) : SurfaceFrontErr :=
  match e with
  | .coreErr (.kernelError sp mod decl kerr) =>
      match if isMismatch kerr then why mod decl else none with
      | some eq => .falseEq (.kernelError sp mod decl kerr) eq
      | none => .certErr e
  | _ => .certErr e

/-- Verified report returned by `checkSurfaceCharModules`. -/
structure CheckSurfaceReport where
  surfaceModules : List SurfaceModule
  metaEnv : SurfaceMetaEnv
  coreReport : CheckCharReport

/-- Top-level pure character-stream surface validating checker (`[propext, Quot.sound]`):
    loads acyclic surface module graph → runs untrusted surface-to-core elaboration → verifies
    every module through `checkSurfaceValidatedModules` (`checkSurfaceModsMatches` + verified `checkCoreModules`). -/
def checkSurfaceCharModules (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except SurfaceFrontErr CheckSurfaceReport := do
  let surfaceMods ← (loadSurfaceModuleGraph (fuel + 64) files root).mapError SurfaceFrontErr.parseOrGraph
  let coreMods ← (elabSurfaceModules fuel surfaceMods).mapError SurfaceFrontErr.elabErr
  let (env, rep) ← (checkSurfaceValidatedModules fuel surfaceMods coreMods).mapError
    (·.explain (explainKernelErr fuel surfaceMods coreMods))
  .ok { surfaceModules := surfaceMods, metaEnv := env, coreReport := rep }

/-- Hint-assisted surface validating checker (ADR-16, strictly `[propext, Quot.sound]`):
    accepts optional untrusted core `CoreModule` hints to skip surface elaboration while ALWAYS re-validating through `checkSurfaceValidatedModules`
    (`checkSurfaceModsMatches` + verified `checkCoreModules`). -/
def checkSurfaceCharModulesWithHints (files : ModName → Option (List Char))
    (hints : ModName → Option CoreModule) (root : ModName) (fuel : Nat) :
    Except SurfaceFrontErr CheckSurfaceReport := do
  let surfaceMods ← (loadSurfaceModuleGraph (fuel + 64) files root).mapError SurfaceFrontErr.parseOrGraph
  let coreMods ← (elabSurfaceModulesWithHints fuel hints surfaceMods).mapError SurfaceFrontErr.elabErr
  let (env, rep) ← (checkSurfaceValidatedModules fuel surfaceMods coreMods).mapError SurfaceFrontErr.certErr
  .ok { surfaceModules := surfaceMods, metaEnv := env, coreReport := rep }

/-- Strict hint-assisted surface validating checker (never silently falls back on header-mismatched
    hints, so adversarial tests see a tampered hint rejected). No command calls it. -/
def checkSurfaceCharModulesWithHintsStrict (files : ModName → Option (List Char))
    (hints : ModName → Option CoreModule) (root : ModName) (fuel : Nat) :
    Except SurfaceFrontErr CheckSurfaceReport := do
  let surfaceMods ← (loadSurfaceModuleGraph (fuel + 64) files root).mapError SurfaceFrontErr.parseOrGraph
  let coreMods ← (elabSurfaceModulesWithHintsStrict fuel hints surfaceMods).mapError SurfaceFrontErr.elabErr
  let (env, rep) ← (checkSurfaceValidatedModules fuel surfaceMods coreMods).mapError SurfaceFrontErr.certErr
  .ok { surfaceModules := surfaceMods, metaEnv := env, coreReport := rep }

/-- Goal-inspection entry point for `feijoa check --goals` (does NOT certify or exit `0` when holes exist). -/
def inspectSurfaceCharGoals (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except SurfaceFrontErr (List DisplayGoal) := do
  let surfaceMods ← (loadSurfaceModuleGraph (fuel + 64) files root).mapError SurfaceFrontErr.parseOrGraph
  (inspectSurfaceModulesGoals fuel surfaceMods).mapError SurfaceFrontErr.elabErr


end Feijoa.Frontend.Surface
