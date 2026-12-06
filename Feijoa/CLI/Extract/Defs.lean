import Feijoa.CLI.Check.Defs
import Feijoa.Extract.Residualize.EntryDefs
import Feijoa.Extract.EmitLean.Defs

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Extract

/-- Look up a fully qualified declaration (`mod`, `name`) in a checked symbol table. -/
def lookupEntrySym (syms : List SymEntry) (mod : ModName) (name : Name) : Option SymEntry :=
  syms.find? (fun e => modNameEq e.mod mod && nameEq e.name name)

/-- Structured error for the end-to-end `extractFromFiles` / `extractV2FromFiles` pipeline. -/
inductive ExtractFileErr where
  | checkErr (err : FrontErr)
  | checkV2Err (err : V2.V2FrontErr)
  | invalidEntry (entry : String)
  | entryNotFound (entry : String)
  | entryNotDef (entry : String) (kind : SDeclKind)
  | entryHasAssumptions (report : CheckCharReport) (entry : String) (assumptions : List DeclId)
  | extractErr (report : CheckCharReport) (entry : String) (err : ExtractErr)

/-- Output of a successful pure `V1` `extractFromFiles` run. -/
structure ExtractFileOutput where
  report : CheckCharReport
  entryDecl : CheckedDecl
  prog : ExtractedProg
  assumptions : List String
  hasErasedInputPreconds : Bool
  leanSource : String

/-- Output of a successful pure `V2` `extractV2FromFiles` run. -/
structure ExtractV2FileOutput where
  v2Report : V2.CheckV2Report
  entryDecl : CheckedDecl
  prog : ExtractedProg
  assumptions : List String
  hasErasedInputPreconds : Bool
  leanSource : String

/-- Shared verified post-check extraction pipeline operating on any checked `CheckCharReport`. -/
def extractFromReport (report : CheckCharReport)
    (entry : String) (fuel : Nat) (verify : Bool)
    (allowErasedAssumptions : Bool := false)
    (liftBool : Bool := false) :
    Except ExtractFileErr ExtractFileOutput :=
  match parseQualifiedEntry entry with
  | none => .error (.invalidEntry entry)
  | some (mod, name) =>
      match lookupEntrySym report.syms mod name with
      | none => .error (.entryNotFound entry)
      | some sym =>
          match report.decls.find? (fun cd =>
              modNameEq cd.mod mod && nameEq cd.source.name name && decide (cd.declId = sym.declId)) with
          | none => .error (.entryNotFound entry)
          | some cd =>
              match cd.core.kind with
              | .defDecl _ =>
                  if !allowErasedAssumptions && !cd.assumptions.isEmpty then
                    .error (.entryHasAssumptions report entry cd.assumptions)
                  else
                    match extractToIRWith fuel report.sig sym.declId liftBool with
                    | .error eerr => .error (.extractErr report entry eerr)
                    | .ok prog =>
                        let assumpLabels := cd.assumptions.map (lookupDeclLabel report.decls)
                        let preconds := prog.hasErasedInputPreconds
                        let info : EmitMeta := {
                          entry := entry
                          assumptions := assumpLabels
                          hasErasedInputPreconds := preconds
                        }
                        .ok {
                          report := report
                          entryDecl := cd
                          prog := prog
                          assumptions := assumpLabels
                          hasErasedInputPreconds := preconds
                          leanSource := emitLeanModuleWith info verify prog
                        }
              | _ => .error (.entryNotDef entry sym.kind)

/-- Pure end-to-end `V1`-strict extraction pipeline (`--v1-strict`). -/
def extractFromFiles (files : ModulePath → Option String) (root : ModulePath)
    (entry : String) (fuel : Nat) (verify : Bool)
    (allowErasedAssumptions : Bool := false)
    (liftBool : Bool := false) :
    Except ExtractFileErr ExtractFileOutput :=
  match checkFiles files root fuel with
  | .error ferr => .error (.checkErr ferr)
  | .ok report =>
      extractFromReport report entry fuel verify allowErasedAssumptions liftBool

/-- Pure end-to-end certifying `V2` extraction pipeline (default `feijoa extract`). -/
def extractV2FromFiles (files : ModulePath → Option String) (root : ModulePath)
    (entry : String) (fuel : Nat) (verify : Bool)
    (allowErasedAssumptions : Bool := false)
    (liftBool : Bool := false) :
    Except ExtractFileErr ExtractV2FileOutput :=
  match checkV2Files files root fuel with
  | .error ferr => .error (.checkV2Err ferr)
  | .ok v2Rep =>
      match extractFromReport v2Rep.v1Report entry fuel verify allowErasedAssumptions liftBool with
      | .error e => .error e
      | .ok out =>
          .ok {
            v2Report := v2Rep
            entryDecl := out.entryDecl
            prog := out.prog
            assumptions := out.assumptions
            hasErasedInputPreconds := out.hasErasedInputPreconds
            leanSource := out.leanSource
          }

def diagnosticOfExtractFileErr : ExtractFileErr → Diagnostic
  | .checkErr ferr => diagnosticOfFrontErr ferr
  | .checkV2Err ferr => diagnosticOfV2FrontErr ferr
  | .invalidEntry entry =>
      { severity := .error, stage := .cli, code := "INVALID_ENTRY",
        declaration := some entry,
        message := s!"invalid qualified entry name '{entry}'; expected 'Module.decl'",
        kind := .usage }
  | .entryNotFound entry =>
      { severity := .error, stage := .extract, code := "ENTRY_NOT_FOUND",
        declaration := some entry,
        message := s!"entry declaration '{entry}' not found in checked module graph" }
  | .entryNotDef entry kind =>
      { severity := .error, stage := .extract, code := "ENTRY_NOT_DEF",
        declaration := some entry,
        message := s!"cannot extract '{entry}': declaration has kind '{declKindToString kind}', expected transparent 'def'" }
  | .entryHasAssumptions report entry assumps =>
      let labels := String.intercalate ", " (assumps.map (lookupDeclLabel report.decls))
      { severity := .error, stage := .extract, code := "ENTRY_HAS_ASSUMPTIONS",
        declaration := some entry,
        message := s!"cannot extract '{entry}': declaration depends on axiom(s) [{labels}] (even in erased proof fields); pass --allow-erased-assumptions to override" }
  | .extractErr report entry eerr => diagnosticOfExtractErr report entry eerr


end Feijoa.CLI
