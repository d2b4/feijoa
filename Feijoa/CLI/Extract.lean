import Feijoa.CLI.Check
import Feijoa.Extract

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Extract

/-!
# Pure End-to-End File Extraction Pipeline (`Feijoa/CLI/Extract.lean`)

Composes `Feijoa.CLI.checkFiles`, qualified entry-point lookup,
`Feijoa.Extract.extractToIR`, and `Feijoa.Extract.emitLeanModule` into a single
pure entry point `extractFromFiles`, backed by `extractFromFiles_sound`.
-/

/-- Look up a fully qualified declaration (`mod`, `name`) in a checked symbol table. -/
def lookupEntrySym (syms : List SymEntry) (mod : ModName) (name : Name) : Option SymEntry :=
  syms.find? (fun e => modNameEq e.mod mod && nameEq e.name name)

/-- Structured error for the end-to-end `extractFromFiles` pipeline. -/
inductive ExtractFileErr where
  | checkErr (err : FrontErr)
  | invalidEntry (entry : String)
  | entryNotFound (entry : String)
  | entryNotDef (entry : String) (kind : SDeclKind)
  | extractErr (report : CheckCharReport) (entry : String) (err : ExtractErr)
  deriving Repr

/-- Output of a successful pure `extractFromFiles` run. -/
structure ExtractFileOutput where
  report : CheckCharReport
  entryDecl : CheckedDecl
  prog : ExtractedProg
  leanSource : String

/-- Pure end-to-end pipeline: check module graph -> resolve qualified entry ->
    residualize to `CoreIR` -> emit Lean 4 source (`verify = false` standalone or
    `verify = true` self-certifying). -/
def extractFromFiles (files : ModulePath → Option String) (root : ModulePath)
    (entry : String) (fuel : Nat) (verify : Bool) :
    Except ExtractFileErr ExtractFileOutput :=
  match checkFiles files root fuel with
  | .error ferr => .error (.checkErr ferr)
  | .ok report =>
      match parseQualifiedEntry entry with
      | none => .error (.invalidEntry entry)
      | some (mod, name) =>
          match lookupEntrySym report.syms mod name with
          | none => .error (.entryNotFound entry)
          | some sym =>
              match report.decls.find? (fun cd => decide (cd.declId = sym.declId)) with
              | none => .error (.entryNotFound entry)
              | some cd =>
                  match cd.core.kind with
                  | .defDecl _ =>
                      match extractToIR fuel report.sig sym.declId with
                      | .error eerr => .error (.extractErr report entry eerr)
                      | .ok prog =>
                          .ok {
                            report := report
                            entryDecl := cd
                            prog := prog
                            leanSource := emitLeanModule entry verify prog
                          }
                  | _ => .error (.entryNotDef entry sym.kind)

/-- **End-to-End File-to-CoreIR Extraction Soundness:**
    Composes `checkFiles_sound`, `checkFiles_syms_sound`, and `extractToIR_sound_erased`
    to guarantee that any accepted extraction from `.fj` files corresponds to a
    valid, statement-faithful checked definition whose evaluated `CoreIR` satisfies
    the extraction logical relation `ExtRel`. -/
theorem extractFromFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {verify : Bool} {out : ExtractFileOutput}
    (h : extractFromFiles files root entry fuel verify = .ok out) :
    SigWf out.report.sig ∧
    out.entryDecl ∈ out.report.decls ∧
    out.report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
    ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId)
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) := by
  unfold extractFromFiles at h
  cases hChk : checkFiles files root fuel with
  | error ferr => rw [hChk] at h; cases h
  | ok report =>
      rw [hChk] at h; dsimp only at h
      cases hParse : parseQualifiedEntry entry with
      | none => rw [hParse] at h; cases h
      | some p =>
          rcases p with ⟨mod, name⟩
          rw [hParse] at h; dsimp only at h
          cases hSym : lookupEntrySym report.syms mod name with
          | none => rw [hSym] at h; cases h
          | some sym =>
              rw [hSym] at h; dsimp only at h
              cases hCd : report.decls.find? (fun cd => decide (cd.declId = sym.declId)) with
              | none => rw [hCd] at h; cases h
              | some cd =>
                  rw [hCd] at h; dsimp only at h
                  have hCdMem : cd ∈ report.decls := List.mem_of_find?_eq_some hCd
                  have hCdPred := List.find?_some hCd
                  have hCdId : cd.declId = sym.declId := of_decide_eq_true hCdPred
                  have hChkSound := checkFiles_sound hChk
                  have hSigWf : SigWf report.sig := hChkSound.2.2.2.2.1
                  have hCdLook : report.sig.lookup cd.declId = some cd.core :=
                    (hChkSound.2.2.2.1 cd hCdMem).1
                  cases hKind : cd.core.kind with
                  | axiomDecl => rw [hKind] at h; cases h
                  | opaqueDecl _ => rw [hKind] at h; cases h
                  | defDecl body =>
                      rw [hKind] at h; dsimp only at h
                      cases hExt : extractToIR fuel report.sig sym.declId with
                      | error eerr => rw [hExt] at h; cases h
                      | ok prog =>
                          rw [hExt] at h
                          injection h with hOut; subst hOut
                          have hCoreEq : cd.core = ⟨cd.core.ty, .defDecl body⟩ := by
                            cases hC : cd.core with
                            | mk ty kind =>
                                rw [hC] at hKind
                                dsimp only at hKind
                                subst hKind; rfl
                          have hEntryLook : report.sig.lookup sym.declId =
                              some ⟨cd.core.ty, .defDecl body⟩ := by
                            rw [← hCdId, hCdLook, hCoreEq]
                          have hExtRel := extractToIR_sound_erased hSigWf hEntryLook hExt
                          rw [← hCdId] at hExtRel
                          exact ⟨hSigWf, hCdMem, hCdLook, hExtRel⟩

def diagnosticOfExtractFileErr : ExtractFileErr → Diagnostic
  | .checkErr ferr => diagnosticOfFrontErr ferr
  | .invalidEntry entry =>
      { severity := .error, stage := .cli, code := "INVALID_ENTRY",
        declaration := some entry,
        message := s!"invalid qualified entry name '{entry}'; expected 'Module.decl'",
        exitCode := 2 }
  | .entryNotFound entry =>
      { severity := .error, stage := .extract, code := "ENTRY_NOT_FOUND",
        declaration := some entry,
        message := s!"entry declaration '{entry}' not found in checked module graph" }
  | .entryNotDef entry kind =>
      { severity := .error, stage := .extract, code := "ENTRY_NOT_DEF",
        declaration := some entry,
        message := s!"cannot extract '{entry}': declaration has kind '{declKindToString kind}', expected transparent 'def'" }
  | .extractErr report entry eerr => diagnosticOfExtractErr report entry eerr

end Feijoa.CLI
