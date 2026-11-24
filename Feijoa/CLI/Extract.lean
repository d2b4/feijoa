import Feijoa.CLI.Check
import Feijoa.Extract

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Extract

/-!
# Pure End-to-End File Extraction Pipeline (`Feijoa/CLI/Extract.lean`)

Composes either `Feijoa.CLI.checkFiles` (`V1` strict) or `Feijoa.CLI.checkV2Files`
(`V2` certifying, ADR-15) with qualified entry-point lookup,
`Feijoa.Extract.extractToIRWith`, and `Feijoa.Extract.emitLeanModuleWith`, backed by:
- `extractFromFiles_sound` (8-clause `V1` end-to-end soundness)
- `extractV2FromFiles_sound` (9-clause `V2` end-to-end soundness, adding `V2ModsMatch`
  protecting every declaration type and transparent `def` body skeleton!)
-/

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
  deriving Repr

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

theorem extractFromReport_sound
    {report : CheckCharReport} {entry : String}
    {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
    {out : ExtractFileOutput}
    (hSigWf : SigWf report.sig)
    (hDeclsLook : ∀ cd ∈ report.decls, report.sig.lookup cd.declId = some cd.core)
    (h : extractFromReport report entry fuel verify allowErasedAssumptions liftBool = .ok out) :
    out.report = report ∧
    SigWf out.report.sig ∧
    out.entryDecl ∈ out.report.decls ∧
    parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
    out.report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
    ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
    (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
      (out.hasErasedInputPreconds = false →
        ∀ (xs_host : HostArgs out.prog.sig.inputs) (xs_src : SrcArgs out.prog.sig.inputs),
          RepArgs xs_src xs_host →
          ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
            ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
            sh_out.hasErasedInput = false ∧
            sh_out.toIR = some out.prog.sig.output.toIR ∧
            ExtRelSh out.report.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
              (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
    out.leanSource = emitLeanModuleWith
      { entry := entry
        assumptions := out.assumptions
        hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog := by
  unfold extractFromReport at h
  cases hParse : parseQualifiedEntry entry with
  | none => rw [hParse] at h; cases h
  | some p =>
      rcases p with ⟨mod, name⟩
      rw [hParse] at h; dsimp only at h
      cases hSym : lookupEntrySym report.syms mod name with
      | none => rw [hSym] at h; cases h
      | some sym =>
          rw [hSym] at h; dsimp only at h
          cases hCd : report.decls.find? (fun cd =>
              modNameEq cd.mod mod && nameEq cd.source.name name && decide (cd.declId = sym.declId)) with
          | none => rw [hCd] at h; cases h
          | some cd =>
              rw [hCd] at h; dsimp only at h
              have hCdMem : cd ∈ report.decls := List.mem_of_find?_eq_some hCd
              have hCdPred := List.find?_some hCd
              simp only [Bool.and_eq_true] at hCdPred
              have hCdMod : cd.mod = mod := modNameEq_true_iff.mp hCdPred.1.1
              have hCdName : cd.source.name = name := nameEq_true_iff.mp hCdPred.1.2
              have hCdId : cd.declId = sym.declId := of_decide_eq_true hCdPred.2
              have hCdLook : report.sig.lookup cd.declId = some cd.core := hDeclsLook cd hCdMem
              cases hKind : cd.core.kind with
              | axiomDecl => rw [hKind] at h; cases h
              | opaqueDecl _ => rw [hKind] at h; cases h
              | defDecl body =>
                  rw [hKind] at h; dsimp only at h
                  by_cases hAssumpBlock : (!allowErasedAssumptions && !cd.assumptions.isEmpty) = true
                  · rw [hAssumpBlock] at h; simp only [↓reduceIte] at h; cases h
                  · have hAssumpFalse : (!allowErasedAssumptions && !cd.assumptions.isEmpty) = false :=
                      Bool.eq_false_iff.mpr hAssumpBlock
                    rw [hAssumpFalse] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                    cases hExt : extractToIRWith fuel report.sig sym.declId liftBool with
                    | error eerr => rw [hExt] at h; cases h
                    | ok prog =>
                        rw [hExt] at h
                        injection h with hOut; subst hOut
                        have hEntryLook : report.sig.lookup sym.declId =
                            some ⟨cd.core.ty, .defDecl body, 0⟩ := by
                          cases hC : cd.core with
                          | mk ty kind u =>
                              rw [hC] at hKind
                              dsimp only at hKind
                              subst hKind
                              cases u with
                              | zero => rw [← hCdId, hCdLook, hC]
                              | succ u' =>
                                  have hLookS : report.sig.lookup sym.declId = some ⟨ty, .defDecl body, u' + 1⟩ := by
                                    rw [← hCdId, hCdLook, hC]
                                  unfold extractToIRWith at hExt
                                  rw [hLookS] at hExt; cases hExt
                        have hExtRel := extractToIRWith_sound_erased hSigWf hEntryLook hExt
                        rw [← hCdId] at hExtRel
                        have hNoPreSound : prog.hasErasedInputPreconds = false →
                            ∀ (xs_host : HostArgs prog.sig.inputs) (xs_src : SrcArgs prog.sig.inputs),
                              RepArgs xs_src xs_host →
                              ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
                                ApplyNoPrecond (.const cd.declId []) xs_src t_res ∧
                                sh_out.hasErasedInput = false ∧
                                sh_out.toIR = some prog.sig.output.toIR ∧
                                ExtRelSh report.sig B_out t_res sh_out (some prog.sig.output.toIR)
                                  (evalArgs prog.sig.inputs prog.sig.output (prog.ir.eval ()) xs_host) := by
                          intro hNoPre
                          have h0 := extractToIRWith_noPreconds_sound hSigWf hEntryLook hExt hNoPre
                          rwa [← hCdId] at h0
                        have hEmptyAssump : allowErasedAssumptions = false → cd.assumptions = [] := by
                          intro hAllow
                          subst hAllow
                          simp only [Bool.not_false, Bool.true_and, Bool.not_eq_false'] at hAssumpFalse
                          cases hAs : cd.assumptions with
                          | nil => rfl
                          | cons _ _ => rw [hAs] at hAssumpFalse; cases hAssumpFalse
                        refine ⟨rfl, hSigWf, hCdMem, ?_, hCdLook, hExtRel, hEmptyAssump,
                          ⟨rfl, hNoPreSound⟩, rfl⟩
                        rw [hCdMod, hCdName]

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

/-- **End-to-End `V1` File-to-CoreIR Extraction Soundness (8 clauses):** -/
theorem extractFromFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
    {out : ExtractFileOutput}
    (h : extractFromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out) :
    ModuleGraphValid (filesToCharMap files) (pathToModName root) out.report.modules ∧
    (∀ m ∈ out.report.modules, ∃ src, files (modNameToPath m.name) = some src ∧
      ParsesCharSource src.toList m) ∧
    SigWf out.report.sig ∧
    out.entryDecl ∈ out.report.decls ∧
    parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
    out.report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
    ExtRel out.report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
    (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
      (out.hasErasedInputPreconds = false →
        ∀ (xs_host : HostArgs out.prog.sig.inputs) (xs_src : SrcArgs out.prog.sig.inputs),
          RepArgs xs_src xs_host →
          ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
            ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
            sh_out.hasErasedInput = false ∧
            sh_out.toIR = some out.prog.sig.output.toIR ∧
            ExtRelSh out.report.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
              (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
    out.leanSource = emitLeanModuleWith
      { entry := entry
        assumptions := out.assumptions
        hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog := by
  unfold extractFromFiles at h
  cases hChk : checkFiles files root fuel with
  | error ferr => rw [hChk] at h; cases h
  | ok report =>
      rw [hChk] at h
      obtain ⟨hGraph, hParse, _, hElab, hSigWf, _⟩ := checkFiles_sound hChk
      obtain ⟨hRepEq, hR⟩ := extractFromReport_sound hSigWf (fun cd hcd => (hElab cd hcd).1) h
      rw [← hRepEq] at hGraph hParse
      exact ⟨hGraph, hParse, hR⟩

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

/-- **End-to-End Certifying `V2` File-to-CoreIR Extraction Soundness (11 clauses, ADR-15):**
    Composes `checkV2Files_sound` and `extractFromReport_sound`, guaranteeing:
    1. Valid acyclic `V2` module graph rooted at `root` (`V2ModuleGraphValid`) parsed from `files` (`ParsesV2CharSource`),
    2. Verified `V2ModsMatch` (every declaration type skeleton AND every term-bodied
       transparent `def` body skeleton matches the author's `V2` source, closing
       transparent-`def` tampering all the way through native C extraction), AND
    3. Full 8-clause `SigWf`, entry binding, `ExtRel`, assumption enforcement,
       `ApplyNoPrecond` input-precondition certification, and `emitLeanModuleWith` match. -/
theorem extractV2FromFiles_sound
    {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
    {out : ExtractV2FileOutput}
    (h : extractV2FromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out) :
    V2.V2ModuleGraphValid (filesToCharMap files) (pathToModName root) out.v2Report.v2Modules ∧
    (∀ m ∈ out.v2Report.v2Modules, ∃ src, files (modNameToPath m.name) = some src ∧
      V2.ParsesV2CharSource src.toList m) ∧
    V2.V2ModsMatch [] out.v2Report.v2Modules out.v2Report.v1Report.modules out.v2Report.metaEnv ∧
    SigWf out.v2Report.v1Report.sig ∧
    out.entryDecl ∈ out.v2Report.v1Report.decls ∧
    parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
    out.v2Report.v1Report.sig.lookup out.entryDecl.declId = some out.entryDecl.core ∧
    ExtRel out.v2Report.v1Report.sig out.entryDecl.core.ty (.const out.entryDecl.declId [])
      (some out.prog.sig.toIRTy) (out.prog.ir.eval ()) ∧
    (allowErasedAssumptions = false → out.entryDecl.assumptions = []) ∧
    (out.hasErasedInputPreconds = out.prog.hasErasedInputPreconds ∧
      (out.hasErasedInputPreconds = false →
        ∀ (xs_host : HostArgs out.prog.sig.inputs) (xs_src : SrcArgs out.prog.sig.inputs),
          RepArgs xs_src xs_host →
          ∃ (t_res : Tm 0 0) (B_out : Ty 0 0) (sh_out : EShape),
            ApplyNoPrecond (.const out.entryDecl.declId []) xs_src t_res ∧
            sh_out.hasErasedInput = false ∧
            sh_out.toIR = some out.prog.sig.output.toIR ∧
            ExtRelSh out.v2Report.v1Report.sig B_out t_res sh_out (some out.prog.sig.output.toIR)
              (evalArgs out.prog.sig.inputs out.prog.sig.output (out.prog.ir.eval ()) xs_host))) ∧
    out.leanSource = emitLeanModuleWith
      { entry := entry
        assumptions := out.assumptions
        hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog := by
  unfold extractV2FromFiles at h
  cases hChk : checkV2Files files root fuel with
  | error ferr => rw [hChk] at h; cases h
  | ok v2Rep =>
      rw [hChk] at h; dsimp only at h
      cases hExt : extractFromReport v2Rep.v1Report entry fuel verify allowErasedAssumptions liftBool with
      | error e => rw [hExt] at h; cases h
      | ok extOut =>
          rw [hExt] at h
          injection h with hEq; subst hEq
          obtain ⟨hGraph, hParse, hMatch, _, hElab, hSigWf, _⟩ := checkV2Files_sound hChk
          have hR := extractFromReport_sound hSigWf (fun cd hcd => (hElab cd hcd).1) hExt
          rcases hR with ⟨hRepEq, hSig, hMem, hParseE, hLook, hExtRel, hAss, hNoPre, hLean⟩
          rw [hRepEq] at hSig hMem hLook hExtRel hNoPre
          exact ⟨hGraph, hParse, hMatch, hSig, hMem, hParseE, hLook, hExtRel, hAss, hNoPre, hLean⟩

def diagnosticOfExtractFileErr : ExtractFileErr → Diagnostic
  | .checkErr ferr => diagnosticOfFrontErr ferr
  | .checkV2Err ferr => diagnosticOfV2FrontErr ferr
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
  | .entryHasAssumptions report entry assumps =>
      let labels := String.intercalate ", " (assumps.map (lookupDeclLabel report.decls))
      { severity := .error, stage := .extract, code := "ENTRY_HAS_ASSUMPTIONS",
        declaration := some entry,
        message := s!"cannot extract '{entry}': declaration depends on axiom(s) [{labels}] (even in erased proof fields); pass --allow-erased-assumptions to override" }
  | .extractErr report entry eerr => diagnosticOfExtractErr report entry eerr

end Feijoa.CLI
