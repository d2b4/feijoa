import Feijoa.Model
import Feijoa.CLI
import Feijoa.Bridge.ExtractSim

/-!
# End-to-End Semantic Extraction Bridge (`Feijoa.Bridge`)

Top-level DAG leaf strictly above `Feijoa.Model` and `Feijoa.CLI` (neither `CLI` nor `LSP`
may import `Bridge`, keeping the production checker/extractor/LSP binaries independent of
the semantic PER model).

Composes:
- Stage 1 extraction soundness (`Feijoa.Extract.extractWith_sound`),
- Validated surface source checking (`Feijoa.Frontend.Surface.checkSurfaceCharModules_sound` and
  `Feijoa.CLI.extractSurfaceFromFiles_sound`), and
- Full arbitrary observable-type semantic adequacy (`Feijoa.Model.adequacy_obs_eq` and
  `Feijoa.Model.evalObs_det`)

into end-to-end semantic adequacy theorems showing that for any assumption-free well-formed
program and any observable `DataTy` input tuple, the extracted `CoreIR` host value is the
**unique** canonical operational normal form (`Feijoa.Model.EvalObs`) of the applied Feijoa
source term.

`extractWith_semantic_adequacy` and `extractSurfaceCharModules_semantic_adequacy` stay strictly
within `[propext, Quot.sound]`; `extractSurfaceFromFiles_semantic_adequacy` inherits only the
audited `CLI` `String` UTF-8 boundary (`Classical.choice`).
-/

namespace Feijoa.Bridge

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Model
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Extract
open Feijoa.CLI

/-! ## 1. Exact Correspondence Between `Extract.DataTy` and `Model.ObsTy` -/

/-- Structural isomorphism mapping extraction observable types (`DataTy`) to model observable
    types (`ObsTy`). -/
def dataTyToObs : DataTy → ObsTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair (dataTyToObs A) (dataTyToObs B)
  | .sum A B => .sum (dataTyToObs A) (dataTyToObs B)
  | .list A => .list (dataTyToObs A)

/-- Core syntactic type embedding agrees identically between `DataTy` and `ObsTy`. -/
theorem dataTyToObs_toTy {d n : Nat} :
    ∀ (D : DataTy), (dataTyToObs D).toTy (d := d) (n := n) = D.toTy
  | .unit | .bool | .nat => rfl
  | .pair A B => by
      simp only [dataTyToObs, ObsTy.toTy, DataTy.toTy, dataTyToObs_toTy A, dataTyToObs_toTy B]
  | .sum A B => by
      simp only [dataTyToObs, ObsTy.toTy, DataTy.toTy, dataTyToObs_toTy A, dataTyToObs_toTy B]
  | .list A => by
      simp only [dataTyToObs, ObsTy.toTy, DataTy.toTy, dataTyToObs_toTy A]

/-- Value-level isomorphism between `Extract.HostTy D` and `(dataTyToObs D).Host`
    (structurally recursive with zero type-transport casts). -/
def hostToObs : (D : DataTy) → HostTy D → (dataTyToObs D).Host
  | .unit, () => ()
  | .bool, b => b
  | .nat, n => n
  | .pair A B, (a, b) => (hostToObs A a, hostToObs B b)
  | .sum A _, .inl a => .inl (hostToObs A a)
  | .sum _ B, .inr b => .inr (hostToObs B b)
  | .list A, xs => xs.map (hostToObs A)

private theorem reifyNat_eq_ofNat : ∀ (n : Nat), reifyNat n = ofNat (d := 0) (n := 0) n
  | 0 => rfl
  | k + 1 => congrArg Tm.succ (reifyNat_eq_ofNat k)

private theorem reifyList_eq_ofHostList {α β : Type} (f : α → Tm 0 0) (g : β → Tm 0 0)
    (φ : α → β) (hfg : ∀ a, f a = g (φ a)) :
    ∀ (xs : List α), reifyList f xs = ofHostList g (xs.map φ)
  | [] => rfl
  | x :: xs => by
      simp only [reifyList, List.map_cons, ofHostList, hfg x, reifyList_eq_ofHostList f g φ hfg xs]

/-- Canonical host-value reification agrees identically between `DataTy.reify` and `ObsTy.ofHost`. -/
theorem reify_eq_ofHost :
    ∀ (D : DataTy) (h : HostTy D), D.reify h = (dataTyToObs D).ofHost (hostToObs D h)
  | .unit, () => rfl
  | .bool, true => rfl
  | .bool, false => rfl
  | .nat, n => reifyNat_eq_ofNat n
  | .pair A B, (a, b) => by
      simp only [DataTy.reify, dataTyToObs, hostToObs, ObsTy.ofHost,
        reify_eq_ofHost A a, reify_eq_ofHost B b]
  | .sum A _, .inl a => by
      simp only [DataTy.reify, dataTyToObs, hostToObs, ObsTy.ofHost, reify_eq_ofHost A a]
  | .sum _ B, .inr b => by
      simp only [DataTy.reify, dataTyToObs, hostToObs, ObsTy.ofHost, reify_eq_ofHost B b]
  | .list A, xs => by
      simp only [DataTy.reify, dataTyToObs, hostToObs, ObsTy.ofHost]
      exact reifyList_eq_ofHostList A.reify (dataTyToObs A).ofHost (hostToObs A)
        (reify_eq_ofHost A) xs

/-- Any canonical `Extract.Rep` witness satisfies `Model.EvalObs` directly. -/
theorem rep_evalObs {S : Sig} {D : DataTy} {v : Tm 0 0} {h : HostTy D}
    (hRep : Rep D v h) : EvalObs S (dataTyToObs D) v (hostToObs D h) := by
  rw [hRep.eq_reify, reify_eq_ofHost]
  exact evalObs_ofHost (dataTyToObs D) (hostToObs D h)

/-! ## 2. Headline End-to-End Semantic Extraction Bridges -/

/-- **Core Semantic Extraction Adequacy (`[propext, Quot.sound]`):**
    For any assumption-free well-formed signature `S` and checked observable `defDecl` entry
    extracted by `extractToIRWith` (strict or `--lift-bool`), for every observable host input
    tuple `xs_host` / canonical source tuple `xs_src` with `RepArgs xs_src xs_host`, the
    extracted `CoreIR` host result is the **unique** canonical operational normal form
    (`Feijoa.Model.EvalObs`) of the applied Feijoa source term `applyArgs (.const entry []) xs_src`. -/
theorem extractWith_semantic_adequacy {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {fuel : Nat} {entry : DeclId} {liftBool : Bool}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hEntry : S.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        let outHost := evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
        EvalObs S (dataTyToObs es.output) (applyArgs (.const entry []) xs_src)
          (hostToObs es.output outHost) ∧
        ∀ (w : (dataTyToObs es.output).Host),
          EvalObs S (dataTyToObs es.output) (applyArgs (.const entry []) xs_src) w →
          w = hostToObs es.output outHost := by
  obtain ⟨hSigEq, hAll⟩ := extractWith_sound hSig hEntry hExt
  refine ⟨hSigEq, fun xs_host xs_src hRep => ?_⟩
  obtain ⟨v_src, _, hTmEq, hRepOut⟩ := hAll xs_host xs_src hRep
  rw [← dataTyToObs_toTy es.output] at hTmEq
  obtain ⟨v, hEvalApp, hEvalVal⟩ := adequacy_obs_eq hAF hSig (dataTyToObs es.output) hTmEq
  have hValObs := rep_evalObs (S := S) hRepOut
  have hvEq : v = hostToObs es.output (evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host) :=
    evalObs_det hEvalVal hValObs
  rw [hvEq] at hEvalApp
  exact ⟨hEvalApp, fun w hw => evalObs_det hw hEvalApp⟩

/-- **Pure Character-Stream Surface End-to-End Semantic Extraction Adequacy (`[propext, Quot.sound]`):**
    Composes `checkSurfaceCharModules_sound` (surface module graph + `SurfaceModsMatch` validation +
    verified core kernel `SigWf`) directly with `extractWith_semantic_adequacy`:
    for any assumption-free surface `.fj` source graph and extracted observable `defDecl`, the
    extracted `CoreIR` host value is the unique `Feijoa.Model.EvalObs` normal form of the
    applied source term. -/
theorem extractSurfaceCharModules_semantic_adequacy
    {files : ModName → Option (List Char)} {root : ModName} {fuel : Nat}
    {rep : CheckSurfaceReport} {entry : DeclId} {liftBool : Bool}
    {es : ExportSig} {body : Tm 0 0} {prog : ExtractedProg}
    (hChk : checkSurfaceCharModules files root fuel = .ok rep)
    (hAF : AssumptionFree rep.coreReport.sig)
    (hEntry : rep.coreReport.sig.lookup entry = some ⟨es.toCoreTy, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel rep.coreReport.sig entry liftBool = .ok prog) :
    SurfaceModuleGraphValid files root rep.surfaceModules ∧
    (∀ m ∈ rep.surfaceModules, ∃ cs, files m.name = some cs ∧ ParsesSurfaceCharSource cs m) ∧
    SurfaceModsMatch [] rep.surfaceModules rep.coreReport.modules rep.metaEnv ∧
    SigWf rep.coreReport.sig ∧
    ∃ (hSigEq : prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        let outHost := evalArgs es.inputs es.output ((hSigEq ▸ prog.ir).eval ()) xs_host
        EvalObs rep.coreReport.sig (dataTyToObs es.output) (applyArgs (.const entry []) xs_src)
          (hostToObs es.output outHost) ∧
        ∀ (w : (dataTyToObs es.output).Host),
          EvalObs rep.coreReport.sig (dataTyToObs es.output) (applyArgs (.const entry []) xs_src) w →
          w = hostToObs es.output outHost := by
  obtain ⟨hGraph, hParse, hMatch, _, _, hSigWf, _⟩ := checkSurfaceCharModules_sound hChk
  exact ⟨hGraph, hParse, hMatch, hSigWf,
    extractWith_semantic_adequacy hAF hSigWf hEntry hExt⟩

private theorem extractFromReport_toIR
    {report : CheckCharReport} {entry : String}
    {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
    {out : ExtractFileOutput}
    (hDeclsLook : ∀ cd ∈ report.decls, report.sig.lookup cd.declId = some cd.core)
    (h : extractFromReport report entry fuel verify allowErasedAssumptions liftBool = .ok out) :
    ∃ body,
      report.sig.lookup out.entryDecl.declId = some ⟨out.entryDecl.core.ty, .defDecl body, 0⟩ ∧
      extractToIRWith fuel report.sig out.entryDecl.declId liftBool = .ok out.prog := by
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
              have hCdId : cd.declId = sym.declId := of_decide_eq_true hCdPred.2
              have hCdLook := hDeclsLook cd hCdMem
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
                    | error _ => rw [hExt] at h; cases h
                    | ok prog =>
                        rw [hExt] at h
                        injection h with hOut; subst hOut
                        have hEntryLook : report.sig.lookup cd.declId =
                            some ⟨cd.core.ty, .defDecl body, 0⟩ := by
                          cases hC : cd.core with
                          | mk ty kind u =>
                              rw [hC] at hKind; dsimp only at hKind; subst hKind
                              cases u with
                              | zero => rw [hCdLook, hC]
                              | succ u' =>
                                  have hLookS : report.sig.lookup sym.declId =
                                      some ⟨ty, .defDecl body, u' + 1⟩ := by
                                    rw [← hCdId, hCdLook, hC]
                                  unfold extractToIRWith at hExt
                                  rw [hLookS] at hExt; cases hExt
                        rw [← hCdId] at hExt
                        exact ⟨body, hEntryLook, hExt⟩

/-- **CLI `extractSurfaceFromFiles` End-to-End Semantic Adequacy (`CLI` boundary):**
    Composes `Feijoa.CLI.extractSurfaceFromFiles_sound` (all 11 file/surface/kernel/emission clauses)
    with `Feijoa.Model.adequacy_obs_eq`: for any assumption-free checked surface `.fj` source
    graph whose extracted entry has observable `ExportSig` type `es.toCoreTy`, the extracted
    `CoreIR` program computes the **unique** `Feijoa.Model.EvalObs` canonical operational
    normal form of `applyArgs (.const out.entryDecl.declId []) xs_src` for every host input
    tuple `xs_host`. -/
theorem extractSurfaceFromFiles_semantic_adequacy
    {files : ModulePath → Option String} {root : ModulePath} {entry : String}
    {fuel : Nat} {verify : Bool} {allowErasedAssumptions : Bool} {liftBool : Bool}
    {es : ExportSig} {out : ExtractSurfaceFileOutput}
    (h : extractSurfaceFromFiles files root entry fuel verify allowErasedAssumptions liftBool = .ok out)
    (hAF : AssumptionFree out.surfaceReport.coreReport.sig)
    (hTy : out.entryDecl.core.ty = es.toCoreTy) :
    SurfaceModuleGraphValid (filesToCharMap files) (pathToModName root) out.surfaceReport.surfaceModules ∧
    (∀ m ∈ out.surfaceReport.surfaceModules, ∃ src, files (modNameToPath m.name) = some src ∧
      ParsesSurfaceCharSource src.toList m) ∧
    SurfaceModsMatch [] out.surfaceReport.surfaceModules out.surfaceReport.coreReport.modules out.surfaceReport.metaEnv ∧
    SigWf out.surfaceReport.coreReport.sig ∧
    parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name) ∧
    out.leanSource = emitLeanModuleWith
      { entry := entry
        assumptions := out.assumptions
        hasErasedInputPreconds := out.hasErasedInputPreconds } verify out.prog ∧
    ∃ (hSigEq : out.prog.sig = es),
      ∀ (xs_host : HostArgs es.inputs) (xs_src : SrcArgs es.inputs),
        RepArgs xs_src xs_host →
        let outHost := evalArgs es.inputs es.output ((hSigEq ▸ out.prog.ir).eval ()) xs_host
        EvalObs out.surfaceReport.coreReport.sig (dataTyToObs es.output)
          (applyArgs (.const out.entryDecl.declId []) xs_src) (hostToObs es.output outHost) ∧
        ∀ (w : (dataTyToObs es.output).Host),
          EvalObs out.surfaceReport.coreReport.sig (dataTyToObs es.output)
            (applyArgs (.const out.entryDecl.declId []) xs_src) w →
          w = hostToObs es.output outHost := by
  have hSound := extractSurfaceFromFiles_sound h
  obtain ⟨hGraph, hParse, hMatch, hSigWf, _, hParseE, _, _, _, _, hLean⟩ := hSound
  unfold extractSurfaceFromFiles at h
  cases hChk : checkSurfaceFiles files root fuel with
  | error _ => rw [hChk] at h; cases h
  | ok surfaceRep =>
      rw [hChk] at h; dsimp only at h
      cases hExt : extractFromReport surfaceRep.coreReport entry fuel verify allowErasedAssumptions liftBool with
      | error _ => rw [hExt] at h; cases h
      | ok extOut =>
          rw [hExt] at h
          injection h with hOut; subst hOut
          obtain ⟨_, _, _, _, hElab, _, _⟩ := checkSurfaceFiles_sound hChk
          obtain ⟨body, hLook, hToIR⟩ := extractFromReport_toIR (fun cd hcd => (hElab cd hcd).1) hExt
          rw [hTy] at hLook
          exact ⟨hGraph, hParse, hMatch, hSigWf, hParseE, hLean,
            extractWith_semantic_adequacy hAF hSigWf hLook hToIR⟩

end Feijoa.Bridge
