import Feijoa.CLI.Extract.Sound
import Feijoa.CLI.Extract.CountedDefs
import Feijoa.Extract.Counting.CheckSound

/-!
# What `feijoa extract --counted-by` proves (ADR-33)

`countedByFromFiles_sound` is about the call that `Main.lean` makes. The function that it accepts returns, for
all inputs, the steps that `feijoa extract --run --steps` prints and the result of the extracted program. So a
theorem in the project about the first part of that function is a theorem about the steps of the program.
-/

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend
open Feijoa.Extract

theorem stepNamesOf_named {syms : List SymEntry} {first : DeclId} {N : StepNames}
    (h : stepNamesOf syms first = .ok N) (i : Nat) : N.named i = first + i := by
  simp only [stepNamesOf, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (injection h with h; subst h; rfl)

/-- **A function that `checkCountedBy` accepts counts the program.** -/
theorem checkCountedBy_sound {report : CheckCharReport} (hSig : SigWf report.sig) {fuel : Nat}
    {prog : ExtractedProg} {counter : String} (h : checkCountedBy fuel report prog counter = .ok ()) :
    ∃ mod name sym, parseQualifiedEntry counter = some (mod, name) ∧
      lookupEntrySym report.syms mod name = some sym ∧
      ∀ (xs : SrcArgs prog.sig.inputs) (vals : HostArgs prog.sig.inputs), RepArgs xs vals →
        TmEq report.sig [] .nil (applyArgs (.const sym.declId) xs)
          ((DataTy.pair .nat prog.sig.output).reify (prog.ir.runSteps prog.sig vals))
          (DataTy.pair .nat prog.sig.output).toTy := by
  unfold checkCountedBy at h
  split at h
  · contradiction
  next mod name hName =>
  split at h
  · contradiction
  next sym hSym =>
  dsimp only at h
  split at h
  next hLe =>
    split at h
    · contradiction
    next N hN =>
    split at h
    next hOk =>
      refine ⟨mod, name, sym, hName, hSym, fun xs vals hx => ?_⟩
      have := prog.checkSteps_sound hSig hOk xs vals hx
      rwa [stepNamesOf_named hN, Nat.sub_add_cancel hLe] at this
    · contradiction
    · contradiction
  · contradiction

/-- **`feijoa extract --counted-by`:** on success, the entry has the extracted program `out.prog`, as
    `extractSurfaceFromFiles_sound` says, and `counter` is a function of the checked project that returns, for
    all inputs, the number of steps of that program and its result. -/
theorem countedByFromFiles_sound {files : ModulePath → Option String} {root : ModulePath}
    {entry counter : String} {fuel : Nat} {allowErasedAssumptions liftBool : Bool}
    {out : ExtractSurfaceFileOutput}
    (h : countedByFromFiles files root entry counter fuel allowErasedAssumptions liftBool = .ok out) :
    extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool = .ok out ∧
    ∃ mod name sym, parseQualifiedEntry counter = some (mod, name) ∧
      lookupEntrySym out.surfaceReport.coreReport.syms mod name = some sym ∧
      ∀ (xs : SrcArgs out.prog.sig.inputs) (vals : HostArgs out.prog.sig.inputs), RepArgs xs vals →
        TmEq out.surfaceReport.coreReport.sig [] .nil (applyArgs (.const sym.declId) xs)
          ((DataTy.pair .nat out.prog.sig.output).reify (out.prog.ir.runSteps out.prog.sig vals))
          (DataTy.pair .nat out.prog.sig.output).toTy := by
  unfold countedByFromFiles at h
  split at h
  · contradiction
  next o hExt =>
  split at h
  · contradiction
  next hOk =>
  injection h with h
  subst h
  exact ⟨hExt, checkCountedBy_sound (extractSurfaceFromFiles_sound hExt).2.2.2.1 hOk⟩

end Feijoa.CLI
