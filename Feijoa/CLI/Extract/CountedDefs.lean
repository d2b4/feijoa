import Feijoa.CLI.Extract.Defs
import Feijoa.Extract.Counting.Print

/-!
# `feijoa extract --steps-module` and `--counted-by` (ADR-33)

`stepsModuleOf` writes the module that counts the steps of an extracted entry. `checkCountedBy` checks that a
function in a checked project is such a counting function. `Counted.lean` proves what a success means.
-/

namespace Feijoa.CLI

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Extract

/-- The name of the counting function of `entry`: its last part and `_steps`. -/
def stepsFunName (entry : String) : String :=
  ((entry.splitOn ".").getLast?.getD entry) ++ "_steps"

/-- The text of the module `modName`, which counts the steps of the program `prog` of `entry`. -/
def stepsModuleOf (modName entry : String) (prog : ExtractedProg) : String :=
  prog.stepsModule modName ["Foundations.Naturals", "Programs.Steps"] entry (stepsFunName entry)

/-- Why `checkCountedBy` refuses. -/
inductive CountedByErr where
  | invalidName (counter : String)
  | notFound (counter : String)
  /-- The project does not have this function of `lib/`. -/
  | libMissing (name : String)
  /-- This function of `lib/` is not the one that this version of Feijoa knows. -/
  | libDiffers (name : String)
  /-- The definition with this number, of the ones up to `last`, is not the one that Feijoa writes. -/
  | differs (counter : String) (i last : Nat)

/-- The number of a function of `lib/` in the project. -/
def libId (syms : List SymEntry) {A : IRTy} (l : StepLib A) : Except CountedByErr DeclId :=
  let (mod, name) := l.libName
  match lookupEntrySym syms (mod.map String.toList) name.toList with
  | some sym => .ok sym.declId
  | none => .error (.libMissing (".".intercalate (mod ++ [name])))

/-- Where the definitions are that a counting function is written with. Those of the generated module follow
    one another, so the definition number `i` is at `first + i`. -/
def stepNamesOf (syms : List SymEntry) (first : DeclId) : Except CountedByErr StepNames := do
  return {
    add := ← libId syms (.op .add)
    sub := ← libId syms (.op .sub)
    mul := ← libId syms (.op .mul)
    div := ← libId syms (.op .div)
    mod := ← libId syms (.op .mod)
    pow := ← libId syms (.op .pow)
    divMod := ← libId syms .divMod
    powRun := ← libId syms .powRun
    tick := ← libId syms (.tick .nat)
    bnd := ← libId syms (.bnd .nat .nat)
    resume := ← libId syms (.resume .nat)
    stopTwice := ← libId syms (.stopTwice .nat)
    stopFold := ← libId syms (.stopFold .nat)
    first }

/-- **Check that the function `counter`, in a checked project, counts the steps of `prog`.** -/
def checkCountedBy (fuel : Nat) (report : CheckCharReport) (prog : ExtractedProg) (counter : String) :
    Except CountedByErr Unit :=
  match parseQualifiedEntry counter with
  | none => .error (.invalidName counter)
  | some (mod, name) =>
      match lookupEntrySym report.syms mod name with
      | none => .error (.notFound counter)
      | some sym =>
          let last := prog.stepTerm.2
          if last ≤ sym.declId then
            match stepNamesOf report.syms (sym.declId - last) with
            | .error e => .error e
            | .ok names =>
                match prog.checkSteps fuel report.sig names with
                | .ok () => .ok ()
                | .error (.lib l) => .error (.libDiffers (".".intercalate (l.2.libName.1 ++ [l.2.libName.2])))
                | .error (.named i) => .error (.differs counter i last)
          else .error (.differs counter 0 last)

/-- Why `extract --counted-by` fails: the entry has no program, or the function does not count it. -/
inductive CountedErr where
  | extract (err : ExtractFileErr)
  | counted (err : CountedByErr)

/-- `feijoa extract --counted-by`: check the project, extract `entry`, and check that `counter` counts it. -/
def countedByFromFiles (files : ModulePath → Option String) (root : ModulePath) (entry counter : String)
    (fuel : Nat) (allowErasedAssumptions liftBool : Bool) : Except CountedErr ExtractSurfaceFileOutput :=
  match extractSurfaceFromFiles files root entry fuel false allowErasedAssumptions liftBool with
  | .error e => .error (.extract e)
  | .ok out =>
      match checkCountedBy fuel out.surfaceReport.coreReport out.prog counter with
      | .error e => .error (.counted e)
      | .ok () => .ok out

def diagnosticOfCountedByErr (entry : String) : CountedByErr → Diagnostic
  | .invalidName c =>
      { severity := .error, stage := .cli, code := "INVALID_ENTRY", declaration := some c,
        message := s!"invalid qualified name '{c}' after --counted-by; expected 'Module.decl'", kind := .usage }
  | .notFound c =>
      { severity := .error, stage := .extract, code := "ENTRY_NOT_FOUND", declaration := some c,
        message := s!"declaration '{c}' not found in checked module graph" }
  | .libMissing n =>
      { severity := .error, stage := .extract, code := "NOT_COUNTED", declaration := some entry,
        message := s!"the project has no '{n}', which every module that --steps-module writes imports" }
  | .libDiffers n =>
      { severity := .error, stage := .extract, code := "NOT_COUNTED", declaration := some entry,
        message := s!"'{n}' is not the function that this version of feijoa writes counting functions with" }
  | .differs c i last =>
      let what := if i = last then s!"'{c}'" else s!"loop {i + 1} of '{c}'"
      { severity := .error, stage := .extract, code := "NOT_COUNTED", declaration := some entry,
        message := s!"{what} is not the function that counts the steps of '{entry}'; write its module again with --steps-module" }

def diagnosticOfCountedErr (entry : String) : CountedErr → Diagnostic
  | .extract e => diagnosticOfExtractFileErr e
  | .counted e => diagnosticOfCountedByErr entry e

end Feijoa.CLI
