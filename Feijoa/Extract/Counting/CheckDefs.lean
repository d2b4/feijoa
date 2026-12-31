import Feijoa.Extract.Counting.ToTermDefs
import Feijoa.Kernel.Check.Defs

/-!
# Checking that a Feijoa function counts a program (ADR-33)

`ExtractedProg.checkSteps` compares the definitions of a checked module with the ones that Feijoa would
write for a program. `CheckSound.lean` proves what a success means.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Kernel

/-- A definition that a term relies on. -/
inductive StepNeed where
  | lib {A : IRTy} : StepLib A → StepNeed
  | named {A : IRTy} : Nat → FjExpr [] A → StepNeed

/-- What `e` relies on, before `rest`. A definition stands after those that it relies on itself. -/
def FjExpr.needs : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → List StepNeed → List StepNeed
  | _, _, .lib l, rest => .lib l :: rest
  | _, _, .named i e, rest => e.needs (.named i e :: rest)
  | _, _, .var _, rest | _, _, .unitLit, rest | _, _, .bLit _, rest | _, _, .nLit _, rest | _, _, .nil, rest => rest
  | _, _, .succ e, rest | _, _, .fst e, rest | _, _, .snd e, rest | _, _, .inl e, rest | _, _, .inr e, rest
  | _, _, .lam e, rest => e.needs rest
  | _, _, .pair a b, rest | _, _, .cons a b, rest | _, _, .app a b, rest => a.needs (b.needs rest)
  | _, _, .ite a b c, rest | _, _, .natRec a b c, rest | _, _, .sumRec a b c, rest
  | _, _, .listRec a b c, rest => a.needs (b.needs (c.needs rest))

/-- A function of `lib/`, with its type. -/
abbrev AnyLib := (A : IRTy) × StepLib A

/-- The functions of `lib/` that `l` calls, the first ones first, and `l` itself. -/
def StepLib.closure : {A : IRTy} → StepLib A → List AnyLib
  | _, .op .add => [⟨_, .op .add⟩]
  | _, .op .sub => [⟨_, .op .sub⟩]
  | _, .op .mul => [⟨_, .op .add⟩, ⟨_, .op .mul⟩]
  | _, .op .pow => [⟨_, .op .add⟩, ⟨_, .op .mul⟩, ⟨_, .op .pow⟩]
  | _, .op .div => [⟨_, .divMod⟩, ⟨_, .op .div⟩]
  | _, .op .mod => [⟨_, .op .sub⟩, ⟨_, .divMod⟩, ⟨_, .op .mod⟩]
  | _, .divMod => [⟨_, .divMod⟩]
  | _, .powRun =>
      [⟨_, .op .add⟩, ⟨_, .op .sub⟩, ⟨_, .op .mul⟩, ⟨_, .divMod⟩, ⟨_, .op .div⟩, ⟨_, .op .mod⟩, ⟨_, .op .pow⟩, ⟨_, .powRun⟩]
  | _, .tick A => [⟨_, .op .add⟩, ⟨_, .tick A⟩]
  | _, .bnd A B => [⟨_, .op .add⟩, ⟨_, .bnd A B⟩]
  | _, .resume A => [⟨_, .resume A⟩]
  | _, .stopTwice A =>
      [⟨_, .op .add⟩, ⟨_, .tick A⟩,
        ⟨_, .bnd (.sum A (.sum .unit (.arr A (.pair .nat A)))) A⟩, ⟨_, .bnd A A⟩, ⟨_, .resume A⟩, ⟨_, .stopTwice A⟩]
  | _, .stopFold A =>
      [⟨_, .op .add⟩, ⟨_, .tick A⟩,
        ⟨_, .bnd (.sum A (.sum .unit (.arr A (.pair .nat A)))) A⟩, ⟨_, .bnd A A⟩, ⟨_, .resume A⟩, ⟨_, .stopTwice A⟩, ⟨_, .stopFold A⟩]

/-- Whether two types are equal. It takes one step for each node that both have, with a proof (`Feijoa.Cost`),
    which the derived test for equality can't have. -/
def IRTy.same : IRTy → IRTy → Bool
  | .unit, .unit | .bool, .bool | .nat, .nat => true
  | .pair A B, .pair A' B' | .sum A B, .sum A' B' | .arr A B, .arr A' B' => A.same A' && B.same B'
  | .list A, .list A' => A.same A'
  | _, _ => false

/-- Whether two functions of `lib/` are the same. -/
def StepLib.same {A B : IRTy} : StepLib A → StepLib B → Bool
  | .op o, .op o' => o = o'
  | .divMod, .divMod | .powRun, .powRun => true
  | .tick A, .tick A' | .resume A, .resume A' | .stopTwice A, .stopTwice A' | .stopFold A, .stopFold A' => A.same A'
  | .bnd A B, .bnd A' B' => A.same A' && B.same B'
  | _, _ => false

def isSeen (x : AnyLib) : List AnyLib → Bool
  | [] => false
  | y :: seen => x.2.same y.2 || isSeen x seen

/-- `libs`, and those of the list that are not among them. -/
def addLibs : List AnyLib → List AnyLib → List AnyLib
  | [], seen => seen
  | x :: libs, seen => addLibs libs (if isSeen x seen then seen else x :: seen)

/-- Each function of `lib/` once. -/
def libsOf : List StepNeed → List AnyLib → List AnyLib
  | [], seen => seen
  | .named _ _ :: rest, seen => libsOf rest seen
  | .lib l :: rest, seen => libsOf rest (addLibs l.closure seen)

/-- Whether the kernel finds that the function in `lib/` equals `StepLib.def`. -/
def StepLib.check (fuel : Nat) (S : Sig) (N : StepNames) {A : IRTy} (l : StepLib A) : Bool :=
  letI : GlueCmp := .asWritten
  match checkType (d := 0) fuel S [] .nil (l.quote N) A.toTy with
  | .ok () =>
      match convTm (d := 0) fuel S [] .nil (l.quote N) (l.def.core N 0 rfl) A.toTy with
      | .ok true => true
      | _ => false
  | _ => false

/-- The declaration that a definition of the generated module has to be. -/
def FjExpr.decl (N : StepNames) {A : IRTy} (e : FjExpr [] A) : Decl := ⟨A.toTy, .defDecl (e.core N 0 rfl), 0⟩

/-- Why a function does not count a program. -/
inductive StepsErr where
  /-- `lib/` has another function than the one that this version of Feijoa knows. -/
  | lib (l : AnyLib)
  /-- The definition with this number is missing or differs. -/
  | named (i : Nat)

/-- **Check that the definition with the number `p.stepTerm.2`, in `S`, counts the program `p`.** -/
def ExtractedProg.checkSteps (fuel : Nat) (S : Sig) (N : StepNames) (p : ExtractedProg) : Except StepsErr Unit := do
  let t := p.stepTerm
  let needs := (FjExpr.named (Γ := []) t.2 t.1).needs []
  needs.forM fun
    | .lib _ => .ok ()
    | .named i e => if S.lookup (N.named i) = some (e.decl N) then .ok () else .error (.named i)
  (libsOf needs []).forM fun l => if l.2.check fuel S N then .ok () else .error (.lib l)

end Feijoa.Extract
