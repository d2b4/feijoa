import Feijoa.Syntax.Subst

namespace Feijoa.Rules

open Feijoa.Syntax

/-- A single dimension equality atom `(r, s)` in scope `d`. -/
abbrev DimEqn (d : Nat) := Dim d × Dim d

def eqc {d : Nat} (e : DimEqn d) : Cof d := .ceq e.1 e.2

def conj {d : Nat} : List (DimEqn d) → Cof d
  | [] => .ctop
  | e :: C => .cand (eqc e) (conj C)

def dnf {d : Nat} : List (List (DimEqn d)) → Cof d
  | [] => .cbot
  | C :: Ds => .cor (conj C) (dnf Ds)

def eshift {d : Nat} (e : DimEqn d) : DimEqn (d + 1) := (e.1.dshift, e.2.dshift)
def isRefl0 {d : Nat} (e : DimEqn (d + 1)) : Bool := e.1.isVar0 && e.2.isVar0
def mentions0 {d : Nat} (e : DimEqn (d + 1)) : Bool := e.1.isVar0 || e.2.isVar0
def keep0 {d : Nat} (C : List (DimEqn (d + 1))) : Bool :=
  C.all fun e => isRefl0 e || !mentions0 e

def edown0 {d : Nat} (e : DimEqn (d + 1)) : Option (DimEqn d) :=
  if isRefl0 e then none
  else
    match e.1.down0, e.2.down0 with
    | some r, some s => some (r, s)
    | _, _ => none

def down0 {d : Nat} (C : List (DimEqn (d + 1))) : List (DimEqn d) := C.filterMap edown0

/-- Quantifier-eliminating disjunctive normal form of a cofibration. -/
def cofNf {d : Nat} : Cof d → List (List (DimEqn d))
  | .ceq r s => [[(r, s)]]
  | .cor a b => cofNf a ++ cofNf b
  | .cand a b => (cofNf a).flatMap fun C => (cofNf b).map (C ++ ·)
  | .call a => ((cofNf a).filter keep0).map down0


def dassign {d : Nat} (n : Fin d) (t : Dim d) : DSub d d :=
  fun m => if m = n then t else .var m

def assign {d : Nat} (θ : DSub d d) (n : Fin d) (t : Dim d) : DSub d d :=
  DSub.comp (dassign n t) θ

/-- Unify a finite conjunction of dimension equations into a substitution `θ : DSub d d`,
    or return `none` when `0 = 1` (inconsistent face). Uses constructive `DecidableEq`. -/
def cofSolve {d : Nat} : DSub d d → List (DimEqn d) → Option (DSub d d)
  | θ, [] => some θ
  | θ, (r, s) :: rest =>
      let r' := r.subst θ
      let s' := s.subst θ
      if r' = s' then cofSolve θ rest
      else
        match r', s' with
        | .var n, t => cofSolve (assign θ n t) rest
        | .zero, .var n => cofSolve (assign θ n .zero) rest
        | .one, .var n => cofSolve (assign θ n .one) rest
        | .zero, .one => none
        | .one, .zero => none
        | .zero, .zero => cofSolve θ rest
        | .one, .one => cofSolve θ rest

/-- Cartesian product of disjunctive normal form clauses across a face context. -/
def choices {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | D :: Ds => D.flatMap fun C => (choices Ds).map (C ++ ·)

def branchOk {d : Nat} (a : Cof d) (C : List (DimEqn d)) : Bool :=
  match cofSolve DSub.id C with
  | none => true
  | some θ =>
      (cofNf a).any fun D => D.all fun e => decide (e.1.subst θ = e.2.subst θ)

/-- Executable decision procedure for Cartesian cofibration entailment `Φ ⊢ a`. -/
def entailsDec (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  (choices (Φ.map cofNf)).all (branchOk a)

/-- Executable decision procedure for cofibration equivalence `Φ ⊢ a ↔ b`. -/
def cofEqDec (d : Nat) (Φ : FaceCtx d) (a b : Cof d) : Bool :=
  entailsDec d (a :: Φ) b && entailsDec d (b :: Φ) a


end Feijoa.Rules
