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

def dimEqb {d : Nat} : Dim d → Dim d → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var i, .var j => Nat.beq i.val j.val
  | _, _ => false

def dimIsVar0 {d : Nat} : Dim (d + 1) → Bool
  | .var ⟨0, _⟩ => true
  | _ => false

def dimDown0 {d : Nat} : Dim (d + 1) → Option (Dim d)
  | .zero => some .zero
  | .one => some .one
  | .var ⟨0, _⟩ => none
  | .var ⟨k + 1, hk⟩ => some (.var ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

def eshift {d : Nat} (e : DimEqn d) : DimEqn (d + 1) := (e.1.dshift, e.2.dshift)
def isRefl0 {d : Nat} (e : DimEqn (d + 1)) : Bool := dimIsVar0 e.1 && dimIsVar0 e.2
def mentions0 {d : Nat} (e : DimEqn (d + 1)) : Bool := dimIsVar0 e.1 || dimIsVar0 e.2
def keep0 {d : Nat} (C : List (DimEqn (d + 1))) : Bool :=
  C.all fun e => isRefl0 e || !mentions0 e

def edown0 {d : Nat} (e : DimEqn (d + 1)) : Option (DimEqn d) :=
  if isRefl0 e then none
  else
    match dimDown0 e.1, dimDown0 e.2 with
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

/-- Reference dimension-equation unifier over `DSub d d` (`none` when `0 = 1`). -/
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

/-- The branches of `choices Ds` that `cofSolve` solves, in the same order, given the solved prefix
    `pre` and its unifier `θ`. A partial branch whose equations are already unsolvable is dropped
    before its extensions are listed, so a face context holding `k` copies of `i = 0 ∨ i = 1` lists
    `2` branches instead of `2 ^ k` (issue #301). Invariant: `cofSolve DSub.id pre = some θ`; under
    it the result is `((choices Ds).map (pre ++ ·)).filter` solvable (`consistentChoicesFrom_eq`). -/
def consistentChoicesFrom {d : Nat} (θ : DSub d d) (pre : List (DimEqn d)) :
    List (List (List (DimEqn d))) → List (List (DimEqn d))
  | [] => [pre]
  | D :: Ds => D.flatMap fun C =>
      match cofSolve θ C with
      | none => []
      | some θ' => consistentChoicesFrom θ' (pre ++ C) Ds

/-- `choices Ds` without the branches `cofSolve DSub.id` rejects (`consistentChoices_eq`). -/
def consistentChoices {d : Nat} (Ds : List (List (List (DimEqn d)))) : List (List (DimEqn d)) :=
  consistentChoicesFrom DSub.id [] Ds

def branchOk {d : Nat} (a : Cof d) (C : List (DimEqn d)) : Bool :=
  match cofSolve DSub.id C with
  | none => true
  | some θ =>
      (cofNf a).any fun D => D.all fun e => decide (e.1.subst θ = e.2.subst θ)

/-- Reference specification for Cartesian cofibration entailment `Φ ⊢ a` via full DNF enumeration. -/
def entailsSpec (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  (choices (Φ.map cofNf)).all (branchOk a)

/-! ### Zero-Closure Array-Backed Unifier (`DimUnifier`, `cofSolveFast`) & Incremental DFS (`entailsFast`) -/

/-- Defunctionalized array-backed dimension substitution `Fin d → Dim d` with statically
    verified length (`vals.size = d`), eliminating `DSub.comp` closures, `Fin.cases`, and `decide`. -/
structure DimUnifier (d : Nat) where
  vals : Array (Dim d)
  hsize : vals.size = d

def mkUnifierIdLoop (d : Nat) : (rem : Nat) → (acc : Array (Dim d)) →
    acc.size + rem = d → { out : Array (Dim d) // out.size = d }
  | 0, acc, h => ⟨acc, by omega⟩
  | rem + 1, acc, h =>
      mkUnifierIdLoop d rem (acc.push (.var ⟨acc.size, by omega⟩)) (by simp; omega)

def DimUnifier.id (d : Nat) : DimUnifier d :=
  let ⟨vals, hsize⟩ := mkUnifierIdLoop d d (Array.mkEmpty d) (by simp)
  ⟨vals, hsize⟩

def DimUnifier.substDim {d : Nat} (θ : DimUnifier d) : Dim d → Dim d
  | .zero => .zero
  | .one => .one
  | .var i => θ.vals[i.val]'(by rw [θ.hsize]; exact i.isLt)

def assignUnifierLoop {d : Nat} (n : Fin d) (t : Dim d) :
    (k : Nat) → (vals : Array (Dim d)) → vals.size = d → k ≤ d →
    { out : Array (Dim d) // out.size = d }
  | 0, vals, hsize, _ => ⟨vals, hsize⟩
  | k + 1, vals, hsize, hk =>
      have hlt : k < vals.size := by omega
      match vals[k] with
      | .var m =>
          if Nat.beq m.val n.val then
            assignUnifierLoop n t k (vals.set k t) (by simp [hsize]) (by omega)
          else
            assignUnifierLoop n t k vals hsize (by omega)
      | _ => assignUnifierLoop n t k vals hsize (by omega)

def DimUnifier.assign {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) : DimUnifier d :=
  let ⟨vals', hsize'⟩ := assignUnifierLoop n t d θ.vals θ.hsize (Nat.le_refl d)
  ⟨vals', hsize'⟩

/-- Zero-closure dimension-equation unifier over `DimUnifier d` (`none` when `0 = 1`). -/
def cofSolveFast {d : Nat} : DimUnifier d → List (DimEqn d) → Option (DimUnifier d)
  | θ, [] => some θ
  | θ, (r, s) :: rest =>
      let r' := θ.substDim r
      let s' := θ.substDim s
      if dimEqb r' s' then cofSolveFast θ rest
      else
        match r', s' with
        | .var n, t => cofSolveFast (θ.assign n t) rest
        | .zero, .var n => cofSolveFast (θ.assign n .zero) rest
        | .one, .var n => cofSolveFast (θ.assign n .one) rest
        | .zero, .one => none
        | .one, .zero => none
        | .zero, .zero => cofSolveFast θ rest
        | .one, .one => cofSolveFast θ rest

def goalSatisfied {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) : Bool :=
  aNf.any fun D => D.all fun e => dimEqb (θ.substDim e.1) (θ.substDim e.2)

/-- Short-circuiting incremental DFS across `Φ`, pruning inconsistent partial conjunctions immediately
    without materializing `choices (Φ.map cofNf)` or recomputing `cofNf a` per branch. -/
def entailsDfs {d : Nat} (aNf : List (List (DimEqn d))) : FaceCtx d → DimUnifier d → Bool
  | [], θ => goalSatisfied aNf θ
  | φ :: Φ, θ =>
      (cofNf φ).all fun C =>
        match cofSolveFast θ C with
        | none => true
        | some θ' => entailsDfs aNf Φ θ'
termination_by structural Φ => Φ

/-- Fast zero-closure decision procedure for Cartesian cofibration entailment `Φ ⊢ a`. -/
def entailsFast (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  entailsDfs (cofNf a) Φ (DimUnifier.id d)

/-- Executable decision procedure for Cartesian cofibration entailment `Φ ⊢ a`. -/
def entailsDec (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  entailsFast d Φ a

/-- Executable decision procedure for cofibration equivalence `Φ ⊢ a ↔ b`. -/
def cofEqDec (d : Nat) (Φ : FaceCtx d) (a b : Cof d) : Bool :=
  entailsDec d (a :: Φ) b && entailsDec d (b :: Φ) a


end Feijoa.Rules
