module

public import Feijoa.Syntax.Subst

@[expose] public section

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
  | .var i, .var j => if i.val = j.val then true else false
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

/-- Each equation of a clause moved down to scope `d` by `edown0`, in order, a reflexive `0 = 0`
    dropped. Plain recursion: `List.filterMap` compiles to `List.filterMapTR`, which collects into an array
    first. It equals `C.filterMap edown0` (`down0_eq`). -/
def down0 {d : Nat} : List (DimEqn (d + 1)) → List (DimEqn d)
  | [] => []
  | e :: C =>
      match edown0 e with
      | some e' => e' :: down0 C
      | none => down0 C

/-! ### The cofibration solver (issues #124, #152, #321, #364)

Each function below is plain, first-order code. It is the one definition of what it computes,
with no reference twin: the proofs in `Sound.lean` relate it to the declarative forms
(`cofNf_cand`, `cofSolveFast_map_toDSub`, `entailsFast_eq`, `faceSubsts_eq`). Its cost is
measured by the `[#125]` allocation ladders in `tests/boundaries.sh` (`#301h`, `#301s/#152`),
not proved (#364). A list operation that core would compile to an array-based loop
(`List.filterMap`, `List.foldr`) or that would need a closure is written out by hand. -/

/-- `(xs.filter keep0).map down0` in one pass (`keepDown0_eq`). -/
def keepDown0 {d : Nat} : List (List (DimEqn (d + 1))) → List (List (DimEqn d))
  | [] => []
  | C :: xs =>
      match keep0 C with
      | true => down0 C :: keepDown0 xs
      | false => keepDown0 xs

/-- `ys.map (C ++ ·) ++ rest` (`prefixOnto_eq`). -/
def prefixOnto {α : Type} (C : List α) : List (List α) → List (List α) → List (List α)
  | [], rest => rest
  | C' :: ys, rest => (C ++ C') :: prefixOnto C ys rest

/-- `xs.flatMap fun C => ys.map (C ++ ·)` (`productNf_eq`). -/
def productNf {α : Type} : List (List α) → List (List α) → List (List α)
  | [], _ => []
  | C :: xs, ys => prefixOnto C ys (productNf xs ys)

/-- Quantifier-eliminating disjunctive normal form of a cofibration. Each child's normal form is
    computed once. Its equations are `cofNf_ceq`, `cofNf_cor`, `cofNf_cand` and `cofNf_call`. -/
def cofNf {d : Nat} : Cof d → List (List (DimEqn d))
  | .ceq r s => [[(r, s)]]
  | .cor a b => cofNf a ++ cofNf b
  | .cand a b => productNf (cofNf a) (cofNf b)
  | .call a => keepDown0 (cofNf a)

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

def DimUnifier.substDim {d : Nat} (θ : DimUnifier d) : Dim d → Dim d
  | .zero => .zero
  | .one => .one
  | .var i => θ.vals[i.val]'(by rw [θ.hsize]; exact i.isLt)

/-- Replace every `.var n` among the first `k` slots by `t`: one step per slot, `k` in all. A
    slot holding `.var n` is overwritten with `vals.set`. When the array is shared (the solver
    keeps the unifier it branches from), the first `set` copies it once, in time linear in `d`,
    and later `set`s write to the copy in place. Its one caller `DimUnifier.assign` starts it at
    `k = d`, so the copy stays within a constant factor of the loop. -/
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

/-- Replace every `.var n` in the unifier by `t`: one `assignUnifierLoop` pass over all `d`
    slots. -/
def DimUnifier.assign {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) : DimUnifier d :=
  let r := assignUnifierLoop n t d θ.vals θ.hsize (Nat.le_refl d)
  ⟨r.1, r.2⟩

/-- Zero-closure dimension-equation unifier over `DimUnifier d` (`none` when `0 = 1`): one
    comparison per equation, and one `DimUnifier.assign` pass for each equation that binds a
    variable. It agrees with `cofSolve` (`cofSolveFast_map_toDSub`). -/
def cofSolveFast {d : Nat} : DimUnifier d → List (DimEqn d) → Option (DimUnifier d)
  | θ, [] => some θ
  | θ, (r, s) :: rest =>
      let r' := θ.substDim r
      let s' := θ.substDim s
      match dimEqb r' s' with
      | true => cofSolveFast θ rest
      | false =>
          match r', s' with
          | .var n, t => cofSolveFast (θ.assign n t) rest
          | .zero, .var n => cofSolveFast (θ.assign n .zero) rest
          | .one, .var n => cofSolveFast (θ.assign n .one) rest
          | .zero, .one => none
          | .one, .zero => none
          | .zero, .zero => cofSolveFast θ rest
          | .one, .one => cofSolveFast θ rest

/-- Whether the unifier `θ` satisfies some clause of the goal's normal form, each equation
    compared in constant time. -/
def goalSatisfied {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) : Bool :=
  aNf.any fun D => D.all fun e => dimEqb (θ.substDim e.1) (θ.substDim e.2)

/-- Short-circuiting incremental DFS across the normal forms `Ds` of a face context, pruning
    inconsistent partial conjunctions immediately without materializing `choices Ds`: at an inner
    node, one `cofSolveFast` per clause of the next face, and at a leaf one `goalSatisfied`. A
    clause whose equations are unsolvable under `θ` ends its branch at once. -/
def entailsDfs {d : Nat} (aNf : List (List (DimEqn d))) :
    List (List (List (DimEqn d))) → DimUnifier d → Bool
  | [], θ => goalSatisfied aNf θ
  | D :: Ds, θ => D.all fun C =>
      match cofSolveFast θ C with
      | none => true
      | some θ' => entailsDfs aNf Ds θ'

/-- `Φ.map cofNf` by plain recursion (`cofNfList_eq`); `List.map` compiles to `List.mapTR`. -/
def cofNfList {d : Nat} : FaceCtx d → List (List (List (DimEqn d)))
  | [] => []
  | φ :: Φ => cofNf φ :: cofNfList Φ

/-- The identity unifier's slots from `acc.size` on: one `push` per slot. Each call passes on its
    only reference to `acc`, so each `push` writes in place. -/
def mkUnifierIdLoop (d : Nat) : (rem : Nat) → (acc : Array (Dim d)) →
    acc.size + rem = d → { out : Array (Dim d) // out.size = d }
  | 0, acc, h => ⟨acc, by omega⟩
  | rem + 1, acc, h =>
      mkUnifierIdLoop d rem (acc.push (.var ⟨acc.size, by omega⟩)) (by simp; omega)

/-- The identity unifier, in an array allocated with capacity `d`. -/
def DimUnifier.id (d : Nat) : DimUnifier d :=
  let r := mkUnifierIdLoop d d (Array.mkEmpty d) (by simp)
  ⟨r.1, r.2⟩

/-- Fast zero-closure decision procedure for Cartesian cofibration entailment `Φ ⊢ a`: the
    normal forms of the goal and of each face, computed once, the identity unifier, and the
    search. Every face is normalised before the search starts, so a context whose early face is
    unsolvable still pays for the later faces' normal forms; in exchange the search never
    recomputes a normal form at a visit. It equals `entailsSpec` (`entailsFast_eq`). -/
def entailsFast (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  entailsDfs (cofNf a) (cofNfList Φ) (DimUnifier.id d)

/-- Executable decision procedure for Cartesian cofibration entailment `Φ ⊢ a`. -/
def entailsDec (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  entailsFast d Φ a

/-- Executable decision procedure for cofibration equivalence `Φ ⊢ a ↔ b`: the two entailments,
    the second only when the first holds. -/
def cofEqDec (d : Nat) (Φ : FaceCtx d) (a b : Cof d) : Bool :=
  entailsDec d (a :: Φ) b && entailsDec d (b :: Φ) a

/-! ### The branches of a face context, for conversion (issue #321)

Conversion under a face context `Φ` compares the two sides once under each unifier that solves a
branch of `choices (Φ.map cofNf)`. `faceSubsts` lists those unifiers with the array unifier and
the same pruning search as `entailsDfs`, so a partial branch that is already unsolvable is
dropped before its extensions are listed (issue #301), and a binding costs one `d`-slot array
pass instead of a composition of `DSub` closures that makes each later lookup slower. -/

/-- `xs.foldr f init` by plain recursion (`listFoldr_eq`). Core's `List.foldr` compiles to
    `List.foldrTR`, which copies the list into an array first. -/
@[specialize] def listFoldr {α β : Type} (f : α → β → β) (init : β) : List α → β
  | [] => init
  | x :: xs => f x (listFoldr f init xs)

/-- Interpret an array-backed `DimUnifier d` as a function substitution `DSub d d`: one array
    read per variable. -/
def DimUnifier.toDSub {d : Nat} (θ : DimUnifier d) : DSub d d :=
  fun i => θ.vals[i.val]'(by rw [θ.hsize]; exact i.isLt)

/-- The unifiers of the branches of `choices Ds` that are solvable under `θ`, in order, put before
    `rest`. At an inner node, one `cofSolveFast` per clause of the next face; a clause whose
    equations are unsolvable under `θ` ends its branch at once. The search visits the same nodes
    as `entailsDfs` when that search does not stop early. -/
def consistentSubsts {d : Nat} :
    List (List (List (DimEqn d))) → DimUnifier d → List (DSub d d) → List (DSub d d)
  | [], θ, rest => θ.toDSub :: rest
  | D :: Ds, θ, rest => listFoldr (fun C acc =>
      match cofSolveFast θ C with
      | none => acc
      | some θ' => consistentSubsts Ds θ' acc) rest D

/-- The unifiers of the solvable branches of a face context, in the order of `choices`: the
    normal form of each face, computed once, the identity unifier, and the search. It equals
    `(consistentChoices (Φ.map cofNf)).filterMap (cofSolve DSub.id)` (`faceSubsts_eq`). -/
def faceSubsts (d : Nat) (Φ : FaceCtx d) : List (DSub d d) :=
  consistentSubsts (cofNfList Φ) (DimUnifier.id d) []

end Feijoa.Rules
