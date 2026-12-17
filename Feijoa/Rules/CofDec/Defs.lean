import Feijoa.Syntax.Subst
import Feijoa.Syntax.Tick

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

def down0 {d : Nat} (C : List (DimEqn (d + 1))) : List (DimEqn d) := C.filterMap edown0

/-! ### Counted sources of the cofibration solver (issue #124, ADR-22)

Each function below is written once over any `MonadTick` monad, with one tick per unit of work.
Production runs it in `Id` (`cofNf`, `cofSolveFast`, `entailsDec`, `cofEqDec` and their helpers are
`Id.run` of these sources); `Feijoa/Cost/CofDec.lean` runs the same source in `Feijoa.Cost` and
proves the counts. The list helpers make every list operation the solver performs a counted step. -/

/-- `xs ++ ys`, counted: one step per element of `xs`, and one for the end. -/
@[specialize] def listAppendM {m : Type → Type} [Monad m] [MonadTick m] {α : Type} :
    List α → List α → m (List α)
  | [], ys => do MonadTick.tick; pure ys
  | x :: xs, ys => do MonadTick.tick; let r ← listAppendM xs ys; pure (x :: r)

/-- `xs.all`, counted: one step per element looked at, and one for the end. It stops at the first
    `false`, as `List.all` does. -/
@[specialize] def listAllM {m : Type → Type} [Monad m] [MonadTick m] {α : Type}
    (f : α → m Bool) : List α → m Bool
  | [] => do MonadTick.tick; pure true
  | x :: xs => do
      MonadTick.tick
      match ← f x with
      | true => listAllM f xs
      | false => pure false

/-- `xs.any`, counted: one step per element looked at, and one for the end. It stops at the first
    `true`, as `List.any` does. -/
@[specialize] def listAnyM {m : Type → Type} [Monad m] [MonadTick m] {α : Type}
    (f : α → m Bool) : List α → m Bool
  | [] => do MonadTick.tick; pure false
  | x :: xs => do
      MonadTick.tick
      match ← f x with
      | true => pure true
      | false => listAnyM f xs

/-- `isRefl0 e || !mentions0 e` as one flat case split (`keep0`'s test). -/
def keepEqn0 {d : Nat} (e : DimEqn (d + 1)) : Bool :=
  match dimIsVar0 e.1, dimIsVar0 e.2 with
  | true, true => true
  | false, false => true
  | _, _ => false

/-- `edown0` as one flat case split: a reflexive `0 = 0` has no `dimDown0` image either. -/
def edown0Flat {d : Nat} (e : DimEqn (d + 1)) : Option (DimEqn d) :=
  match dimDown0 e.1, dimDown0 e.2 with
  | some r, some s => some (r, s)
  | _, _ => none

/-- `keep0`'s counted source: one step per equation looked at, and one for the end. -/
@[specialize] def keep0M {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    List (DimEqn (d + 1)) → m Bool
  | [] => do MonadTick.tick; pure true
  | e :: C => do
      MonadTick.tick
      match keepEqn0 e with
      | true => keep0M C
      | false => pure false

/-- `down0`'s counted source: one step per equation, and one for the end. -/
@[specialize] def down0M {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    List (DimEqn (d + 1)) → m (List (DimEqn d))
  | [] => do MonadTick.tick; pure []
  | e :: C => do
      MonadTick.tick
      let r ← down0M C
      match edown0Flat e with
      | some e' => pure (e' :: r)
      | none => pure r

/-- `(xs.filter keep0).map down0`, counted: one step per clause, plus its `keep0M` and, for a kept
    clause, its `down0M`. -/
@[specialize] def keepDown0M {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    List (List (DimEqn (d + 1))) → m (List (List (DimEqn d)))
  | [] => do MonadTick.tick; pure []
  | C :: xs => do
      MonadTick.tick
      let k ← keep0M C
      let rest ← keepDown0M xs
      match k with
      | true => do let C' ← down0M C; pure (C' :: rest)
      | false => pure rest

/-- `ys.map (C ++ ·) ++ rest`, counted: one step per clause of `ys` plus its `listAppendM`, and one
    for the end. -/
@[specialize] def prefixOntoM {m : Type → Type} [Monad m] [MonadTick m] {α : Type} (C : List α) :
    List (List α) → List (List α) → m (List (List α))
  | [], rest => do MonadTick.tick; pure rest
  | C' :: ys, rest => do
      MonadTick.tick
      let h ← listAppendM C C'
      let t ← prefixOntoM C ys rest
      pure (h :: t)

/-- `xs.flatMap fun C => ys.map (C ++ ·)`, counted: one step per clause of `xs` plus its
    `prefixOntoM`, and one for the end. -/
@[specialize] def productM {m : Type → Type} [Monad m] [MonadTick m] {α : Type} :
    List (List α) → List (List α) → m (List (List α))
  | [], _ => do MonadTick.tick; pure []
  | C :: xs, ys => do
      MonadTick.tick
      let rest ← productM xs ys
      prefixOntoM C ys rest

/-- `cofNf`'s counted source: one step per `Cof` node, plus the list operations that combine the
    normal forms of its children. Each child's normal form is computed once. -/
@[specialize] def cofNfM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    Cof d → m (List (List (DimEqn d)))
  | .ceq r s => do MonadTick.tick; pure [[(r, s)]]
  | .cor a b => do
      MonadTick.tick
      let A ← cofNfM a
      let B ← cofNfM b
      listAppendM A B
  | .cand a b => do
      MonadTick.tick
      let A ← cofNfM a
      let B ← cofNfM b
      productM A B
  | .call a => do
      MonadTick.tick
      let A ← cofNfM a
      keepDown0M A

/-- Quantifier-eliminating disjunctive normal form of a cofibration: `cofNfM` run in `Id`. Its
    equations are `cofNf_ceq`, `cofNf_cor`, `cofNf_cand` and `cofNf_call`. -/
def cofNf {d : Nat} (a : Cof d) : List (List (DimEqn d)) := Id.run (cofNfM a)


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

/-- Reference loop of `DimUnifier.assign`; production runs `assignUnifierLoopM` in `Id`
    (`assignUnifierLoopM_id`). -/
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

/-- `assignUnifierLoop`'s counted source: one step per array slot, `k + 1` in all. A slot holding
    `.var n` is overwritten with `vals.set`. When the array is shared (the solver keeps the
    unifier it branches from), the first `set` copies it once, in time linear in `d`, and later
    `set`s write to the copy in place. That copy is within a constant factor of the `k + 1` steps
    only when the loop starts at `k = d`, as its one caller `DimUnifier.assignM` does; a run
    started at a smaller `k` on a shared array can take `d` steps' time for fewer counted ones. -/
@[specialize] def assignUnifierLoopM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (n : Fin d) (t : Dim d) :
    (k : Nat) → (vals : Array (Dim d)) → vals.size = d → k ≤ d →
    m { out : Array (Dim d) // out.size = d }
  | 0, vals, hsize, _ => do MonadTick.tick; pure ⟨vals, hsize⟩
  | k + 1, vals, hsize, hk => do
      MonadTick.tick
      have hlt : k < vals.size := by omega
      match vals[k] with
      | .var mv =>
          if mv.val = n.val then
            assignUnifierLoopM n t k (vals.set k t) (by simp [hsize]) (by omega)
          else
            assignUnifierLoopM n t k vals hsize (by omega)
      | _ => assignUnifierLoopM n t k vals hsize (by omega)

/-- `DimUnifier.assign`'s counted source: one `assignUnifierLoopM` pass, `d + 1` steps. -/
@[specialize] def DimUnifier.assignM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (θ : DimUnifier d) (n : Fin d) (t : Dim d) : m (DimUnifier d) := do
  let r ← assignUnifierLoopM n t d θ.vals θ.hsize (Nat.le_refl d)
  pure ⟨r.1, r.2⟩

/-- Replace every `.var n` in the unifier by `t`: `DimUnifier.assignM` run in `Id`. -/
def DimUnifier.assign {d : Nat} (θ : DimUnifier d) (n : Fin d) (t : Dim d) : DimUnifier d :=
  Id.run (θ.assignM n t)

/-- `cofSolveFast`'s counted source: one step per equation, plus one `DimUnifier.assignM` pass for
    each equation that binds a variable, and one for the end. -/
@[specialize] def cofSolveFastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    DimUnifier d → List (DimEqn d) → m (Option (DimUnifier d))
  | θ, [] => do MonadTick.tick; pure (some θ)
  | θ, (r, s) :: rest => do
      MonadTick.tick
      let r' := θ.substDim r
      let s' := θ.substDim s
      match dimEqb r' s' with
      | true => cofSolveFastM θ rest
      | false =>
          match r', s' with
          | .var n, t => do let θ' ← θ.assignM n t; cofSolveFastM θ' rest
          | .zero, .var n => do let θ' ← θ.assignM n .zero; cofSolveFastM θ' rest
          | .one, .var n => do let θ' ← θ.assignM n .one; cofSolveFastM θ' rest
          | .zero, .one => pure none
          | .one, .zero => pure none
          | .zero, .zero => cofSolveFastM θ rest
          | .one, .one => cofSolveFastM θ rest

/-- Zero-closure dimension-equation unifier over `DimUnifier d` (`none` when `0 = 1`):
    `cofSolveFastM` run in `Id`. -/
def cofSolveFast {d : Nat} (θ : DimUnifier d) (C : List (DimEqn d)) : Option (DimUnifier d) :=
  Id.run (cofSolveFastM θ C)

/-- `goalSatisfied`'s counted source: `listAnyM` over the goal's clauses of `listAllM` over each
    clause's equations, each compared in constant time. -/
@[specialize] def goalSatisfiedM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (aNf : List (List (DimEqn d))) (θ : DimUnifier d) : m Bool :=
  listAnyM (fun D => listAllM (fun e => pure (dimEqb (θ.substDim e.1) (θ.substDim e.2))) D) aNf

def goalSatisfied {d : Nat} (aNf : List (List (DimEqn d))) (θ : DimUnifier d) : Bool :=
  Id.run (goalSatisfiedM aNf θ)

/-- `entailsDfs`'s counted source: one step per node of the search, plus, at an inner node, one
    `listAllM` over the next disjunct's clauses with one `cofSolveFastM` each, and at a leaf one
    `goalSatisfiedM`. A clause whose equations are unsolvable under `θ` ends its branch at once. -/
@[specialize] def entailsDfsM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat}
    (aNf : List (List (DimEqn d))) : List (List (List (DimEqn d))) → DimUnifier d → m Bool
  | [], θ => do MonadTick.tick; goalSatisfiedM aNf θ
  | D :: Ds, θ => do
      MonadTick.tick
      listAllM (fun C => do
        match ← cofSolveFastM θ C with
        | none => pure true
        | some θ' => entailsDfsM aNf Ds θ') D

/-- Short-circuiting incremental DFS across the normal forms `Ds` of a face context, pruning
    inconsistent partial conjunctions immediately without materializing `choices Ds`:
    `entailsDfsM` run in `Id`. -/
def entailsDfs {d : Nat} (aNf : List (List (DimEqn d))) (Ds : List (List (List (DimEqn d))))
    (θ : DimUnifier d) : Bool :=
  Id.run (entailsDfsM aNf Ds θ)

/-- `Φ.map cofNf`, counted: one step per cofibration plus its `cofNfM`, and one for the end. -/
@[specialize] def cofNfListM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    FaceCtx d → m (List (List (List (DimEqn d))))
  | [] => do MonadTick.tick; pure []
  | φ :: Φ => do
      MonadTick.tick
      let D ← cofNfM φ
      let Ds ← cofNfListM Φ
      pure (D :: Ds)

/-- Reference loop of `DimUnifier.id`; production runs `mkUnifierIdLoopM` in `Id`. -/
def mkUnifierIdLoop (d : Nat) : (rem : Nat) → (acc : Array (Dim d)) →
    acc.size + rem = d → { out : Array (Dim d) // out.size = d }
  | 0, acc, h => ⟨acc, by omega⟩
  | rem + 1, acc, h =>
      mkUnifierIdLoop d rem (acc.push (.var ⟨acc.size, by omega⟩)) (by simp; omega)

theorem mkUnifierIdLoop_done {d : Nat} {acc : Array (Dim d)} (h : acc.size + 0 = d) :
    acc.size = d := by omega

theorem mkUnifierIdLoop_lt {d rem : Nat} {acc : Array (Dim d)} (h : acc.size + (rem + 1) = d) :
    acc.size < d := by omega

theorem mkUnifierIdLoop_step {d rem : Nat} {acc : Array (Dim d)} (h : acc.size + (rem + 1) = d)
    (x : Dim d) : (acc.push x).size + rem = d := by simp; omega

/-- `mkUnifierIdLoop`'s counted source: one step per slot pushed, and one for the end. Each call
    passes on its only reference to `acc`, so each `push` writes in place. Its proof arguments are
    named lemmas, so the cost audit reads no proof-only definition in its value. -/
@[specialize] def mkUnifierIdLoopM {m : Type → Type} [Monad m] [MonadTick m] (d : Nat) :
    (rem : Nat) → (acc : Array (Dim d)) → acc.size + rem = d →
    m { out : Array (Dim d) // out.size = d }
  | 0, acc, h => do MonadTick.tick; pure ⟨acc, mkUnifierIdLoop_done h⟩
  | rem + 1, acc, h => do
      MonadTick.tick
      mkUnifierIdLoopM d rem (acc.push (.var ⟨acc.size, mkUnifierIdLoop_lt h⟩))
        (mkUnifierIdLoop_step h _)

/-- `DimUnifier.id`'s counted source: `d + 1` steps, into an array allocated with capacity `d`. -/
@[specialize] def DimUnifier.idM {m : Type → Type} [Monad m] [MonadTick m] (d : Nat) :
    m (DimUnifier d) := do
  let r ← mkUnifierIdLoopM d d (Array.mkEmpty d) (by simp)
  pure ⟨r.1, r.2⟩

/-- The identity unifier: `DimUnifier.idM` run in `Id`. -/
def DimUnifier.id (d : Nat) : DimUnifier d := Id.run (DimUnifier.idM d)

/-- `entailsFast`'s counted source: the normal forms of the goal and of each face, computed once,
    the identity unifier, and the search. Every face is normalised before the search starts, so a
    context whose early face is unsolvable still pays for the later faces' normal forms; in
    exchange the search never recomputes a normal form at a visit. -/
@[specialize] def entailsFastM {m : Type → Type} [Monad m] [MonadTick m]
    (d : Nat) (Φ : FaceCtx d) (a : Cof d) : m Bool := do
  MonadTick.tick
  let aNf ← cofNfM a
  let Ds ← cofNfListM Φ
  let θ ← DimUnifier.idM d
  entailsDfsM aNf Ds θ

/-- Fast zero-closure decision procedure for Cartesian cofibration entailment `Φ ⊢ a`:
    `entailsFastM` run in `Id`. -/
def entailsFast (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  Id.run (entailsFastM d Φ a)

/-- `entailsDec`'s counted source. -/
@[specialize] def entailsDecM {m : Type → Type} [Monad m] [MonadTick m]
    (d : Nat) (Φ : FaceCtx d) (a : Cof d) : m Bool :=
  entailsFastM d Φ a

/-- Executable decision procedure for Cartesian cofibration entailment `Φ ⊢ a`:
    `entailsDecM` run in `Id`. -/
def entailsDec (d : Nat) (Φ : FaceCtx d) (a : Cof d) : Bool :=
  Id.run (entailsDecM d Φ a)

/-- `cofEqDec`'s counted source: one step, then the two entailments, the second only when the
    first holds. -/
@[specialize] def cofEqDecM {m : Type → Type} [Monad m] [MonadTick m]
    (d : Nat) (Φ : FaceCtx d) (a b : Cof d) : m Bool := do
  MonadTick.tick
  match ← entailsDecM d (a :: Φ) b with
  | true => entailsDecM d (b :: Φ) a
  | false => pure false

/-- Executable decision procedure for cofibration equivalence `Φ ⊢ a ↔ b`:
    `cofEqDecM` run in `Id`. -/
def cofEqDec (d : Nat) (Φ : FaceCtx d) (a b : Cof d) : Bool :=
  Id.run (cofEqDecM d Φ a b)

/-! ### The branches of a face context, for conversion (issue #321)

Conversion under a face context `Φ` compares the two sides once under each unifier that solves a
branch of `choices (Φ.map cofNf)`. `faceSubsts` lists those unifiers with the array unifier and
the same pruning search as `entailsDfs`, so a partial branch that is already unsolvable is
dropped before its extensions are listed (issue #301), and a binding costs one `d + 1`-step array
pass instead of a composition of `DSub` closures that makes each later lookup slower. -/

/-- `xs.foldr`, counted: one step per element, and one for the end. -/
@[specialize] def listFoldrM {m : Type → Type} [Monad m] [MonadTick m] {α β : Type}
    (f : α → β → m β) (init : β) : List α → m β
  | [] => do MonadTick.tick; pure init
  | x :: xs => do
      MonadTick.tick
      let r ← listFoldrM f init xs
      f x r

/-- Interpret an array-backed `DimUnifier d` as a function substitution `DSub d d`: one array
    read per variable. -/
def DimUnifier.toDSub {d : Nat} (θ : DimUnifier d) : DSub d d :=
  fun i => θ.vals[i.val]'(by rw [θ.hsize]; exact i.isLt)

/-- `consistentSubsts`'s counted source: the unifiers of the branches of `choices Ds` that are
    solvable under `θ`, in order, put before `rest`. One step per node of the search, plus, at an
    inner node, one `listFoldrM` over the next face's clauses with one `cofSolveFastM` each. A
    clause whose equations are unsolvable under `θ` ends its branch at once. The search visits
    the same nodes as `entailsDfsM` when that search does not stop early. -/
@[specialize] def consistentSubstsM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    List (List (List (DimEqn d))) → DimUnifier d → List (DSub d d) → m (List (DSub d d))
  | [], θ, rest => do MonadTick.tick; pure (θ.toDSub :: rest)
  | D :: Ds, θ, rest => do
      MonadTick.tick
      listFoldrM (fun C acc => do
        match ← cofSolveFastM θ C with
        | none => pure acc
        | some θ' => consistentSubstsM Ds θ' acc) rest D

/-- `faceSubsts`'s counted source: the normal form of each face, computed once, the identity
    unifier, and the search. -/
@[specialize] def faceSubstsM {m : Type → Type} [Monad m] [MonadTick m]
    (d : Nat) (Φ : FaceCtx d) : m (List (DSub d d)) := do
  MonadTick.tick
  let Ds ← cofNfListM Φ
  let θ ← DimUnifier.idM d
  consistentSubstsM Ds θ []

/-- The unifiers of the solvable branches of a face context, in the order of `choices`:
    `faceSubstsM` run in `Id`. It equals `(consistentChoices (Φ.map cofNf)).filterMap
    (cofSolve DSub.id)` (`faceSubsts_eq`). -/
def faceSubsts (d : Nat) (Φ : FaceCtx d) : List (DSub d d) :=
  Id.run (faceSubstsM d Φ)


end Feijoa.Rules
